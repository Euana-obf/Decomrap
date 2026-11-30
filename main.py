# -*- coding: utf-8 -*-
"""
Decomrap v3.1 — Lua / Luau / Roblox deobfuscator (single file, Render ready)

복원 방식: 실제 Lua 런타임(lupa)에서 샌드박스 실행 → loadstring 레이어 / print / API 호출 /
복호화 문자열 덤프 → 실제 Lua 컴파일러로 검증 → 포맷.

Env (all optional):
  ADMIN_TOKEN, DATA_DIR (default /tmp/luraph_runs), MAX_UPLOAD_BYTES,
  SANDBOX_TIMEOUT (sec, default 8), DECOMRAP_LUA = lupa | ctypes | luajit
"""
from __future__ import annotations

import ast
import base64
import hashlib
import itertools
import json
import lzma
import os
import re
import struct
import tempfile
import threading
import time
import traceback
import uuid
import subprocess
import sys
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path
from typing import Any, Optional

from fastapi import FastAPI, File, Form, HTTPException, Query, UploadFile, Request
from fastapi.responses import HTMLResponse, JSONResponse, PlainTextResponse
from fastapi.concurrency import run_in_threadpool


# ═════════════════════════════════════════════
# Real-Lua engine (embedded: sandbox, worker, tokenizer)
# ═════════════════════════════════════════════
SANDBOX_LUA = r'''-- Decomrap sandbox v3
-- Runs a (possibly obfuscated / VM-protected) Lua or Roblox script inside a
-- fake Roblox environment and records what it really does:
--   * every load/loadstring layer (unpacked payloads)
--   * print / warn output
--   * every call on game/workspace/Instance/... (rendered back as Lua source)
--   * decrypted strings (string.char / gsub / table.concat results)
-- Host passes globals: __SRC, __EXTRA (comma list of extra proxy globals),
-- __TIMEOUT (seconds).  The chunk returns one JSON string.
-- Written to be compatible with Lua 5.1/LuaJIT and 5.2-5.4.

local _G0 = _G
local R = {}
for _, k in ipairs({"load", "loadstring", "pcall", "xpcall", "error", "select", "type", "tostring",
  "tonumber", "pairs", "ipairs", "next", "rawget", "rawset", "rawequal", "rawlen", "setmetatable",
  "getmetatable", "assert", "collectgarbage", "setfenv", "getfenv", "unpack"}) do
  R[k] = _G0[k]
end
local string, table, math, os, coroutine, debug = string, table, math, os, coroutine, debug
local utf8 = rawget(_G0, "utf8")
local unpack = table.unpack or R.unpack
local sfmt, ssub, sbyte, schar, sgsub, sfind, smatch, srep, sgmatch =
  string.format, string.sub, string.byte, string.char, string.gsub, string.find, string.match, string.rep, string.gmatch
local sreverse, slen = string.reverse, string.len
local tconcat = table.concat
local clock = os.clock
local mtype = math.type

local SRC = __SRC
local TIMEOUT = tonumber(__TIMEOUT) or 8
local EXTRA = {}
for name in sgmatch(__EXTRA or "", "[^,]+") do EXTRA[name] = true end

local LOOPBREAK, BREAK = {}, {}
local DEAD = false

local function pack(...) return { n = select("#", ...), ... } end

-- ───────────────────────── JSON ─────────────────────────
local function jstr(s)
  return '"' .. sgsub(s, '[%c"\\\128-\255]', function(c)
    if c == '"' then return '\\"' elseif c == "\\" then return "\\\\" end
    return sfmt("\\u%04x", sbyte(c))
  end) .. '"'
end
local function jenc(v)
  local t = type(v)
  if t == "nil" then return "null"
  elseif t == "boolean" then return v and "true" or "false"
  elseif t == "number" then
    if v ~= v or v == math.huge or v == -math.huge then return "0" end
    if v == math.floor(v) and v > -1e15 and v < 1e15 then return sfmt("%d", v) end
    return sfmt("%.14g", v)
  elseif t == "string" then return jstr(v)
  elseif t == "table" then
    local n = #v
    if n > 0 or R.next(v) == nil then
      local p = {}
      for i = 1, n do p[i] = jenc(v[i]) end
      return "[" .. tconcat(p, ",") .. "]"
    end
    local p = {}
    for k, val in R.next, v do
      if type(k) == "string" then p[#p + 1] = jstr(k) .. ":" .. jenc(val) end
    end
    return "{" .. tconcat(p, ",") .. "}"
  end
  return "null"
end

-- ───────────────────────── helpers ─────────────────────────
local KW = {}
for w in sgmatch("and break do else elseif end false for function goto if in local nil not or repeat return then true until while", "%a+") do KW[w] = true end
local function isident(s)
  return type(s) == "string" and smatch(s, "^[%a_][%w_]*$") ~= nil and not KW[s]
end

local function lload(src, name, env, mode)
  if R.setfenv then
    local f, e = R.loadstring(src, name)
    if f then R.setfenv(f, env) end
    return f, e
  end
  return R.load(src, name, mode or "t", env)
end

local function validutf8(s)
  if utf8 and utf8.len then return utf8.len(s) ~= nil end
  return false
end

-- ───────────────────────── state ─────────────────────────
local EV, CUR, NEV, MAXEV = {}, nil, 0, 20000
CUR = EV
local layers, prints, strs, strseen, urls, nstr = {}, {}, {}, {}, {}, 0
local undef_reads, undef_n = {}, 0
local DEPTH, WAITS, CB_COUNT, CB_DEPTH = 0, 0, 0, 0
local PI = setmetatable({}, { __mode = "k" })
local PMT = {}
local E = {}
local GP = {}
local CF = setmetatable({}, { __mode = "k" })

local function addev(ev)
  if NEV < MAXEV then
    NEV = NEV + 1
    CUR[#CUR + 1] = ev
  end
end

local function mkproxy(info)
  local p = setmetatable({}, PMT)
  PI[p] = info
  return p
end

local function addstr(s)
  if type(s) ~= "string" then return end
  local n = #s
  if n < 3 or n > 600 or nstr >= 4000 or strseen[s] then return end
  local bad = 0
  for i = 1, n > 80 and 80 or n do
    local b = sbyte(s, i)
    if b < 9 or (b > 13 and b < 32) or b == 127 then bad = bad + 1 end
  end
  if bad > 0 then return end
  strseen[s] = true
  nstr = nstr + 1
  strs[nstr] = s
end

local function tos(v)
  if type(v) == "number" then
    if v == math.floor(v) and v > -1e15 and v < 1e15 then return sfmt("%d", v) end
    return R.tostring(v)
  end
  local ok, s = R.pcall(R.tostring, v)
  return ok and s or "?"
end

-- ───────────────────────── value rendering ─────────────────────────
local ser, ex, argstr, fnlit, callexpr, render_events

local function sstr(s)
  local extra = ""
  if #s > 300 then extra = sfmt("--[[+%d bytes]]", #s - 300); s = ssub(s, 1, 300) end
  local pat = validutf8(s) and '[%c"\\\127]' or '[%c"\\\127-\255]'
  s = sgsub(s, pat, function(c)
    if c == "\n" then return "\\n" elseif c == "\r" then return "\\r" elseif c == "\t" then return "\\t"
    elseif c == '"' then return '\\"' elseif c == "\\" then return "\\\\" end
    return sfmt("\\%03d", sbyte(c))
  end)
  return '"' .. s .. '"' .. extra
end

ser = function(v, ind, seen, depth)
  local t = type(v)
  if t == "string" then return sstr(v)
  elseif t == "number" then
    if v ~= v then return "(0/0)" end
    if v == math.huge then return "math.huge" end
    if v == -math.huge then return "-math.huge" end
    if v == math.floor(v) and v > -1e15 and v < 1e15 then return sfmt("%d", v) end
    local s = sfmt("%.14g", v)
    if R.tonumber(s) ~= v then s = sfmt("%.17g", v) end
    return s
  elseif t == "boolean" or t == "nil" then return R.tostring(v)
  elseif t == "function" then return "function(...) end --[[fn]]"
  elseif t == "table" then
    if PI[v] then return ex(v, ind) end
    depth = depth or 0
    seen = seen or {}
    if seen[v] or depth > 3 then return "{} --[[...]]" end
    seen[v] = true
    local parts, n = {}, 0
    local len = #v
    for i = 1, len do
      n = n + 1
      if n > 24 then parts[#parts + 1] = "--[[...]]"; break end
      parts[#parts + 1] = ser(v[i], ind, seen, depth + 1)
    end
    for k, val in R.next, v do
      if not (type(k) == "number" and k >= 1 and k <= len and k == math.floor(k)) then
        n = n + 1
        if n > 24 then parts[#parts + 1] = "--[[...]]"; break end
        local ks = isident(k) and k or ("[" .. ser(k, ind, seen, depth + 1) .. "]")
        parts[#parts + 1] = ks .. " = " .. ser(val, ind, seen, depth + 1)
      end
    end
    seen[v] = nil
    return "{" .. tconcat(parts, ", ") .. "}"
  end
  return "nil --[[" .. t .. "]]"
end

ex = function(v, ind)
  ind = ind or ""
  local info = PI[v]
  if not info then return ser(v, ind) end
  if info.var then return info.var end
  local k = info.kind
  if k == "global" or k == "param" then return info.name
  elseif k == "index" then
    local pe = ex(info.parent, ind)
    if isident(info.key) then return pe .. "." .. info.key end
    return pe .. "[" .. ser(info.key, ind) .. "]"
  elseif k == "call" then return callexpr(info, ind)
  elseif k == "binop" then return "(" .. ex(info.l, ind) .. " " .. info.op .. " " .. ex(info.r, ind) .. ")"
  elseif k == "unm" then return "(-" .. ex(info.l, ind) .. ")"
  end
  return "nil"
end

argstr = function(args, from, n, ind, ev)
  local t = {}
  for i = from, n do
    local a = args[i]
    if type(a) == "function" and ev and ev.cb and ev.cb[i] then
      t[#t + 1] = fnlit(ev.cb[i], ind)
    else
      t[#t + 1] = ser(a, ind)
    end
  end
  return tconcat(t, ", ")
end

fnlit = function(cb, ind)
  local ps = {}
  for j = 1, cb.np do ps[j] = "a" .. j end
  local body = render_events(cb.events, ind .. "  ")
  if body == "" then return "function(" .. tconcat(ps, ", ") .. ") end" end
  return "function(" .. tconcat(ps, ", ") .. ")\n" .. body .. "\n" .. ind .. "end"
end

callexpr = function(info, ind)
  local cal = PI[info.callee]
  if info.method and cal and cal.kind == "index" and isident(cal.key) then
    return ex(cal.parent, ind) .. ":" .. cal.key .. "(" .. argstr(info.args, 2, info.nargs, ind, info.ev) .. ")"
  end
  return ex(info.callee, ind) .. "(" .. argstr(info.args, 1, info.nargs, ind, info.ev) .. ")"
end

local used_names = {}
local function mkname(info)
  local base
  if info.args then
    for i = 1, info.nargs or 0 do
      local s = info.args[i]
      if type(s) == "string" and #s > 0 and #s <= 24 then
        local c = sgsub(s, "[^%w_]", "")
        if c ~= "" and not smatch(c, "^%d") then base = c; break end
      end
    end
  end
  if not base then
    local cal = info.callee and PI[info.callee]
    if cal and cal.kind == "index" and type(cal.key) == "string" then base = cal.key
    elseif cal and cal.name then base = cal.name
    else base = "v" end
    base = sgsub(base, "[^%w_]", "")
    if base == "" then base = "v" end
  end
  if KW[base] or R.rawget(E, base) ~= nil then base = base .. "_" end
  local n = (used_names[base] or 0) + 1
  used_names[base] = n
  return n == 1 and base or (base .. n)
end

render_events = function(evs, ind)
  local lines = {}
  for i = 1, #evs do
    local ev = evs[i]
    local line
    if ev.k == "call" then
      local info = PI[ev.p]
      local e = callexpr(info, ind)
      if (info.uses or 0) > 0 then
        info.var = mkname(info)
        line = "local " .. info.var .. " = " .. e
      else
        line = e
      end
    elseif ev.k == "set" then
      local key = isident(ev.key) and ("." .. ev.key) or ("[" .. ser(ev.key, ind) .. "]")
      line = ex(ev.t, ind) .. key .. " = " .. ser(ev.v, ind)
    elseif ev.k == "stub" then
      line = ev.name .. "(" .. argstr(ev.args, 1, ev.n, ind, ev) .. ")"
    end
    if line then lines[#lines + 1] = ind .. line end
  end
  return tconcat(lines, "\n")
end

-- count how often call-results are referenced → those become `local x = ...`
local function touch(v)
  local info = PI[v]
  if not info then return end
  local k = info.kind
  if k == "call" then info.uses = (info.uses or 0) + 1
  elseif k == "index" then touch(info.parent)
  elseif k == "binop" then touch(info.l); touch(info.r)
  elseif k == "unm" then touch(info.l) end
end
local function touchargs(args, from, n)
  for i = from, n do
    local a = args[i]
    if type(a) == "table" and PI[a] then touch(a) end
  end
end
local function prepass(evs)
  for i = 1, #evs do
    local ev = evs[i]
    if ev.k == "call" then
      local info = PI[ev.p]
      local cal = PI[info.callee]
      if info.method and cal and cal.kind == "index" then
        touch(cal.parent); touchargs(info.args, 2, info.nargs)
      else
        touch(info.callee); touchargs(info.args, 1, info.nargs)
      end
    elseif ev.k == "set" then
      touch(ev.t)
      if type(ev.v) == "table" and PI[ev.v] then touch(ev.v) end
    elseif ev.k == "stub" then
      touchargs(ev.args, 1, ev.n)
    end
    if ev.cb then
      for _, cb in R.next, ev.cb do prepass(cb.events) end
    end
  end
end

-- ───────────────────────── callbacks ─────────────────────────
local function run_cb(ev, i, f, args, nargs)
  if CB_COUNT > 400 or CB_DEPTH > 5 then return end
  CB_COUNT = CB_COUNT + 1
  CB_DEPTH = CB_DEPTH + 1
  local sub = {}
  ev.cb = ev.cb or {}
  local cb = { events = sub, np = 0 }
  ev.cb[i] = cb
  local saved, savedw = CUR, WAITS
  CUR = sub
  WAITS = 0
  if not args then
    local np = 0
    local ok, info = R.pcall(debug.getinfo, f, "u")
    if ok and type(info) == "table" and type(info.nparams) == "number" then np = info.nparams end
    if np > 4 then np = 4 end
    args = {}
    for j = 1, np do args[j] = mkproxy({ kind = "param", name = "a" .. j }) end
    nargs = np
  end
  cb.np = nargs
  local ok, err = R.pcall(f, unpack(args, 1, nargs))
  CUR, WAITS = saved, savedw
  CB_DEPTH = CB_DEPTH - 1
  if not ok and err == BREAK then error(BREAK, 0) end
end

-- ───────────────────────── proxies (Roblox-like objects) ─────────────────────────
local HTTPGET = { HttpGet = true, HttpGetAsync = true, GetAsync = true, PostAsync = true, HttpPost = true, HttpPostAsync = true }

PMT.__index = function(p, k)
  if k ~= k then return 0 end
  local info = PI[p]
  local ch = info.ch
  if not ch then ch = {}; info.ch = ch end
  local c = ch[k]
  if c == nil then
    c = mkproxy({ kind = "index", parent = p, key = k })
    ch[k] = c
  end
  return c
end

PMT.__newindex = function(p, k, v)
  addev({ k = "set", t = p, key = k, v = v })
end

PMT.__call = function(p, ...)
  local info = PI[p]
  local n = select("#", ...)
  local args = { ... }
  local method = false
  if info.kind == "index" and n >= 1 and R.rawequal(args[1], info.parent) then method = true end
  if method and HTTPGET[info.key] then
    local u = args[2]
    if type(u) == "string" then urls[#urls + 1] = u end
    local res = mkproxy({ kind = "call", callee = p, method = true, nargs = n, args = args })
    addev({ k = "call", p = res })
    PI[res].ev = CUR[#CUR]
    return "-- [decomrap:http-stub] " .. tos(u)
  end
  local res = mkproxy({ kind = "call", callee = p, method = method, nargs = n, args = args })
  local ev = { k = "call", p = res }
  PI[res].ev = ev
  addev(ev)
  for i = 1, n do
    local a = args[i]
    if type(a) == "function" then run_cb(ev, i, a) end
  end
  return res
end

local function binop(op)
  return function(a, b) return mkproxy({ kind = "binop", op = op, l = a, r = b }) end
end
PMT.__add, PMT.__sub, PMT.__mul, PMT.__div, PMT.__mod, PMT.__pow =
  binop("+"), binop("-"), binop("*"), binop("/"), binop("%"), binop("^")
PMT.__unm = function(a) return mkproxy({ kind = "unm", l = a }) end
PMT.__concat = function(a, b)
  return (PI[a] and "Instance" or tos(a)) .. (PI[b] and "Instance" or tos(b))
end
PMT.__len = function() return 0 end
PMT.__lt = function() return false end
PMT.__le = function() return false end
PMT.__eq = function() return false end
PMT.__tostring = function(p)
  local info = PI[p]
  return (info and (info.name or (type(info.key) == "string" and info.key))) or "Instance"
end
PMT.__pairs = function() return R.next, {}, nil end
PMT.__metatable = "locked"

local function global_proxy(name)
  local p = GP[name]
  if not p then
    p = mkproxy({ kind = "global", name = name })
    GP[name] = p
  end
  return p
end

-- ───────────────────────── Lua standard library (sandboxed copies) ─────────────────────────
local function copy(t)
  local c = {}
  for k, v in R.next, t do c[k] = v end
  return c
end

local S = copy(string)
S.char = function(...)
  local s = schar(...)
  addstr(s)
  return s
end
S.gsub = function(...)
  local a, b = sgsub(...)
  if type(a) == "string" then addstr(a) end
  return a, b
end
S.reverse = function(s)
  local r = sreverse(s)
  addstr(r)
  return r
end
S.rep = function(s, n, sep)
  if type(s) == "string" and type(n) == "number" and #s * n > 50000000 then
    R.error("not enough memory", 2)
  end
  return srep(s, n, sep)
end
S.dump = nil
do
  local smt = R.getmetatable("")
  if smt then smt.__index = S end
end

local T = copy(table)
T.concat = function(...)
  local s = tconcat(...)
  addstr(s)
  return s
end
T.getn = T.getn or function(t) return #t end
T.unpack = unpack
T.pack = T.pack or pack
if not T.foreach then T.foreach = function(t, f) for k, v in R.next, t do local r = f(k, v); if r ~= nil then return r end end end end

local M = copy(math)
M.pow = M.pow or function(a, b) return a ^ b end
M.atan2 = M.atan2 or function(y, x) return math.atan(y, x) end
M.ldexp = M.ldexp or function(m, e) return m * 2 ^ e end
M.cosh = M.cosh or function(x) return (math.exp(x) + math.exp(-x)) / 2 end
M.sinh = M.sinh or function(x) return (math.exp(x) - math.exp(-x)) / 2 end
M.tanh = M.tanh or function(x) local a, b = math.exp(x), math.exp(-x); return (a - b) / (a + b) end
M.log10 = M.log10 or function(x) return math.log(x, 10) end

local deadline = clock() + TIMEOUT
local MEMKB = 700 * 1024
local function hookfn()
  if clock() > deadline or collectgarbage("count") > MEMKB then
    DEAD = true
    error(BREAK, 0)
  end
end
local HOOKN = 20000
debug.sethook(hookfn, "", HOOKN)

local CO = copy(coroutine)
local ccreate, cresume = coroutine.create, coroutine.resume
CO.create = function(f)
  local co = ccreate(f)
  debug.sethook(co, hookfn, "", HOOKN)
  return co
end
CO.wrap = function(f)
  local co = CO.create(f)
  return function(...)
    local r = pack(cresume(co, ...))
    if not r[1] then error(r[2], 0) end
    return unpack(r, 2, r.n)
  end
end

local function fin(ok, ...)
  if not ok then
    local e = ...
    if e == BREAK or e == LOOPBREAK then error(e, 0) end
  end
  return ok, ...
end
local function sb_pcall(f, ...)
  if DEAD then error(BREAK, 0) end
  return fin(R.pcall(f, ...))
end
local function sb_xpcall(f, h, ...)
  if DEAD then error(BREAK, 0) end
  local a = pack(...)
  return fin(R.xpcall(function() return f(unpack(a, 1, a.n)) end, function(e)
    if e == BREAK or e == LOOPBREAK then return e end
    return h(e)
  end))
end

-- bit32 (Luau) on top of whatever the runtime has
local function mk_bit32()
  local b = rawget(_G0, "bit32")
  if b then return copy(b) end
  local f = R.load and R.load([==[
    local M = {}
    local MASK = 0xFFFFFFFF
    local floor = math.floor
    local function u(x) return floor(x) & MASK end
    function M.band(...) local r = MASK for i = 1, select("#", ...) do r = r & u((select(i, ...))) end return r end
    function M.bor(...) local r = 0 for i = 1, select("#", ...) do r = r | u((select(i, ...))) end return r end
    function M.bxor(...) local r = 0 for i = 1, select("#", ...) do r = r ~ u((select(i, ...))) end return r end
    function M.bnot(x) return (~u(x)) & MASK end
    function M.btest(...) return M.band(...) ~= 0 end
    function M.lshift(x, n) n = floor(n) if n < 0 then return M.rshift(x, -n) end if n >= 32 then return 0 end return (u(x) << n) & MASK end
    function M.rshift(x, n) n = floor(n) if n < 0 then return M.lshift(x, -n) end if n >= 32 then return 0 end return u(x) >> n end
    function M.arshift(x, n)
      x = u(x) n = floor(n)
      if n < 0 then return M.lshift(x, -n) end
      if n >= 32 then return (x & 0x80000000) ~= 0 and MASK or 0 end
      if (x & 0x80000000) ~= 0 then x = x - 0x100000000 end
      return (x // (1 << n)) & MASK
    end
    function M.lrotate(x, n) x = u(x) n = floor(n) % 32 return ((x << n) | (x >> (32 - n))) & MASK end
    function M.rrotate(x, n) return M.lrotate(x, -floor(n)) end
    function M.extract(x, f, w) w = w or 1 return (u(x) >> f) & ((1 << w) - 1) end
    function M.replace(x, v, f, w) w = w or 1 local m = ((1 << w) - 1) << f return ((u(x) & ~m) | ((u(v) << f) & m)) & MASK end
    return M
  ]==])
  if f then
    local ok, m = R.pcall(f)
    if ok and type(m) == "table" then return m end
  end
  local bt = rawget(_G0, "bit")
  if bt then
    return {
      band = bt.band, bor = bt.bor, bxor = bt.bxor, bnot = bt.bnot,
      lshift = bt.lshift, rshift = bt.rshift, arshift = bt.arshift,
      lrotate = bt.rol, rrotate = bt.ror,
      btest = function(a, b) return bt.band(a, b) ~= 0 end,
    }
  end
  return {}
end

-- ───────────────────────── load / loadstring (layer capture) ─────────────────────────
local function sb_load(chunk, chunkname, mode, env)
  local src
  local tc = type(chunk)
  if tc == "function" then
    local parts = {}
    for _ = 1, 100000 do
      local piece = chunk()
      if piece == nil or piece == "" then break end
      parts[#parts + 1] = piece
    end
    src = tconcat(parts)
  elseif tc == "string" then
    src = chunk
  elseif tc == "table" and PI[chunk] then
    addev({ k = "stub", name = "loadstring", args = { chunk }, n = 1 })
    touch(chunk)
    return function() return mkproxy({ kind = "call", callee = global_proxy("loadstring"), nargs = 0, args = {} }) end
  else
    return nil, "bad argument #1 to 'load' (string expected)"
  end
  local isbc = ssub(src, 1, 1) == "\27"
  local stub = ssub(src, 1, 24) == "-- [decomrap:http-stub] "
  if not stub and #layers < 60 then
    layers[#layers + 1] = { src = (#src > 6000000) and ssub(src, 1, 6000000) or src, depth = DEPTH + 1, bytecode = isbc, size = #src }
  end
  addev({ k = "stub", name = "loadstring", args = { src }, n = 1 })
  local cname = type(chunkname) == "string" and chunkname or "=(load)"
  if type(mode) == "table" and env == nil then env = mode; mode = nil end
  local fn, err = lload(src, cname, type(env) == "table" and env or E, "bt")
  if not fn then return nil, err end
  local mydepth = DEPTH + 1
  return function(...)
    local saved = DEPTH
    DEPTH = mydepth
    local r = pack(R.pcall(fn, ...))
    DEPTH = saved
    if not r[1] then error(r[2], 0) end
    return unpack(r, 2, r.n)
  end
end

-- ───────────────────────── environment ─────────────────────────
local function logstub(name, ret)
  local f = function(...)
    local n = select("#", ...)
    addev({ k = "stub", name = name, args = { ... }, n = n })
    if type(ret) == "function" then return ret(...) end
    return ret
  end
  return f
end

local function callproxy(name)
  local gp = global_proxy(name)
  return function(...) return gp(...) end
end

local function spawner(name, fidx)
  return function(...)
    local n = select("#", ...)
    local args = { ... }
    local ev = { k = "stub", name = name, args = args, n = n }
    addev(ev)
    local f = args[fidx]
    if type(f) == "function" then
      local rest = { select(fidx + 1, ...) }
      run_cb(ev, fidx, f, rest, #rest)
    end
    return nil
  end
end

local function sb_wait(t)
  WAITS = WAITS + 1
  if WAITS > 60 then error(LOOPBREAK, 0) end
  return t or 0.03
end

local PROXY_ROOTS = { "game", "workspace", "Workspace", "script", "plugin", "Instance", "Vector3", "Vector2",
  "CFrame", "Color3", "ColorSequence", "ColorSequenceKeypoint", "NumberRange", "NumberSequence",
  "NumberSequenceKeypoint", "UDim", "UDim2", "Rect", "Ray", "Region3", "BrickColor", "TweenInfo", "Enum",
  "Random", "RaycastParams", "OverlapParams", "PhysicalProperties", "Font", "DateTime", "Axes", "Faces",
  "Drawing", "syn", "Players", "ReplicatedStorage", "RunService", "UserInputService", "TweenService",
  "HttpService", "Lighting", "Debris", "StarterGui", "CoreGui", "TeleportService", "MarketplaceService" }

do
  for _, nm in ipairs(PROXY_ROOTS) do E[nm] = global_proxy(nm) end
  for nm in R.next, EXTRA do
    if E[nm] == nil then E[nm] = global_proxy(nm) end
  end

  E._G = E
  E.shared = E.shared or {}
  E._VERSION = "Luau"
  E._ENV = nil

  E.print = function(...)
    local n = select("#", ...)
    local parts = {}
    for i = 1, n do parts[i] = tos((select(i, ...))) end
    if #prints < 500 then prints[#prints + 1] = tconcat(parts, "\t") end
    addev({ k = "stub", name = "print", args = { ... }, n = n })
  end
  E.warn = function(...)
    local n = select("#", ...)
    local parts = {}
    for i = 1, n do parts[i] = tos((select(i, ...))) end
    if #prints < 500 then prints[#prints + 1] = "[warn] " .. tconcat(parts, "\t") end
    addev({ k = "stub", name = "warn", args = { ... }, n = n })
  end
  E.error = R.error
  E.assert = R.assert
  E.select = R.select
  E.type = R.type
  E.typeof = function(v)
    if PI[v] then return "Instance" end
    return R.type(v)
  end
  E.tostring = tos
  E.tonumber = R.tonumber
  E.next = function(t, k)
    if PI[t] then return nil end
    return R.next(t, k)
  end
  E.pairs = function(t)
    if PI[t] then return R.next, {}, nil end
    return R.pairs(t)
  end
  E.ipairs = function(t)
    if PI[t] then return function() return nil end, t, 0 end
    return R.ipairs(t)
  end
  E.rawget, E.rawset, E.rawequal = R.rawget, R.rawset, R.rawequal
  E.rawlen = R.rawlen or function(t) return #t end
  E.setmetatable = R.setmetatable
  E.getmetatable = function(t)
    if t == E then return nil end
    if type(t) == "string" then return { __index = S } end
    return R.getmetatable(t)
  end
  E.unpack = unpack
  E.pcall, E.xpcall = sb_pcall, sb_xpcall
  E.collectgarbage = function(o)
    if o == "count" then return collectgarbage("count") end
    return 0
  end
  E.string, E.table, E.math, E.coroutine = S, T, M, CO
  if utf8 then E.utf8 = copy(utf8) end
  E.bit32 = mk_bit32()
  E.bit = rawget(_G0, "bit") or E.bit32

  E.os = {
    time = os.time, clock = os.clock, date = os.date, difftime = os.difftime,
    getenv = function() return nil end,
    exit = function() error(LOOPBREAK, 0) end,
  }
  E.tick = function() return os.time() + 0.0 end
  E.time = function() return os.clock() end
  E.elapsedTime = E.time

  local function getinfo(f, what)
    local isf = type(f) == "function"
    return { source = "=target", short_src = "target", currentline = 1, linedefined = 1, lastlinedefined = 1,
      what = (isf and CF[f]) and "C" or "Lua", name = "?", namewhat = "", nups = 0, nparams = 0,
      isvararg = true, istailcall = false, func = isf and f or nil }
  end
  E.debug = {
    traceback = function(m) return tos(m == nil and "" or m) .. "\nstack traceback:\n\t[C]: in ?" end,
    getinfo = getinfo, sethook = function() end, gethook = function() return nil end,
    getlocal = function() return nil end, getupvalue = function() return nil end,
    setupvalue = function() return nil end, getmetatable = function() return nil end,
    setmetatable = function(o) return o end, upvalueid = function() return nil end,
  }

  E.getgenv = function() return E end
  E.getrenv = function() return E end
  E.getfenv = function() return E end
  E.setfenv = function(f, env)
    if type(f) == "function" and R.setfenv then pcall(R.setfenv, f, env)
    elseif type(f) == "function" and debug.upvaluejoin and debug.getupvalue then
      local i = 1
      while true do
        local n = debug.getupvalue(f, i)
        if n == nil then break end
        if n == "_ENV" then debug.upvaluejoin(f, i, function() return env end, 1); break end
        i = i + 1
      end
    end
    return f
  end
  E.loadstring = sb_load
  E.load = sb_load
  E.dofile, E.loadfile, E.io, E.package = nil, nil, nil, nil
  E.newproxy = function() return R.setmetatable({}, {}) end

  E.wait = sb_wait
  E.delay = spawner("delay", 2)
  E.spawn = spawner("spawn", 1)
  E.task = {
    spawn = spawner("task.spawn", 1), defer = spawner("task.defer", 1), delay = spawner("task.delay", 2),
    wait = sb_wait, cancel = function() end, synchronize = function() end, desynchronize = function() end,
  }
  E.require = callproxy("require")

  -- executor-style helpers (logged; harmless)
  E.identifyexecutor = function() return "Decomrap", "3.0" end
  E.getexecutorname = E.identifyexecutor
  E.checkcaller = function() return true end
  E.islclosure = function(f) return not CF[f] end
  E.iscclosure = function(f) return CF[f] == true end
  E.newcclosure = function(f) return f end
  E.clonefunction = function(f) return f end
  E.hookfunction = function(f, h) addev({ k = "stub", name = "hookfunction", args = { f, h }, n = 2 }); return f end
  E.hookmetamethod = function(o, m, h) addev({ k = "stub", name = "hookmetamethod", args = { o, m, h }, n = 3 }); return function() end end
  E.getnamecallmethod = function() return "GetService" end
  E.setreadonly = function() end
  E.isreadonly = function() return false end
  E.getrawmetatable = function(t) return R.getmetatable(t) or {} end
  E.setclipboard = logstub("setclipboard")
  E.toclipboard = E.setclipboard
  E.writefile = logstub("writefile")
  E.appendfile = logstub("appendfile")
  E.readfile = logstub("readfile", "")
  E.isfile = logstub("isfile", false)
  E.isfolder = logstub("isfolder", false)
  E.makefolder = logstub("makefolder")
  E.delfile = logstub("delfile")
  E.listfiles = logstub("listfiles", {})
  E.queue_on_teleport = logstub("queue_on_teleport")
  E.setfpscap = logstub("setfpscap")
  local function httpreq(name)
    return function(opts)
      if type(opts) == "table" and type(opts.Url) == "string" then urls[#urls + 1] = opts.Url end
      addev({ k = "stub", name = name, args = { opts }, n = 1 })
      return { Body = "", StatusCode = 200, Success = true, StatusMessage = "OK", Headers = {} }
    end
  end
  E.request, E.http_request = httpreq("request"), httpreq("http_request")

  for _, v in R.next, E do
    if type(v) == "function" then CF[v] = true end
  end
end

local env_mt = {
  __index = function(_, k)
    if type(k) == "string" and not undef_reads[k] and undef_n < 400 then
      undef_reads[k] = true
      undef_n = undef_n + 1
    end
    return nil
  end,
  __metatable = "locked",
}
R.setmetatable(E, env_mt)

-- ───────────────────────── run ─────────────────────────
local function main()
  local fn, cerr = lload(SRC, "=target", E, "t")
  if not fn then
    debug.sethook()
    return jenc({ compile_error = tos(cerr) })
  end
  local ok, err = R.pcall(fn)
  debug.sethook()
  local errstr
  if not ok then
    if err == BREAK then errstr = "__TIMEOUT__"
    elseif err == LOOPBREAK then errstr = nil
    else errstr = tos(err) end
  end

  local trace = ""
  local rok, rres = R.pcall(function()
    prepass(EV)
    return render_events(EV, "")
  end)
  if rok then trace = rres else trace = "-- trace render failed: " .. tos(rres) end

  local ulist = {}
  for k in R.next, undef_reads do ulist[#ulist + 1] = k end
  table.sort(ulist)

  return jenc({
    ok = ok or err == LOOPBREAK,
    error = errstr,
    timeout = DEAD,
    layers = layers,
    prints = prints,
    strings = strs,
    urls = urls,
    undefined = ulist,
    trace = trace,
    events = NEV,
    callbacks = CB_COUNT,
  })
end

local okm, res = R.pcall(main)
debug.sethook()
if okm then return res end
return jenc({ fatal = tos(res) })
'''

LUA_RUNNER_SRC = r'''# -*- coding: utf-8 -*-
"""
Subprocess worker that talks to a real Lua runtime.

It is executed as:   python -I lua_runner.py   (job JSON on stdin, result JSON on stdout)
and is always started by luaengine.py with CPU / memory limits, so a hostile or
looping script can only ever kill this short-lived process.

Backends (first one that works wins, override with DECOMRAP_LUA=lupa|ctypes|luajit):
  1. lupa  (pip wheel bundles Lua 5.4/5.3)      <- what Render uses
  2. ctypes on a system liblua5.4 / liblua5.3
  3. lupa luajit / lua51 / lua52 (closest to Luau semantics, tried last because it is
     the least tested path)
"""
import base64
import ctypes
import json
import os
import sys



# ───────────────────────── backends ─────────────────────────
class CtypesLua:
    NAMES = (
        "liblua5.4.so.0", "liblua5.4.so", "liblua.so.5.4", "liblua-5.4.so",
        "liblua5.3.so.0", "liblua5.3.so", "liblua.so.5.3", "liblua-5.3.so",
        "liblua5.4.dylib", "liblua.5.4.dylib",
    )

    def __init__(self):
        lib = None
        for n in self.NAMES:
            try:
                lib = ctypes.CDLL(n)
                break
            except OSError:
                continue
        if lib is None:
            raise RuntimeError("no system liblua 5.3/5.4")
        P, I, S, SZ = ctypes.c_void_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_size_t
        lib.luaL_newstate.restype = P
        lib.luaL_newstate.argtypes = []
        lib.luaL_openlibs.argtypes = [P]
        lib.luaL_loadbufferx.argtypes = [P, S, SZ, S, S]
        lib.luaL_loadbufferx.restype = I
        lib.lua_pcallk.argtypes = [P, I, I, I, ctypes.c_ssize_t, P]
        lib.lua_pcallk.restype = I
        lib.lua_tolstring.argtypes = [P, I, ctypes.POINTER(SZ)]
        lib.lua_tolstring.restype = P
        lib.lua_pushlstring.argtypes = [P, S, SZ]
        lib.lua_pushlstring.restype = P
        lib.lua_setglobal.argtypes = [P, S]
        lib.lua_close.argtypes = [P]
        self.lib = lib
        self.name = "ctypes"

    def run(self, chunk: bytes, chunkname: bytes, globs: dict):
        lib = self.lib
        L = lib.luaL_newstate()
        if not L:
            return False, b"luaL_newstate failed"
        try:
            lib.luaL_openlibs(L)
            for k, v in globs.items():
                lib.lua_pushlstring(L, v, len(v))
                lib.lua_setglobal(L, k.encode())
            rc = lib.luaL_loadbufferx(L, chunk, len(chunk), chunkname, None)
            if rc == 0:
                rc = lib.lua_pcallk(L, 0, 1, 0, 0, None)
            ln = ctypes.c_size_t(0)
            p = lib.lua_tolstring(L, -1, ctypes.byref(ln))
            out = ctypes.string_at(p, ln.value) if p else b""
            return rc == 0, out
        finally:
            lib.lua_close(L)


class LupaLua:
    def __init__(self, modname: str):
        import importlib

        mod = importlib.import_module(modname)
        self.LuaRuntime = mod.LuaRuntime
        self.name = modname

    def run(self, chunk: bytes, chunkname: bytes, globs: dict):
        # register_eval/register_builtins=False  → no `python` bridge inside the sandbox
        lua = self.LuaRuntime(encoding=None, register_eval=False, register_builtins=False,
                              unpack_returned_tuples=True)
        g = lua.globals()
        for k, v in globs.items():
            g[k.encode()] = v
        try:
            res = lua.execute(chunk)
            if isinstance(res, tuple):
                res = res[0] if res else b""
            if isinstance(res, str):
                res = res.encode("utf-8", "surrogateescape")
            return True, res if isinstance(res, (bytes, bytearray)) else str(res).encode()
        except Exception as e:  # LuaError / LuaSyntaxError
            return False, str(e).encode("utf-8", "replace")


def backend_candidates(prefer: str | None):
    prefer = (prefer or os.environ.get("DECOMRAP_LUA") or "").lower()
    order = []
    if prefer == "luajit":
        order = [("lupa", "lupa.luajit21"), ("lupa", "lupa.lua51"), ("lupa", "lupa.lua54"), ("ctypes", None)]
    elif prefer == "ctypes":
        order = [("ctypes", None), ("lupa", "lupa.lua54"), ("lupa", "lupa.lua53")]
    else:
        order = [("lupa", "lupa.lua54"), ("lupa", "lupa.lua53"), ("ctypes", None),
                 ("lupa", "lupa.luajit21"), ("lupa", "lupa.lua51"), ("lupa", "lupa.lua52")]
    for kind, mod in order:
        try:
            yield CtypesLua() if kind == "ctypes" else LupaLua(mod)
        except Exception:
            continue


# ───────────────────────── Lua snippets for the small ops ─────────────────────────
COMPILE_LUA = rb"""
local function esc(s)
  return '"' .. string.gsub(s, '[%c"\\\128-\255]', function(c)
    if c == '"' then return '\\"' elseif c == "\\" then return "\\\\" end
    return string.format("\\u%04x", string.byte(c))
  end) .. '"'
end
local ld = load or loadstring
local f, e = ld(__SRC, "=src")
if f then return '{"ok":true,"version":' .. esc(_VERSION) .. '}' end
return '{"ok":false,"error":' .. esc(tostring(e)) .. ',"version":' .. esc(_VERSION) .. '}'
"""

EQUIV_LUA = rb"""
local ld = load or loadstring
local a, ea = ld(__SRC, "=a")
local b, eb = ld(__SRC2, "=b")
if not a or not b then return '{"ok":false,"same":false}' end
local ok1, da = pcall(string.dump, a, true)
local ok2, db = pcall(string.dump, b, true)
if not ok1 or not ok2 then return '{"ok":false,"same":false}' end
return (da == db) and '{"ok":true,"same":true}' or '{"ok":true,"same":false}'
"""

PROBE_LUA = rb"""return '{"version":"' .. _VERSION .. '"}'"""


def b64(s):
    return base64.b64decode(s) if s is not None else b""


def run_op(be, op: dict):
    kind = op.get("op")
    if kind == "compile":
        ok, out = be.run(COMPILE_LUA, b"=compile", {"__SRC": b64(op["src"])})
    elif kind == "equiv":
        ok, out = be.run(EQUIV_LUA, b"=equiv", {"__SRC": b64(op["a"]), "__SRC2": b64(op["b"])})
    elif kind == "probe":
        ok, out = be.run(PROBE_LUA, b"=probe", {})
    elif kind == "sandbox":
        prelude = b64(op["prelude"])
        ok, out = be.run(prelude, b"=sandbox", {
            "__SRC": b64(op["src"]),
            "__EXTRA": (op.get("extra") or "").encode(),
            "__TIMEOUT": str(op.get("timeout", 8)).encode(),
        })
    else:
        return {"error": "unknown op"}
    if not ok:
        return {"fatal": out.decode("utf-8", "replace")[:2000]}
    try:
        return json.loads(out.decode("latin-1"))
    except Exception as e:
        return {"fatal": f"bad json from lua: {e}: {out[:200]!r}"}


def main():
    job = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    ops = job.get("ops") or []
    last = None
    for be in backend_candidates(job.get("prefer")):
        results = []
        init_failed = False
        for op in ops:
            r = run_op(be, op)
            # a fatal error before the sandbox even started means this backend can't run
            # our prelude (syntax/version mismatch) → try the next backend
            if isinstance(r, dict) and r.get("fatal") and op.get("op") == "sandbox":
                init_failed = True
                last = r
                break
            results.append(r)
        if init_failed:
            continue
        sys.stdout.write(json.dumps({"backend": be.name, "results": results}))
        return
    sys.stdout.write(json.dumps({"backend": None, "results": [], "error": "no working Lua backend", "detail": last}))


if __name__ == "__main__":
    main()
'''

# ─── luatools ───


KEYWORDS = {
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
}

_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_NUM = re.compile(
    r"0[xX][0-9a-fA-F_]*\.?[0-9a-fA-F_]*(?:[pP][+-]?\d+)?|0[bB][01_]+|(?:\d[\d_]*\.?[\d_]*|\.\d[\d_]*)(?:[eE][+-]?\d+)?"
)
_LONG = re.compile(r"\[(=*)\[")
_OPS3 = ("...", "..=", "//=")
_OPS2 = ("==", "~=", "<=", ">=", "..", "::", "//", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "^=")


class LuaTokenError(Exception):
    pass


def tokenize(s: str) -> list[tuple[str, str]]:
    """→ list of (kind, text); kinds: name kw num str op comment"""
    toks: list[tuple[str, str]] = []
    i, n = 0, len(s)
    if s.startswith("#!"):
        j = s.find("\n")
        i = n if j < 0 else j + 1
    while i < n:
        c = s[i]
        if c in " \t\r\n\f\v":
            i += 1
            continue
        if c == "-" and s.startswith("--", i):
            m = _LONG.match(s, i + 2)
            if m:
                close = "]" + m.group(1) + "]"
                j = s.find(close, m.end())
                j = n if j < 0 else j + len(close)
                toks.append(("comment", s[i:j]))
                i = j
            else:
                j = s.find("\n", i)
                j = n if j < 0 else j
                toks.append(("comment", s[i:j].rstrip("\r")))
                i = j
            continue
        if c == "[":
            m = _LONG.match(s, i)
            if m:
                close = "]" + m.group(1) + "]"
                j = s.find(close, m.end())
                if j < 0:
                    raise LuaTokenError("unfinished long string")
                j += len(close)
                toks.append(("str", s[i:j]))
                i = j
                continue
        if c == '"' or c == "'":
            j = i + 1
            while j < n:
                d = s[j]
                if d == "\\":
                    j += 2
                    continue
                if d == c:
                    break
                if d == "\n":
                    raise LuaTokenError("unfinished string")
                j += 1
            if j >= n:
                raise LuaTokenError("unfinished string")
            toks.append(("str", s[i : j + 1]))
            i = j + 1
            continue
        if c == "`":  # Luau interpolated string – keep opaque
            j = s.find("`", i + 1)
            if j < 0:
                raise LuaTokenError("unfinished backtick string")
            toks.append(("str", s[i : j + 1]))
            i = j + 1
            continue
        if c.isalpha() or c == "_":
            m = _NAME.match(s, i)
            t = m.group(0)
            toks.append(("kw" if t in KEYWORDS else "name", t))
            i = m.end()
            continue
        if c.isdigit() or (c == "." and i + 1 < n and s[i + 1].isdigit()):
            m = _NUM.match(s, i)
            toks.append(("num", m.group(0)))
            i = m.end()
            continue
        t3 = s[i : i + 3]
        if t3 in _OPS3:
            toks.append(("op", t3))
            i += 3
            continue
        t2 = s[i : i + 2]
        if t2 in _OPS2:
            toks.append(("op", t2))
            i += 2
            continue
        toks.append(("op", c))
        i += 1
    return toks


# ───────────────────────── joining tokens with sane spacing ─────────────────────────
_VALUE_END_KW = {"end", "nil", "true", "false"}
_BLOCK_OPEN_KW = {"do", "then", "else", "repeat"}


def _is_value_end(tok) -> bool:
    k, t = tok
    if k in ("name", "num", "str"):
        return True
    if k == "kw":
        return t in _VALUE_END_KW
    if k == "op":
        return t in (")", "]", "}", "...")
    return False


def _space_between(prev, cur, prev_prev) -> bool:
    pk, pt = prev
    ck, ct = cur
    if pt in ("(", "[", "{", "#", ".", ":", "::") and pk == "op":
        # `{ x }` style
        if pt == "{" and ct != "}":
            return True
        return False
    if pk == "op" and pt == "-" or (pk == "op" and pt == "~" ):
        # unary minus/not-bit: no space unless the previous token made it binary
        if prev_prev is None or not _is_value_end(prev_prev):
            return ct in ("-",)
    if ck == "op" and ct in (")", "]", ",", ";", ".", ":", "::"):
        return False
    if ck == "op" and ct == "}":
        return pt != "{"
    if ck == "op" and ct in ("(", "[") and (_is_value_end(prev) or (pk == "kw" and pt == "function")):
        return False
    if ck == "op" and ct == "{" and (pk in ("name",) or pt in (")", "]")):
        return False
    if ck == "str" and pk == "name" and False:
        return False
    return True


def join_tokens(toks: list[tuple[str, str]]) -> str:
    out: list[str] = []
    prev = None
    prev_prev = None
    for tk in toks:
        if prev is not None:
            if tk[0] == "comment" or prev[0] == "comment":
                out.append("\n" if prev[0] == "comment" and prev[1].startswith("--") and "\n" not in prev[1][:2] else " ")
            elif _space_between(prev, tk, prev_prev):
                out.append(" ")
        out.append(tk[1])
        prev_prev, prev = prev, tk
    return "".join(out)


# ───────────────────────── beautifier ─────────────────────────
class BeautifyError(Exception):
    pass


def beautify(src: str, indent: str = "  ", max_len: int = 1_500_000) -> str:
    """Re-indent / split statements.  Raises BeautifyError if the block structure is odd."""
    if len(src) > max_len:
        raise BeautifyError("too large")
    toks = tokenize(src)
    lines: list[str] = []
    cur: list[tuple[str, str]] = []
    cur_indent = 0
    stack: list[str] = []  # '(' '[' '{' 'B'
    hdr: list[int] = []  # for/while headers waiting for their `do` (value = stack depth)
    depth = 0  # number of 'B' on stack
    prev = None
    expect_params = False
    param_paren_depth: list[int] = []

    def flush():
        nonlocal cur
        if cur:
            lines.append(indent * cur_indent + join_tokens(cur))
            cur = []

    def top_is_block():
        return not stack or stack[-1] == "B"

    def pop_block():
        nonlocal depth
        if not stack or stack[-1] != "B":
            raise BeautifyError("unbalanced block")
        stack.pop()
        depth -= 1

    def push_block():
        nonlocal depth
        stack.append("B")
        depth += 1

    after_block_open = False  # force newline before next token
    for tok in toks:
        k, t = tok
        brk = False
        if top_is_block():
            if after_block_open:
                brk = True
            elif prev is not None:
                if k == "comment":
                    brk = True
                elif k == "kw" and t in ("end", "else", "elseif", "until", "local", "return", "if", "for",
                                         "while", "repeat", "break", "goto"):
                    brk = True
                elif k == "kw" and t == "function":
                    brk = _is_value_end(prev) or (prev[0] == "kw" and prev[1] in _BLOCK_OPEN_KW) or (
                        prev == ("op", ";"))
                elif k == "kw" and t == "do":
                    brk = not (hdr and hdr[-1] == len(stack))
                elif k == "name" and (_is_value_end(prev) or (prev[0] == "kw" and prev[1] == "break")):
                    brk = True
                elif k == "op" and t == "::" and prev != ("op", "::"):
                    brk = prev[0] != "name" or True
                if prev == ("op", ";") or prev[0] == "comment" and prev[1].startswith("--") and not prev[1].startswith("--["):
                    brk = True
                if prev[0] == "kw" and prev[1] in ("break",) and k != "kw":
                    brk = True
            elif prev is None:
                brk = False
        after_block_open = False
        # dedent before closers
        if k == "kw" and t in ("end", "until"):
            if brk or True:
                flush()
            pop_block()
            if hdr and hdr[-1] > len(stack):
                hdr.pop()
        elif k == "kw" and t in ("else", "elseif"):
            flush()
            pop_block()
        elif brk:
            flush()

        if not cur:
            cur_indent = depth
        cur.append(tok)

        # bookkeeping
        if k == "kw":
            if t in ("for", "while"):
                hdr.append(len(stack))
            elif t == "do":
                if hdr and hdr[-1] == len(stack):
                    hdr.pop()
                push_block()
                after_block_open = True
            elif t in ("then", "else", "repeat"):
                push_block()
                after_block_open = True
            elif t == "function":
                expect_params = True
        elif k == "op":
            if t in ("(", "[", "{"):
                if t == "(" and expect_params:
                    param_paren_depth.append(len(stack))
                    expect_params = False
                stack.append(t)
            elif t in (")", "]", "}"):
                if not stack or stack[-1] != {")": "(", "]": "[", "}": "{"}[t]:
                    raise BeautifyError("unbalanced bracket")
                stack.pop()
                if t == ")" and param_paren_depth and param_paren_depth[-1] == len(stack):
                    param_paren_depth.pop()
                    push_block()
                    after_block_open = True
            elif t == ";" and top_is_block():
                after_block_open = True
        elif k == "comment" and top_is_block():
            after_block_open = True
        if k == "name" and expect_params:
            expect_params = True  # function name tokens before '('
        if k == "op" and t in (".", ":") and expect_params:
            pass
        prev = tok
    flush()
    if stack:
        raise BeautifyError("unterminated block")
    return "\n".join(lines) + "\n"


# ───────────────────────── Luau → Lua 5.x shim ─────────────────────────
_COMPOUND = {"+=": "+", "-=": "-", "*=": "*", "/=": "/", "%=": "%", "^=": "^", "..=": "..", "//=": "//"}
_STMT_KW = {"local", "return", "if", "for", "while", "repeat", "break", "end", "else", "elseif", "until",
            "goto", "do", "function"}


def has_luau_syntax(src: str) -> bool:
    return bool(re.search(r"(?<![=~<>])(?:\+=|-=|\*=|/=|%=|\^=|\.\.=)|\bcontinue\b|:\s*(?:number|string|boolean|any)\b|`[^`]*\{|\b0[bB][01_]+\b|\b\d[\d_]*\b", src))


def luau_to_lua(src: str) -> tuple[str, list[str]]:
    """Best-effort: compound assignment and `continue`.  Type annotations are not handled."""
    notes: list[str] = []
    try:
        toks = tokenize(src)
    except LuaTokenError:
        return src, notes
    out: list[tuple[str, str]] = []
    i, n = 0, len(toks)

    # pass 1: compound assignment
    while i < n:
        k, t = toks[i]
        if k == "op" and t in _COMPOUND:
            j = len(out) - 1
            while j >= 0:
                pk, pt = out[j]
                if pk == "op" and pt == "]":
                    d = 0
                    while j >= 0:
                        if out[j] == ("op", "]"):
                            d += 1
                        elif out[j] == ("op", "["):
                            d -= 1
                            if d == 0:
                                break
                        j -= 1
                    j -= 1
                    continue
                if pk == "name":
                    if j - 1 >= 0 and out[j - 1] in (("op", "."), ("op", ":")):
                        j -= 2
                        continue
                    break
                j += 1
                break
            start = max(j, 0)
            lhs = out[start:]
            # rhs extent
            m = i + 1
            depth = 0
            prev = toks[i]
            while m < n:
                mk, mt = toks[m]
                if mk == "op" and mt in ("(", "[", "{"):
                    depth += 1
                elif mk == "op" and mt in (")", "]", "}"):
                    if depth == 0:
                        break
                    depth -= 1
                elif depth == 0:
                    if mk == "op" and mt == ";":
                        break
                    if mk == "kw" and mt in _STMT_KW - {"function"}:
                        break
                    if mk == "kw" and mt == "function" and _is_value_end(prev):
                        break
                    if mk == "name" and _is_value_end(prev):
                        break
                if mk == "kw" and mt == "function":
                    # skip whole function literal: find its matching end
                    d2 = 0
                    q = m
                    while q < n:
                        if toks[q][0] == "kw" and toks[q][1] in ("function", "if", "do", "repeat"):
                            if not (toks[q][1] == "do" and False):
                                d2 += 1
                        if toks[q][0] == "kw" and toks[q][1] in ("end", "until"):
                            d2 -= 1
                            if d2 == 0:
                                break
                        q += 1
                    prev = toks[min(q, n - 1)]
                    m = q + 1
                    continue
                prev = toks[m]
                m += 1
            rhs = toks[i + 1 : m]
            del out[start:]
            out.extend(lhs)
            out.append(("op", "="))
            out.extend(lhs)
            out.append(("op", _COMPOUND[t]))
            out.append(("op", "("))
            out.extend(rhs)
            out.append(("op", ")"))
            notes.append(f"compound {t}")
            i = m
            continue
        out.append(toks[i])
        i += 1
    toks = out

    # pass 1b: Luau numeric separators and binary integer literals → Lua 5.4 literals.
    normalized: list[tuple[str, str]] = []
    for k, t in toks:
        if k == "num" and ("_" in t or t.lower().startswith("0b")):
            raw = t.replace("_", "")
            try:
                if raw.lower().startswith("0b"):
                    raw = str(int(raw[2:], 2))
                elif raw.lower().startswith("0x"):
                    raw = str(int(raw, 16))
                notes.append("numeric literal normalization")
            except Exception:
                pass
            normalized.append((k, raw))
        else:
            normalized.append((k, t))
    toks = normalized

    # pass 2: continue → goto
    if any(t == ("name", "continue") for t in toks):
        res: list = []
        stack: list[dict] = []
        pending_hdr = 0
        used = 0
        for idx, tok in enumerate(toks):
            k, t = tok
            if k == "kw":
                if t in ("for", "while"):
                    pending_hdr += 1
                elif t == "do":
                    if pending_hdr:
                        pending_hdr -= 1
                        stack.append({"loop": True, "label": None})
                    else:
                        stack.append({"loop": False})
                elif t in ("function", "if"):
                    stack.append({"loop": False, "fn": t == "function"})
                elif t == "repeat":
                    stack.append({"loop": True, "label": None})
                elif t in ("end", "until"):
                    if stack:
                        b = stack.pop()
                        if b.get("label"):
                            res.extend([("op", "::"), ("name", b["label"]), ("op", "::")])
            elif k == "name" and t == "continue" and not (idx and toks[idx - 1] in (("op", "."), ("op", ":"))):
                target = None
                for b in reversed(stack):
                    if b.get("fn"):
                        break
                    if b.get("loop"):
                        target = b
                        break
                if target is not None:
                    if not target["label"]:
                        used += 1
                        target["label"] = f"__continue_{used}"
                    res.append(("cont", target))
                    continue
            res.append(tok)
        final: list[tuple[str, str]] = []
        for tok in res:
            if tok[0] == "cont":
                final.extend([("kw", "goto"), ("name", tok[1]["label"])])
            else:
                final.append(tok)
        if used:
            toks = final
            notes.append("continue→goto")
    return join_tokens(toks), notes


# ───────────────────────── string-literal escape normaliser ─────────────────────────
_ESC = re.compile(r"\\(?:(\d{1,3})|x([0-9a-fA-F]{2})|u\{([0-9a-fA-F]+)\})")


def normalize_escapes(src: str) -> tuple[str, int]:
    """\\104\\101\\x6c… inside quoted strings → readable characters when printable.
    Keeps anything that would change the meaning (quotes, backslashes, control bytes)."""
    try:
        toks = tokenize(src)
    except LuaTokenError:
        return src, 0
    changed = 0
    out: list[tuple[str, str]] = []
    for k, t in toks:
        if k == "str" and t[:1] in "\"'" and "\\" in t:
            q = t[0]
            body = t[1:-1]

            def rep(m):
                nonlocal changed
                if m.group(1) is not None:
                    v = int(m.group(1))
                elif m.group(2) is not None:
                    v = int(m.group(2), 16)
                else:
                    v = int(m.group(3), 16)
                if 32 <= v < 127 and chr(v) not in ("\\", '"', "'"):
                    changed += 1
                    return chr(v)
                return m.group(0)

            nb = _ESC.sub(rep, body)
            # a digit following a rewritten decimal escape could now be glued – only
            # an issue for \ddd escapes that remain, which we did not touch.
            t = q + nb + q
        out.append((k, t))
    if not changed:
        return src, 0
    # rebuild, keeping original token boundaries simple (single space) — caller re-beautifies
    return join_tokens(out), changed


# ───────────────────────── readability metrics ─────────────────────────
def readability(src: str) -> dict:
    lines = src.splitlines() or [""]
    long_lines = sum(1 for ln in lines if len(ln) > 400)
    idents = re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", src)
    junk = sum(1 for x in idents if re.fullmatch(r"[Il1O0_]{4,}|_0x[0-9a-fA-F]+|[a-zA-Z]{1,2}\d{3,}", x))
    total = max(len(idents), 1)
    esc = len(re.findall(r"\\\d{1,3}|\\x[0-9a-fA-F]{2}", src))
    score = 1.0
    score -= min(0.5, long_lines / max(len(lines), 1))
    score -= min(0.4, junk / total)
    score -= min(0.2, esc / max(len(src) / 20, 1))
    return {
        "score": round(max(score, 0.0), 2),
        "lines": len(lines),
        "long_lines": long_lines,
        "junk_idents": junk,
        "escapes": esc,
    }


# ─── luaengine ───

_probe_cache: dict = {}
_probe_lock = threading.Lock()


def _limits(cpu_seconds: int, mem_mb: int):
    def fn():
        try:
            import resource

            resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds + 1))
            resource.setrlimit(resource.RLIMIT_AS, (mem_mb * 1024 * 1024, mem_mb * 1024 * 1024))
            resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        except Exception:
            pass

    return fn


def _b64(s: str) -> str:
    return base64.b64encode(s.encode("latin-1", "replace")).decode("ascii")


def _call(ops: list[dict], wall: float = 20.0, mem_mb: int = 2600) -> dict:
    job = json.dumps({"ops": ops})
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LANG": "C.UTF-8"}
    if os.environ.get("DECOMRAP_LUA"):
        env["DECOMRAP_LUA"] = os.environ["DECOMRAP_LUA"]
    for k in ("LD_LIBRARY_PATH", "VIRTUAL_ENV", "PYTHONPATH", "PYTHONHOME"):
        if os.environ.get(k):
            env[k] = os.environ[k]
    try:
        p = subprocess.run(
            [sys.executable, "-I", "-c", LUA_RUNNER_SRC],
            input=job.encode("utf-8"),
            capture_output=True,
            timeout=wall,
            env=env,
            cwd="/",
            preexec_fn=_limits(int(wall) + 2, mem_mb) if os.name == "posix" else None,
        )
    except subprocess.TimeoutExpired:
        return {"backend": None, "results": [], "error": "lua worker wall-clock timeout"}
    except Exception as e:  # pragma: no cover
        return {"backend": None, "results": [], "error": f"cannot start lua worker: {e}"}
    if p.returncode != 0 and not p.stdout:
        tail = p.stderr.decode("utf-8", "replace")[-400:]
        return {"backend": None, "results": [], "error": f"lua worker died (rc={p.returncode}) {tail}"}
    try:
        return json.loads(p.stdout.decode("utf-8", "replace"))
    except Exception as e:
        return {"backend": None, "results": [], "error": f"bad worker output: {e}"}


def probe() -> dict:
    with _probe_lock:
        if "p" not in _probe_cache:
            r = _call([{"op": "probe"}], wall=10)
            res = (r.get("results") or [{}])[0]
            _probe_cache["p"] = {
                "available": bool(r.get("backend")),
                "backend": r.get("backend"),
                "lua_version": res.get("version"),
                "error": r.get("error"),
            }
        return _probe_cache["p"]


_COMPILE_CACHE: dict[str, dict] = {}
_COMPILE_CACHE_LOCK = threading.Lock()

def compile_check(src: str, name: str = "src") -> dict:
    """Bounded real Lua syntax check. Results are memoized by content hash."""
    # 대형 Luraph/VM 페이로드는 구문검증 자체를 스킵 (워커 제한시간 소진 방지)
    if len(src) > 120_000 or ("Luraph Obfuscator" in src[:2000] and len(src) > 40_000):
        return {"ok": False, "error": "skipped: large/Luraph source", "name": name, "skipped": True}
    key = hashlib.sha256(src.encode("latin-1", "replace")).hexdigest()
    with _COMPILE_CACHE_LOCK:
        cached = _COMPILE_CACHE.get(key)
    if cached is not None:
        return dict(cached)
    r = _call([{"op": "compile", "src": _b64(src)}], wall=4)
    res = (r.get("results") or [None])[0]
    if not res or "ok" not in res:
        return {"ok": None, "error": r.get("error") or (res or {}).get("fatal") or "compiler unavailable",
                "backend": r.get("backend")}
    res["backend"] = r.get("backend")
    with _COMPILE_CACHE_LOCK:
        if len(_COMPILE_CACHE) > 256:
            _COMPILE_CACHE.clear()
        _COMPILE_CACHE[key] = dict(res)
    return res


def same_bytecode(a: str, b: str) -> Optional[bool]:
    """True when both sources compile to identical stripped bytecode (=whitespace-only change)."""
    r = _call([{"op": "equiv", "a": _b64(a), "b": _b64(b)}], wall=20)
    res = (r.get("results") or [None])[0]
    if not res or not res.get("ok"):
        return None
    return bool(res.get("same"))


_UNDEF_RE = re.compile(r"attempt to (?:call|index|perform arithmetic on|concatenate|compare|get length of) "
                       r"a nil value \(global '([A-Za-z_][A-Za-z0-9_]*)'\)")


def _fix_str(s):
    return s


def run_sandbox(src: str, timeout: int = 8, max_retries: int = 6) -> dict:
    """Run `src` in the fake-Roblox sandbox.  If it dies on an undefined global we
    promote that global to a recording proxy and retry (up to max_retries)."""
    extra: list[str] = []
    last: dict = {}
    attempts = 0
    for _ in range(max_retries + 1):
        attempts += 1
        r = _call([{"op": "sandbox", "prelude": _b64(SANDBOX_LUA), "src": _b64(src), "extra": ",".join(extra), "timeout": timeout}],
                  wall=timeout + 12)
        res = (r.get("results") or [None])[0]
        if res is None:
            last = {"fatal": r.get("error") or "no result", "backend": r.get("backend")}
            break
        res["backend"] = r.get("backend")
        last = res
        if res.get("compile_error") or res.get("fatal"):
            break
        err = res.get("error") or ""
        m = _UNDEF_RE.search(err)
        if m and m.group(1) not in extra and err != "__TIMEOUT__":
            extra.append(m.group(1))
            continue
        break
    last["attempts"] = attempts
    last["extra_proxies"] = extra
    return last


# ─────────────────────────────────────────────
# Data / store
# ─────────────────────────────────────────────

DATA_DIR = Path(os.environ.get("DATA_DIR", "/tmp/luraph_runs"))
ADMIN_TOKEN = os.environ.get("ADMIN_TOKEN", "").strip()
_LOCK = threading.Lock()
_RUNS: dict[str, dict] = {}
_ORDER: list[str] = []


# ─────────────────────────────────────────────
# Multi-obfuscator VM profiles (GitHub 계열 시그니처 집약)
# Luraph / IronBrew / Prometheus / MoonSec / PSU / Hercules /
# MoonVeil / WeAreDevs / Boronide / LuaObfuscator / Clyde / generic
# ─────────────────────────────────────────────

VM_PROFILES = [
    {
        "id": "luraph",
        "name": "Luraph",
        "versions": ["14.7", "14.8", "14.9", "15.x", "15.1", "13.x", "12.x", "11.x", "10.x", "8.x", "7.x", "3.x", "2.x", "1.x"],
        "refs": [
            "https://github.com/coazy/luraph-v14.7-unwrap",
            "https://github.com/caomod2077/Deobfuscator-Luraph-V15",
            "https://github.com/KryptIT/luraph-v15-v14.x-deobfuscator",
            "https://github.com/binxgtl/luau-vmp-deobf",
            "https://github.com/4fundsagent-source/luraph-deobfuscator",
            "https://github.com/mehCake/luraph-deobfuscator-py",
            "https://github.com/VTILServer/Luraph",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [
            r"Luraph Obfuscator v\d+",
            r"This file was protected using Luraph",
            r"\[=*\[LPH[!%#$&\-:/]?",
            r"LPH_CRASH\s*\(",
            r"LPH_ENCSTR|LPH_ENCFUNC|LPH_NO_VIRTUALIZE|LPH_ATTRIBUTES",
            r"--\s*Luraph\s+Obfuscator",
            r"This VM can only run Luraph scripts",
            r"This VM only supports Luraph v\d+",
            r"Luraph decompression error",
            r"\\027LPH|\\x1bLPH",
        ],
        "vm_hints": [
            "base85+raw LZMA1 envelope (v14.7: lc=3 lp=0 pb=0, little-endian base85)",
            "custom register VM with parallel operand arrays",
            "setmetatable dispatch / SoA prototype",
            "load(interpreter)(bytecode) two-literal loader",
            "shortcut-dictionary base85 variant (Femboy/LILAC, Luau buffer) — per-sample digit weights",
        ],
        "weight": 10,
    },
    {
        "id": "ironbrew2",
        "name": "IronBrew2",
        "versions": ["2.7.0", "2.7.1"],
        "refs": [
            "https://github.com/axomtools/ironbrew2-deobfuscator",
            "https://github.com/Gork3m/IronBrew2-Deobfuscator",
            "https://github.com/Lethal-Luka/IronbrewDeobfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [
            r"IronBrew2?|IB_?OBF",
            r"getfenv\s*\(\s*0\s*\)",
            r"Wrap\.?Inst|Deserialize",
            r"SuperOp|superinstruction",
        ],
        "vm_hints": ["custom opcode table", "superinstructions", "stack/register hybrid"],
        "weight": 9,
    },
    {
        "id": "aztupbrew",
        "name": "AztupBrew",
        "versions": ["2.7.2"],
        "refs": [
            "https://github.com/axomtools/ironbrew2-deobfuscator",
            "https://github.com/Nik4oo/LuraphDeobfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"AztupBrew|Aztup"],
        "vm_hints": ["IronBrew2 fork", "same VM family"],
        "weight": 8,
    },
    {
        "id": "ironbrew1",
        "name": "IronBrew1",
        "versions": ["1.x"],
        "refs": [
            "https://github.com/terrorlua/obfuscator-samples",
            "https://luau.site/obfuscators/",
        ],
        "patterns": [r"IronBrew1|Ironbrew1|IB1_"],
        "vm_hints": ["legacy IB VM"],
        "weight": 6,
    },
    {
        "id": "ironbrew3",
        "name": "IronBrew3",
        "versions": ["3.x"],
        "refs": ["https://github.com/terrorlua/obfuscator-samples"],
        "patterns": [r"IronBrew3|Ironbrew3|IB3_"],
        "vm_hints": ["IB3 VM"],
        "weight": 5,
    },
    {
        "id": "prometheus",
        "name": "Prometheus / WeAreDevs",
        "versions": ["Vmify", "0.2.x", "latest"],
        "refs": [
            "https://github.com/0x251/Prometheus-DeobfuscatorV2",
            "https://github.com/prometheus-lua/Prometheus",
            "https://github.com/caomod2077/Prometheus-Deobfuscator",
            "https://github.com/NoName2323-wq/Epimetheus",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [
            r"Prometheus|WeAreDevs",
            r"PHASE_BOUNDARY",
            r"Vmify|ConstantArray",
            r"--\s*\[\[.*Prometheus",
            r"wearedevs\.net/obfuscator",
        ],
        "vm_hints": ["AST Vmify", "constant array encryption", "control-flow flatten"],
        "weight": 9,
    },
    {
        "id": "moonsec",
        "name": "MoonSec",
        "versions": ["v1", "v2", "v3"],
        "refs": [
            "https://github.com/luaprojects/moonsec-js-deobf",
            "https://github.com/tr4ash/moonsec-v3-deobfuscator",
            "https://github.com/tudear-dev/MOONSEC-V3-DEOBFUSCATOR-",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [
            r"MoonSec|Moonsec|moonsec",
            r"MS_\w+|Moon\s*Sec",
            r"return\s*\(function\s*\(\s*\.\.\.\s*\)\s*local\s+\w+\s*=\s*string\.char",
        ],
        "vm_hints": ["bytecode rewrite VM", "string table", "opcode map per build"],
        "weight": 8,
    },
    {
        "id": "moonveil",
        "name": "MoonVeil",
        "versions": ["1.4.5", "2.0.x", "2.1.0"],
        "refs": [
            "https://github.com/Nonition/MoonveilDeobfuscator",
            "https://github.com/UnstableGrape/Moonveil-1.4.5-Deobfuscator",
            "https://github.com/binxgtl/luau-vmp-deobf",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"MoonVeil|Moonveil|moonveil", r"Veil\s*v?\d"],
        "vm_hints": ["Luau protected payload", "custom VM", "function-mapping table"],
        "weight": 7,
    },
    {
        "id": "psu",
        "name": "PSU",
        "versions": ["4.0", "4.5"],
        "refs": [
            "https://github.com/memcpython/PSU-Deobfuscator",
            "https://github.com/Nik4oo/LuraphDeobfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"\bPSU\b|PSU_Obfuscator|Synapse.*PSU", r"PSU\s*4\.[05]"],
        "vm_hints": ["packed VM", "static devirtualizer", "superinstruction expansion"],
        "weight": 7,
    },
    {
        "id": "hercules",
        "name": "Hercules",
        "versions": ["1.6.x", "2.0.1", "2.x"],
        "refs": [
            "https://github.com/zeusssz/hercules-obfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
            "https://github.com/1-3-7/disrobe",
        ],
        "patterns": [r"Hercules|BytecodeEncoder"],
        "vm_hints": ["static payload decode", "bytecode conversion"],
        "weight": 6,
    },
    {
        "id": "boronide",
        "name": "Boronide",
        "versions": ["0.4.0", "0.5.0", "0.6.0"],
        "refs": [
            "https://github.com/Nik4oo/LuraphDeobfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"Boronide"],
        "vm_hints": ["VM-protected Lua chunks", "Rerubi/FiOne family"],
        "weight": 5,
    },
    {
        "id": "luaobfuscator",
        "name": "LuaObfuscator.com / Ferib",
        "versions": ["0.10.x", "Chaotic"],
        "refs": [
            "https://www.deobfuscate.su/",
            "https://github.com/terrorlua/obfuscator-samples",
            "https://github.com/1-3-7/disrobe",
        ],
        "patterns": [r"LuaObfuscator|Ferib|Obfuscator\.com", r"Chaotic\s*(Good|Evil)"],
        "vm_hints": ["opcode mapping", "symbolic lift"],
        "weight": 6,
    },
    {
        "id": "clyde",
        "name": "Clyde Protection",
        "versions": ["V2-V6"],
        "refs": [
            "https://github.com/sfr-development/Lua-Obfuscator-Clyde-Protection",
            "https://github.com/Pajt9whauht283as/MULTI-DEOBFUSCATOR",
        ],
        "patterns": [r"Clyde|CLYDE_"],
        "vm_hints": ["stack/register dual VM"],
        "weight": 5,
    },
    {
        "id": "fuscator77",
        "name": "77fuscator",
        "versions": ["0.6.x"],
        "refs": [
            "https://github.com/Pajt9whauht283as/MULTI-DEOBFUSCATOR",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"77fuscator|77Fuscator|fuscator77"],
        "vm_hints": ["VM to luac", ".NET peels"],
        "weight": 5,
    },
    {
        "id": "goofyscator",
        "name": "Goofyscator",
        "versions": ["V10", "V10.1", "V11"],
        "refs": [
            "https://github.com/neosnappp/obfuscator-samples",
            "https://scriptdumper.com/deobfuscator",
        ],
        "patterns": [r"GoofyScator|Goofyscator|Goofy\s*Scator"],
        "vm_hints": ["Roblox scene VM"],
        "weight": 5,
    },
    {
        "id": "ironveil",
        "name": "Ironveil",
        "versions": ["v1"],
        "refs": [
            "https://github.com/Pajt9whauht283as/MULTI-DEOBFUSCATOR",
            "https://scriptdumper.com/deobfuscator",
        ],
        "patterns": [r"Ironveil|IronVeil"],
        "vm_hints": ["bytecode lift"],
        "weight": 5,
    },
    {
        "id": "synapsexen",
        "name": "SynapseXen",
        "versions": ["*"],
        "refs": ["https://github.com/terrorlua/obfuscator-samples"],
        "patterns": [r"SynapseXen|Synapse\s*Xen"],
        "vm_hints": ["Synapse-related VM"],
        "weight": 4,
    },
    {
        "id": "wynfuscate",
        "name": "wYnFuscate / Wynfuscate",
        "versions": ["v5"],
        "refs": [
            "https://github.com/terrorlua/obfuscator-samples",
            "https://luau.site/",
        ],
        "patterns": [r"wYnFuscate|Wynfuscate|WynFuscate"],
        "vm_hints": ["commercial Luau protector"],
        "weight": 4,
    },
    {
        "id": "centurion",
        "name": "Centurion",
        "versions": ["*"],
        "refs": [
            "https://github.com/neosnappp/obfuscator-samples",
            "https://github.com/Pajt9whauht283as/MULTI-DEOBFUSCATOR",
        ],
        "patterns": [r"Centurion"],
        "vm_hints": ["static + sandbox lift"],
        "weight": 4,
    },
    {
        "id": "luast",
        "name": "Luast",
        "versions": ["1.0.1"],
        "refs": [
            "https://github.com/neosnappp/obfuscator-samples",
            "https://luau.site/obfuscators/",
        ],
        "patterns": [r"\bLuast\b"],
        "vm_hints": ["legacy Luau obfuscator"],
        "weight": 3,
    },
    {
        "id": "galactic",
        "name": "Galactic",
        "versions": ["v1.9"],
        "refs": ["https://github.com/neosnappp/obfuscator-samples"],
        "patterns": [r"Galactic"],
        "vm_hints": ["scene obfuscator"],
        "weight": 3,
    },
    {
        "id": "obscura",
        "name": "Obscura",
        "versions": ["1.1.0"],
        "refs": [
            "https://github.com/vo3pal/obscura",
            "https://github.com/p4inz-code/obscura",
        ],
        "patterns": [r"Obscura|--\s*!nocheck.*Obscura"],
        "vm_hints": ["Luau rename+string+optional VM"],
        "weight": 3,
    },
    {
        "id": "generic_vm",
        "name": "Generic custom VM",
        "versions": ["*"],
        "refs": [
            "https://github.com/1-3-7/disrobe",
            "https://github.com/terrorlua/obfuscator-samples",
            "https://github.com/Xyraniz/Obfuscator-Samples",
        ],
        "patterns": [
            r"while\s+true\s+do\s*local\s+\w+\s*=\s*\w+\[\w+\]",
            r"opcodes?\s*=\s*\{",
            r"instruction\s*pointer|\bpc\s*=\s*\w+\s*\+\s*1",
            r"stack\s*\[\s*\w+\s*\]\s*=",
        ],
        "vm_hints": ["dispatch loop", "opcode table", "stack machine"],
        "weight": 3,
    },

    {
        "id": "asteria",
        "name": "Asteria",
        "versions": ["v1.0.0"],
        "refs": [
            "https://github.com/Xyraniz/Obfuscator-Samples",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"Asteria|ASTERIA"],
        "vm_hints": ["Roblox scene obfuscator", "string+control flow"],
        "weight": 4,
    },
    {
        "id": "dexfuscator",
        "name": "Dexfuscator",
        "versions": ["v5.4"],
        "refs": [
            "https://github.com/Xyraniz/Obfuscator-Samples",
        ],
        "patterns": [r"Dexfuscator|DexFuscator"],
        "vm_hints": ["bytecode protection"],
        "weight": 4,
    },
    {
        "id": "realvux",
        "name": "RealVuxObfuscate",
        "versions": ["v1.2.5"],
        "refs": [
            "https://github.com/Xyraniz/Obfuscator-Samples",
        ],
        "patterns": [r"RealVux|RealVuxObfuscate"],
        "vm_hints": ["Lua obfuscator family"],
        "weight": 3,
    },
    {
        "id": "azt",
        "name": "AZT Obfuscator",
        "versions": ["current"],
        "refs": [
            "https://github.com/aztvn/AZT-Obfuscator-Soucre",
            "https://aztvn.top",
        ],
        "patterns": [r"AZT|AZT_OBFUSCATOR|aztvn"],
        "vm_hints": ["Luau VM + AST", "RC4 + polymorphic IR", "pure Luau bytecode VM"],
        "weight": 5,
    },
    {
        "id": "zerolua",
        "name": "Zero Lua",
        "versions": ["current"],
        "refs": [
            "https://github.com/FakeModz/Zero-Lua-Roblox-Obfuscator",
            "https://zerolua.pages.dev",
        ],
        "patterns": [r"Zero\s*Lua|ZeroLua|zerolua"],
        "vm_hints": ["Poly-VM", "Galois dynamic dispatch", "control flow flatten"],
        "weight": 5,
    },
    {
        "id": "mathobf",
        "name": "MathOBF / Ultimate VM",
        "versions": ["1.x"],
        "refs": [
            "https://github.com/0xXrer/MathOBF-lua",
        ],
        "patterns": [r"MathOBF|Ultimate.*Obfuscator|vm_obfuscator"],
        "vm_hints": ["multi-layer VM", "mathematical expression replace", "custom opcodes"],
        "weight": 4,
    },
    {
        "id": "rbxlua",
        "name": "RBXLuaObfuscator",
        "versions": ["1.x"],
        "refs": [
            "https://github.com/kosuke14/RBXLuaObfuscator",
        ],
        "patterns": [r"RBXLua|RBXLuaObfuscator"],
        "vm_hints": ["no loadstring", "Roblox Lua 5.1 / Luau"],
        "weight": 3,
    },
    {
        "id": "darksec",
        "name": "DarkSec",
        "versions": ["*"],
        "refs": [
            "https://github.com/1-3-7/disrobe",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [r"DarkSec|Dark\s*Sec"],
        "vm_hints": ["VM family covered by disrobe"],
        "weight": 4,
    },
    {
        "id": "slua",
        "name": "SLua",
        "versions": ["*"],
        "refs": [
            "https://github.com/1-3-7/disrobe",
        ],
        "patterns": [r"\bSLua\b|SLua_"],
        "vm_hints": ["disrobe peeler target"],
        "weight": 3,
    },
    {
        "id": "wearedevs",
        "name": "WeAreDevs Obfuscator",
        "versions": ["prometheus-backend"],
        "refs": [
            "https://wearedevs.net/obfuscator",
            "https://github.com/prometheus-lua/Prometheus",
        ],
        "patterns": [r"wearedevs\.net/obfuscator|WeAreDevs"],
        "vm_hints": ["Prometheus based free hosted"],
        "weight": 6,
    },

    # ── v3: 20 additional families ──
    {"id": "luarmor", "name": "Luarmor", "versions": ["loader"], "refs": ["https://github.com/Federal9999/Luarmor"],
     "patterns": [r"Luarmor|luarmor\.net|script_key\s*=\s*[\"']"], "vm_hints": ["remote-payload loader (페이로드는 서버에서만 옴, 오프라인 복원 불가)"], "weight": 6},
    {"id": "fione", "name": "FiOne / Rerubi", "versions": ["*"], "refs": ["https://github.com/Rerumu/FiOne"],
     "patterns": [r"lua_wrap_state|stm_lua_func|lua_bc_to_state|\bFiOne\b|Rerubi"], "vm_hints": ["Lua 5.1 bytecode interpreter in Lua"], "weight": 7},
    {"id": "byteluaobf", "name": "ByteLuaObfuscator", "versions": ["*"], "refs": ["https://github.com/kosuke14/ByteLuaObfuscator"],
     "patterns": [r"ByteLua(?:Obfuscator)?"], "vm_hints": ["bytecode VM"], "weight": 5},
    {"id": "lennyobf", "name": "LennyObf", "versions": ["*"], "refs": ["https://github.com/asstralnetwork/LennyObf"],
     "patterns": [r"LennyObf|Lenny\s*Obf"], "vm_hints": ["Lua obfuscator"], "weight": 4},
    {"id": "luaxen", "name": "LuaXen", "versions": ["*"], "refs": ["https://github.com/bytexenon/luaxen"],
     "patterns": [r"LuaXen|Xen\s*Obfuscator"], "vm_hints": ["Lua obfuscator"], "weight": 4},
    {"id": "fusgato", "name": "Fusgato", "versions": ["v1"], "refs": ["https://github.com/peardel/fusgato-v1"],
     "patterns": [r"[Ff]usgato"], "vm_hints": ["Lua obfuscator"], "weight": 4},
    {"id": "luarlua", "name": "LuarLua", "versions": ["*"], "refs": ["https://devforum.roblox.com/t/luarlua-obfuscator/1555353"],
     "patterns": [r"Luar\s*Lua"], "vm_hints": ["Lua obfuscator"], "weight": 3},
    {"id": "jnkie", "name": "Jnkie", "versions": ["*"], "refs": [],
     "patterns": [r"[Jj]nkie"], "vm_hints": ["commercial Luau protector"], "weight": 4},
    {"id": "luasrcdiet", "name": "LuaSrcDiet (minifier)", "versions": ["*"], "refs": ["https://github.com/jirutka/luasrcdiet"],
     "patterns": [r"LuaSrcDiet"], "vm_hints": ["minifier only, no VM"], "weight": 3},
    {"id": "luamin", "name": "luamin (minifier)", "versions": ["*"], "refs": ["https://github.com/mathiasbynens/luamin"],
     "patterns": [r"\bluamin\b"], "vm_hints": ["minifier only, no VM"], "weight": 2},
    {"id": "luashield", "name": "LuaShield", "versions": ["*"], "refs": [],
     "patterns": [r"[Ll]ua\s*[Ss]hield"], "vm_hints": ["Lua protector"], "weight": 4},
    {"id": "luacrypt", "name": "LuaCrypt", "versions": ["*"], "refs": [],
     "patterns": [r"[Ll]ua\s*[Cc]rypt"], "vm_hints": ["encrypted loader"], "weight": 4},
    {"id": "xfuscator", "name": "Xfuscator", "versions": ["*"], "refs": [],
     "patterns": [r"[Xx][Ff]uscator"], "vm_hints": ["Lua obfuscator"], "weight": 4},
    {"id": "konkon", "name": "Konkon", "versions": ["*"], "refs": [],
     "patterns": [r"\bKonkon\b"], "vm_hints": ["Lua obfuscator"], "weight": 3},
    {"id": "ironbrew_reborn", "name": "IronBrew Reborn", "versions": ["*"], "refs": ["https://github.com/terrorlua/obfuscator-samples"],
     "patterns": [r"IronBrew\s*Reborn|IB\s*Reborn"], "vm_hints": ["IronBrew2 derivative"], "weight": 6},
    # ── v3.1: 업로드 샘플 분석으로 추가 (LILAC / HarryLua / Decompy 부분출력) ──
    {"id": "femboy_lilac", "name": "Femboy Obfuscator (LILAC / lilac.su)", "versions": ["v16.3"], "refs": ["https://lilac.su/"],
     "patterns": [r"protected using Femboy Obfuscator", r"Femboy\s+Obfuscator\s+v\d+", r"lilac\.su"],
     "vm_hints": ["Luraph 호환 LPH 봉투 (Luau buffer 계열)",
                  "단축사전 base85: 단축문자 10개(공백 포함) → 5글자 그룹, 자리 가중치 샘플별 순열",
                  "raw LZMA1 lc=3 lp=0 pb=0 (인라인 range decoder)",
                  "블롭 2개: [VM 인터프리터 소스, VM 바이트코드]"],
     "weight": 8},
    {"id": "luraph_luau_buffer", "name": "Luraph-style Luau buffer envelope", "versions": ["*"], "refs": [],
     "patterns": [r"return\s+setmetatable\(\{[^\n]{0,200}?(?:buffer\.(?:writeu8|writeu32|readu8|fromstring)|\[=*\[LPH)"],
     "tail_patterns": [r"\}\s*,\s*\{\s*\}\s*\)\s*:\s*[A-Za-z_]\w*\s*\(\s*\)\s*\(\s*\.\.\.\s*\)\s*;?\s*\Z"],
     "vm_hints": ["return setmetatable({…buffer.*…},{}):X()(...) 로더 형태", "Luau 전용(buffer 라이브러리) — 일반 Lua 5.1 에서는 실행 불가"],
     "weight": 4},
    {"id": "harrylua", "name": "HarryLua VM", "versions": ["v12.0"], "refs": [],
     "patterns": [r"Protected by HarryLua", r"HarryLua\s+VM\s+v?\d+(?:\.\d+)?",
                  r"\(getfenv and getfenv\(\)\) or _ENV or _G;\s*local\s+\w+\s*,\s*\w+\s*=\s*string\.char\s*,\s*table\.concat"],
     "vm_hints": ["문자열 디코더: char=(b-K-(i-1)*STEP)%256 (숫자 배열)",
                  "opcode 비교가 산술 상수식 (0x2D83-0x2CA0 …)",
                  "분석툴 이름 검사(Cobalt, ConstantDumper, HttpSpy, Hydroxide, SimpleSpy, TurtleSpy)",
                  "getrawmetatable / islclosure 환경 프로브"],
     "weight": 8},
    {"id": "decompy_trace", "name": "Decompy/unveilr 부분 출력 (중단된 트레이스)", "versions": ["*"], "refs": [],
     "patterns": [r"Decompy\s*를", r"unveilr"],
     "tail_patterns": [r"too many operations"],
     "vm_hints": ["이전 복원기가 연산 한도로 중단한 불완전 출력 — 새 VM이 아님",
                  "Regex/Regex_2 = buffer.fromstring(LPH 블롭) + writeu32 디코드 진행 덤프",
                  "원본 보호 스크립트로 재복원 필요"],
     "weight": 8},
    # Luraph generation-specific VM layouts observed in supplied samples.
    {"id": "luraph_v14_legacy_closure_vm", "name": "Luraph v14.4/v14.6 legacy closure VM", "versions": ["14.4.2", "14.6"], "refs": [],
     "patterns": [r"This file was protected using Luraph Obfuscator v14\.(?:4(?:\.2)?|6)\b"],
     "vm_hints": ["LPH base85 envelope with big-endian >I4 word packing", "legacy closure/table VM wrapper", "transport peel is distinct from bytecode decryption and lifting"], "weight": 12, "scan": "body"},
    {"id": "luraph_v14_dispatch", "name": "Luraph v14.x dispatch VM", "versions": ["14.4", "14.6", "14.7"], "refs": [],
     "patterns": [r"This file was protected using Luraph Obfuscator v14\."],
     "vm_hints": ["LPH envelope + generated helper table", "register/operand-array dispatcher", "Luau numeric literals and control-flow extensions"], "weight": 9, "scan": "body"},
    {"id": "luraph_v15_buffer_dispatch", "name": "Luraph v15.x buffer dispatcher", "versions": ["15.0", "15.2"], "refs": [],
     "patterns": [r"This file was protected using Luraph Obfuscator v15\.", r"buffer\.(?:fromstring|writeu32|readu8)"],
     "vm_hints": ["buffer-backed bytecode reader", "setmetatable VM helper table", "numeric opcode dispatcher"], "weight": 9, "scan": "body"},
    {"id": "luraph_cross_version_static_vm", "name": "Luraph cross-version static VM registry",
     "versions": ["13.x", "14.x", "15.x", "16.x", "unknown"],
     "refs": [], "patterns": [r"This file was protected using Luraph Obfuscator v(?:13|14|15|16)\\.", r"Luraph Obfuscator v\\d+"],
     "vm_hints": ["version header registry", "conservative string/API extraction", "static VM structure inventory", "verified per-version opcode lifters take precedence"],
     "weight": 6, "scan": "body"},
    # structural families (no name; detected by shape, scanned over whole file)
    {"id": "luac_bytecode", "name": "Precompiled Lua bytecode (luac)", "versions": ["5.1", "5.2", "5.3", "5.4"], "refs": [],
     "patterns": [r"\A\x1bLua"], "vm_hints": ["binary chunk – 실행만 가능, 소스 디컴파일 불가"], "weight": 9, "scan": "body"},
    {"id": "luajit_bytecode", "name": "LuaJIT bytecode", "versions": ["2.0", "2.1"], "refs": [],
     "patterns": [r"\A\x1bLJ"], "vm_hints": ["binary chunk"], "weight": 9, "scan": "body"},
    {"id": "b64_loadstring", "name": "base64/decoder → loadstring wrapper", "versions": ["*"], "refs": [],
     "patterns": [r"load(?:string)?\s*\(\s*[\w.:]*(?:decode|base64|b64|decrypt|unpack)\w*\s*\("], "vm_hints": ["단일 레이어 래퍼 – 샌드박스 loadstring 캡처로 복원"], "weight": 5, "scan": "body"},
    {"id": "char_packer", "name": "string.char array packer", "versions": ["*"], "refs": [],
     "patterns": [r"string\.char\s*\(\s*(?:\d+\s*,\s*){8,}"], "vm_hints": ["숫자 배열로 숨긴 문자열"], "weight": 3, "scan": "body"},
    {"id": "xor_decrypt", "name": "XOR string decryptor", "versions": ["*"], "refs": [],
     "patterns": [r"bxor[\s\S]{0,200}string\.(?:byte|char)|string\.(?:byte|char)[\s\S]{0,200}bxor"], "vm_hints": ["런타임 복호화 – 샌드박스가 복호화 문자열을 덤프"], "weight": 4, "scan": "body"},
    {"id": "luraph_v15_1", "name": "Luraph v15.1 buffer/metatable VM", "versions": ["15.1"],
     "refs": ["https://github.com/terrorlua/obfuscator-samples/tree/main/Luraph/v15.1",
              "https://github.com/ServerDeadd/Luraph-v15.1-Deobfuscator"],
     "patterns": [
         r"This file was protected using Luraph Obfuscator v15\.1\b"
     ],
     "vm_hints": [
         "v15.1: return setmetatable({...}) shell with buffer.* + bit32.* API table",
         "payload in long-bracket LPH? / LPH% stream (buffer-backed, not dual base85+LZMA like v14.7)",
         "lazy constant decrypt (LPH_ENCSTR / LPH_ENCFUNC style) requires live sandbox for full lift",
         "dispatch is flattened while/if-tree over virtual opcodes; anti-tamper LPH_CRASH paths present"
     ],
     "weight": 12, "scan": "body"},
]



LURAPH_FAMILY = {"luraph", "femboy_lilac", "luraph_luau_buffer", "luraph_v14_legacy_closure_vm", "luraph_v14_dispatch", "luraph_v15_buffer_dispatch", "luraph_v15_1", "luraph_cross_version_static_vm"}


def detect_all_vms(source: str) -> list[dict]:
    """여러 난독화기/VM 동시 매칭 (하나만 고르지 않음)"""
    head = source[:8000]
    body = source[:250000]
    tail = source[-6000:]
    hits = []
    for prof in VM_PROFILES:
        score = 0
        matched = []
        for pat in prof["patterns"]:
            if re.search(pat, body if ("LPH" in pat or "while" in pat or prof.get("scan") == "body") else head, re.I):
                score += prof["weight"]
                matched.append(pat[:40])
        for pat in prof.get("tail_patterns", []):
            if re.search(pat, tail, re.I):
                score += prof["weight"]
                matched.append("tail:" + pat[:34])
        if score > 0:
            hits.append({
                "id": prof["id"],
                "name": prof["name"],
                "versions": prof["versions"],
                "score": score,
                "matched": matched,
                "vm_hints": prof["vm_hints"],
                "refs": prof["refs"],
            })
    hits.sort(key=lambda x: -x["score"])
    return hits


def save_vm_profiles_to_disk():
    """서버 DATA_DIR 에 VM 프로파일 전체 저장"""
    _ensure_data()
    path = DATA_DIR / "vm_profiles.json"
    try:
        path.write_text(json.dumps(VM_PROFILES, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception:
        pass
    return str(path)


def handle_by_family(source: str, hits: list[dict]) -> dict:
    """
    감지된 모든 패밀리에 대해 적용 가능한 정적 복구를 누적.
    완전 리프팅이 아닌 best-effort 멀티 패스. 모든 처리는 서버에서 수행.
    """
    steps = []
    out = source
    dump_extra = {"families": [h["id"] for h in hits]}

    _ids0 = {h["id"] for h in hits}
    if _ids0 == {"decompy_trace"}:
        info = analyze_decompy_trace(source)
        prog = ", ".join(f"{k}: writeu32 {v['writeu32']}회 / 마지막 offset {v['last_offset']}" for k, v in info["decode_progress"].items())
        d = dump_constants_and_strings("")
        d.update(dump_extra)
        d["decompy_trace"] = info
        header = (
            "-- [multi-vm engine] Decompy/unveilr 부분 출력으로 판정\n"
            "-- 이 파일은 새로운 VM이 아니라, 이전 복원기가 연산 한도(too many operations)로 중단한 불완전 트레이스입니다.\n"
            f"-- 진행 상황: {prog}\n"
            "-- 안에 든 LPH 블롭 literal 길이: " + ", ".join(f"{k}={v}" for k, v in info["literals"].items()) + "\n"
            "-- → 원본 보호 스크립트(LPH 블롭 + 단축사전 포함)를 다시 올리면 정적 디코더로 복원됩니다.\n"
        )
        return {"ok": False, "status": "unresolved", "source": header, "dump": d,
                "steps": ["decompy trace detected (aborted by op limit)"],
                "mode": "multi:decompy_trace", "hits": hits}

    # 공통 안티탬퍼
    out, at_logs = neutralize_anti_tamper(out)
    steps.extend(at_logs)

    # Roblox 환경 적용 (덤프 안정화)
    out, rbx_notes = apply_roblox_env_notes(out, dump_extra)
    steps.extend(rbx_notes)

    ids = {h["id"] for h in hits}

    if ids & LURAPH_FAMILY:
        try:
            structured = peel_lph_layers(out)
            dump_extra["lph_layers"] = [
                {"kind": L["kind"], "size": L["size"], "raw_head": L.get("raw_head"), "variant": L.get("variant")}
                for L in structured.get("layers") or []
            ]
            if structured.get("interpreter"):
                out = structured["interpreter"]
                steps.append(
                    f"luraph v14.7-style peel: interpreter={len(out)}B "
                    f"bytecode_layers={structured.get('n_bytecode', 0)}"
                )
            else:
                peeled = peel_lph(out)
                if peeled:
                    out = max((t for t in peeled if not t.startswith("-- [decomrap:lph-bytecode")), key=len, default=peeled[0])
                    steps.append(f"luraph peel chunks={len(peeled)}")
        except Exception as e:
            peeled = peel_lph(out)
            if peeled:
                out = max(peeled, key=len)
                steps.append(f"luraph peel chunks={len(peeled)} (fallback: {e})")

    if "harrylua" in ids:
        out, hl = decode_harrylua_strings(out)
        if hl.get("count"):
            dump_extra["harrylua"] = hl
            steps.append(f"HarryLua strings decoded={hl['count']} (K={hl['K']}, step={hl['step']})")
            if hl.get("anti_analysis_names"):
                steps.append("anti-analysis name checks: " + ", ".join(hl["anti_analysis_names"]))

    if "prometheus" in ids or "psu" in ids or "wearedevs" in ids:
        tables = re.findall(r"\{\s*(?:[\"'][^\"']+[\"']\s*,\s*){5,}", out[:100000])
        steps.append(f"prometheus-like string tables≈{len(tables)}")
        b64 = re.findall(r"[\"']([A-Za-z0-9+/]{40,}={0,2})[\"']", out[:150000])
        decoded = []
        for b in b64[:30]:
            try:
                raw = base64.b64decode(b)
                if all(32 <= c < 127 or c in (9, 10, 13) for c in raw[:50]):
                    decoded.append(raw.decode("utf-8", "ignore"))
            except Exception:
                pass
        if decoded:
            steps.append(f"base64 strings decoded={len(decoded)}")
            dump_extra["b64_decoded"] = decoded[:40]

    if "ironbrew2" in ids or "moonsec" in ids or "generic_vm" in ids or "zerolua" in ids:
        disp = len(re.findall(r"while\s+true\s+do", out))
        steps.append(f"dispatch-like while-true={disp}")
        hexes = re.findall(r"(?:\\x[0-9a-fA-F]{2}){4,}", out[:100000])
        restored = []
        for h in hexes[:20]:
            try:
                bs = bytes(int(x, 16) for x in re.findall(r"\\x([0-9a-fA-F]{2})", h))
                restored.append(bs.decode("utf-8", "ignore"))
            except Exception:
                pass
        if restored:
            dump_extra["hex_strings"] = restored[:30]
            steps.append(f"hex escapes decoded={len(restored)}")

    if "moonveil" in ids or "hercules" in ids or "boronide" in ids or "clyde" in ids or "luaobfuscator" in ids or "azt" in ids:
        steps.append("family noted — applying generic structural cleanup")

    if "rbxlua" in ids or dump_extra.get("roblox_env"):
        steps.append("Roblox/Luau env stub applied (server-side, no execution)")

    out = structural_cleanup(out)
    out = decode_string_char_calls(out)
    d = dump_constants_and_strings(out)
    d.update(dump_extra)

    header_lines = [
        "-- [multi-vm engine] detected: " + ", ".join(f"{h['name']}(score={h['score']})" for h in hits[:5]),
        "-- steps: " + "; ".join(steps),
        "-- refs: " + ", ".join(hits[0]["refs"][:2] if hits else []),
    ]
    if d.get("roblox_env"):
        header_lines.append("-- roblox_env: server stub active (game/workspace/Instance/task/...)")
    header = "\n".join(header_lines) + "\n\n"

    lph_recovered = bool((ids & LURAPH_FAMILY) and peel_lph(source))
    partial = (
        out != source
        or bool(d.get("decoded_string_char") or d.get("decoded_hex"))
        or bool(dump_extra.get("b64_decoded") or dump_extra.get("hex_strings"))
        or bool(rbx_notes)
    )
    status = "complete" if lph_recovered else ("partial" if partial else "unresolved")
    return {
        "ok": status == "complete",
        "status": status,
        "source": header + out[:150000],
        "dump": d,
        "steps": steps,
        "mode": "multi:" + "+".join(h["id"] for h in hits[:4]) if hits else "multi:none",
        "hits": hits,
    }




def _ensure_data():
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        (DATA_DIR / "vm_cache").mkdir(exist_ok=True)
    except Exception:
        pass


def _fp(source: str) -> str:
    head = source[:1500]
    return hashlib.sha1(f"{len(source)}|{head[:200]}".encode("utf-8", "ignore")).hexdigest()[:16]


# ─────────────────────────────────────────────
# 1) Real code analysis (not just header string)
# ─────────────────────────────────────────────

@dataclass
class Analysis:
    obfuscator: str
    version: Optional[str]
    major: Optional[int]
    confidence: float
    features: dict
    notes: list[str]
    is_plain_lua: bool
    complexity: str  # low/medium/high


def analyze_code(source: str) -> Analysis:
    notes: list[str] = []
    features: dict[str, Any] = {
        "size": len(source),
        "lines": source.count("\n") + 1,
        "functions": len(re.findall(r"\bfunction\b", source)),
        "locals": len(re.findall(r"\blocal\b", source)),
        "strings": len(re.findall(r"[\"'].*?[\"']", source[:200000])),
        "lph_payloads": len(re.findall(r"\[=*\[LPH", source)),
        "setmetatable": source.count("setmetatable"),
        "getmetatable": source.count("getmetatable"),
        "loadstring": len(re.findall(r"\bload(?:string)?\b", source)),
        "string_char": len(re.findall(r"string\.char", source)),
        "string_byte": len(re.findall(r"string\.byte", source)),
        "bit32": len(re.findall(r"\bbit32\b", source)),
        "buffer": len(re.findall(r"\bbuffer\b", source)),
        "pcall": len(re.findall(r"\bpcall\b", source)),
        "while_true": len(re.findall(r"while\s+true\s+do", source)),
        "goto_style": len(re.findall(r"\bgoto\b|\b::\w+::", source)),
        "hex_escapes": len(re.findall(r"\\x[0-9a-fA-F]{2}", source[:100000])),
        "long_lines": sum(1 for ln in source.splitlines() if len(ln) > 500),
        "print_calls": len(re.findall(r"\bprint\s*\(", source)),
        "anti_tamper_hints": 0,
    }

    head = source[:2500]
    ver = None
    major = None
    obf = "unknown"
    conf = 0.0

    m = re.search(
        r"This file was protected using Luraph Obfuscator v(\d+)(?:\.(\d+)(?:\.(\d+))?)?",
        head,
        re.I,
    )
    if m:
        major = int(m.group(1))
        ver = f"{major}.{m.group(2) or '0'}" + (f".{m.group(3)}" if m.group(3) else "")
        obf = "Luraph"
        conf = 0.98
        notes.append(f"Luraph header detected: v{ver}")

    if conf < 0.9 and features["lph_payloads"] > 0:
        obf = "Luraph"
        conf = max(conf, 0.75)
        major = major or (15 if features["setmetatable"] > 5 else 14)
        ver = ver or (f"{major}.x")
        notes.append(f"LPH payloads={features['lph_payloads']}")

    if conf < 0.7 and re.search(
        r"return\s+setmetatable\s*\(\s*\{[^}]{0,200}\[\d+\]\s*=", head, re.S
    ):
        obf = "Luraph"
        major = 15
        ver = ver or "15.x"
        conf = max(conf, 0.7)
        notes.append("v15 setmetatable VM shape")

    # IronBrew / Prometheus heuristics
    if re.search(r"IronBrew|IB_OBF", head, re.I):
        obf, conf = "IronBrew", max(conf, 0.7)
        notes.append("IronBrew signature")
    if re.search(r"Prometheus|PSU_", head, re.I):
        obf, conf = "Prometheus", max(conf, 0.7)
        notes.append("Prometheus signature")

    # Anti-tamper density
    at = 0
    for pat in [
        r"LPH_CRASH",
        r"debug\.(getinfo|traceback|sethook)",
        r"getfenv|setfenv",
        r"newproxy",
        r"rawequal\s*\(",
        r"check.*?tamper|anti.?tamper",
    ]:
        at += len(re.findall(pat, source[:150000], re.I))
    features["anti_tamper_hints"] = at
    if at >= 5:
        notes.append(f"anti-tamper density HIGH ({at})")
    elif at >= 1:
        notes.append(f"anti-tamper density LOW ({at})")
    else:
        notes.append("anti-tamper density NONE/weak")

    # Multi-VM scan
    vm_hits = detect_all_vms(source)
    features["vm_hits"] = [
        {"id": h["id"], "name": h["name"], "score": h["score"]} for h in vm_hits[:8]
    ]
    if vm_hits and conf < 0.9:
        top = vm_hits[0]
        obf = top["name"]
        conf = max(conf, min(0.95, 0.4 + top["score"] / 30))
        notes.append("multi-detect: " + ", ".join(f"{h['id']}:{h['score']}" for h in vm_hits[:5]))

    # Plain / light obfuscation?
    is_plain = False
    if conf < 0.5:
        if features["functions"] + features["locals"] > 0 and features["long_lines"] < 3:
            is_plain = True
            obf = "none/plain"
            conf = 0.6
            notes.append("plain or lightly obfuscated Lua")
        elif features["string_char"] > 5 or features["hex_escapes"] > 10:
            obf = "generic-string-obfuscation"
            conf = 0.55
            notes.append("string.char / hex escape obfuscation")
        else:
            notes.append("unrecognized — multi-vm + structural dump still runs")

    # complexity
    score = (
        features["lph_payloads"] * 3
        + features["while_true"]
        + features["setmetatable"]
        + features["long_lines"]
        + at
    )
    complexity = "high" if score > 20 else "medium" if score > 5 else "low"

    return Analysis(obf, ver, major, conf, features, notes, is_plain, complexity)


# ─────────────────────────────────────────────
# 2) Dump + anti-tamper handling
# ─────────────────────────────────────────────

def neutralize_anti_tamper(source: str) -> tuple[str, list[str]]:
    """정적 안티탬퍼 무력화 — 크래시/훅/환경검사 패치 후 덤프 가능 상태로 (서버 전용)"""
    logs = []
    out = source
    replacements = [
        (r"LPH_CRASH\s*\(\s*\)", "((function() end)())", "LPH_CRASH -> nop"),
        (r"LPH_NO_VIRTUALIZE", "-- LPH_NO_VIRTUALIZE", "LPH_NO_VIRTUALIZE comment"),
        (r"error\s*\(\s*[\"'](?:tamper|detected|banned|invalid|cheat|exploit)[^\"']*[\"']\s*\)", "((nil))", "tamper error -> nop"),
        (r"debug\.sethook\s*\([^)]*\)", "((nil))", "debug.sethook neutralized"),
        (r"debug\.getinfo\s*\([^)]*\)", "({source='=stdin',what='Lua',name='stub'})", "debug.getinfo stub"),
        (r"debug\.getlocal\s*\([^)]*\)", "nil", "debug.getlocal neutralized"),
        (r"debug\.setlocal\s*\([^)]*\)", "nil", "debug.setlocal neutralized"),
        (r"while\s+true\s+do\s*end", "do end", "empty infinite loop removed"),
        (r"getfenv\s*\(\s*0\s*\)", "getfenv(1)", "getfenv(0) softened"),
        (r"newproxy\s*\(\s*true\s*\)", "({})", "newproxy(true) -> table"),
        # Roblox / Luau common anti-tamper & env checks
        (r"syn\s*\.\s*protect_gui\s*\([^)]*\)", "((nil))", "syn.protect_gui nop"),
        (r"getrawmetatable\s*\([^)]*\)", "getmetatable({})", "getrawmetatable softened"),
        (r"setreadonly\s*\([^)]*\)", "((nil))", "setreadonly nop"),
        (r"isreadonly\s*\([^)]*\)", "false", "isreadonly -> false"),
        (r"checkcaller\s*\(\s*\)", "true", "checkcaller -> true"),
        (r"islclosure\s*\([^)]*\)", "true", "islclosure -> true"),
        (r"iscclosure\s*\([^)]*\)", "false", "iscclosure -> false"),
        (r"hookfunction\s*\([^)]*\)", "function() end", "hookfunction nop"),
        (r"hookmetamethod\s*\([^)]*\)", "function() end", "hookmetamethod nop"),
        (r"newcclosure\s*\(\s*function", "function", "newcclosure stripped"),
        (r"getnamecallmethod\s*\(\s*\)", "'GetService'", "getnamecallmethod stub"),
    ]
    for pat, rep, msg in replacements:
        new, n = re.subn(pat, rep, out, flags=re.I)
        if n:
            out = new
            logs.append(f"{msg} x{n}")
    return out, logs



def dump_constants_and_strings(source: str) -> dict:
    """정적 메모리 덤프 시도: 문자열/상수/hex/char/테이블 페이로드 추출"""
    strings = []
    for m in re.finditer(r'["\']([^"\']{3,200})["\']', source[:400000]):
        s = m.group(1)
        if "LPH" in s and len(s) > 80:
            continue
        strings.append(s)
    seen = set()
    uniq = []
    for s in strings:
        if s not in seen:
            seen.add(s)
            uniq.append(s)

    numbers = re.findall(r"\b\d{2,}\b", source[:120000])
    char_seqs = re.findall(r"string\.char\s*\(([^)]{1,300})\)", source[:250000])
    decoded_chars = []
    for seq in char_seqs[:80]:
        nums = [int(x) for x in re.findall(r"\d+", seq) if int(x) < 256]
        if nums:
            try:
                decoded_chars.append("".join(chr(n) for n in nums))
            except Exception:
                pass

    hex_decoded = []
    for m in re.finditer(r"(?:\\x[0-9a-fA-F]{2}){4,}", source[:200000]):
        try:
            raw = bytes.fromhex(m.group(0).replace("\\x", ""))
            t = raw.decode("utf-8", errors="ignore")
            if any(c.isalpha() for c in t):
                hex_decoded.append(t[:120])
        except Exception:
            pass

    long_brackets = re.findall(r"\[(=*)\[([\s\S]{20,}?)\]\1\]", source)
    payloads = []
    for eq, body in long_brackets[:12]:
        payloads.append({"len": len(body), "head": body[:100].replace("\n", " ")})

    table_arrays = []
    for m in re.finditer(r"local\s+\w+\s*=\s*\{([^}]{30,800})\}", source[:150000]):
        body = m.group(1)
        if body.count(",") >= 5:
            table_arrays.append(body[:160].replace("\n", " "))

    return {
        "strings": uniq[:250],
        "decoded_string_char": decoded_chars[:60],
        "decoded_hex": hex_decoded[:40],
        "payload_meta": payloads,
        "constant_tables": table_arrays[:20],
        "number_sample": numbers[:100],
        "string_count": len(uniq),
        "dump_stage": "static_memory_dump",
    }



def ascii85_decode(data: str, little_endian: bool = True) -> bytes:
    """Luraph v14.7-style base85: drop 4-byte LPH* magic, expand z→4 zero bytes,
    5-char groups → 32-bit word. Luraph packs little-endian (string.pack('<I4', n));
    older public tools often used big-endian — try both when needed."""
    data = re.sub(r"\s+", "", data)
    # Magic is always "LPH" + one variant byte (LPH&, LPH$, LPH#, LPH!, LPH-, LPH:, LPH/, …)
    if data.startswith("LPH") and len(data) > 4:
        data = data[4:]
    out = bytearray()
    i, n = 0, len(data)
    while i < n:
        if data[i] == "z":
            out.extend(b"\x00\x00\x00\x00")
            i += 1
            continue
        chunk = data[i : i + 5]
        i += len(chunk)
        if len(chunk) < 5:
            # Real Luraph payloads are group-aligned; pad like Adobe ascii85 if a tail appears
            chunk = chunk + "u" * (5 - len(chunk))
        try:
            value = 0
            for c in chunk:
                value = value * 85 + (ord(c) - 33)
            if little_endian:
                out.extend([
                    value & 255,
                    (value >> 8) & 255,
                    (value >> 16) & 255,
                    (value >> 24) & 255,
                ])
            else:
                out.extend([
                    (value >> 24) & 255,
                    (value >> 16) & 255,
                    (value >> 8) & 255,
                    value & 255,
                ])
        except Exception:
            break
    return bytes(out)


def try_lzma(raw: bytes) -> Optional[bytes]:
    """v14.7 raw LZMA1: lc=3, lp=0, pb=0, no props byte, no size field.
    Synthesise a standard header (props=3, dict size, unknown size) for the system decoder,
    and also try FORMAT_RAW + a few common pre-pended headers from older tools."""
    if not raw:
        return None
    # props = (pb*5 + lp)*9 + lc = 3
    # dict size 2^24 (common); uncompressed size unknown = 0xFFFFFFFFFFFFFFFF
    synth = bytes([3]) + struct.pack("<I", 1 << 24) + b"\xff\xff\xff\xff\xff\xff\xff\xff" + raw
    candidates = (
        raw,
        synth,
        b"\x5d\x00\x00\x00\x04" + raw,   # classic props-style header some peelers used
        b"\x5d\x00\x00\x01\x00" + raw,
        bytes([3]) + struct.pack("<I", 1 << 20) + b"\xff\xff\xff\xff\xff\xff\xff\xff" + raw,
        bytes([3]) + struct.pack("<I", 1 << 16) + b"\xff\xff\xff\xff\xff\xff\xff\xff" + raw,
    )
    for c in candidates:
        try:
            return lzma.decompress(c)
        except Exception:
            pass
    try:
        d = lzma.LZMADecompressor(
            format=lzma.FORMAT_RAW,
            filters=[{"id": lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 0}],
        )
        return d.decompress(raw)
    except Exception:
        return None


# ─────────────────────────────────────────────
# Luraph "shortcut-dictionary base85" 변종 (Femboy/LILAC · Luau buffer 계열)
#   · 단축문자 10개(공백 포함)가 5글자 그룹으로 정의된 사전 테이블(g / r / B …)로 gsub 확장
#   · 85자 알파벳 = 출력 가능 문자 95개 − 단축문자 10개 (오름차순 인덱스)
#   · 5글자 그룹의 자리 가중치(85^0..85^4)가 샘플마다 섞여 있음 → 120 순열 탐색 + LZMA 검증
#   · 결과: raw LZMA1 (lc=3 lp=0 pb=0) → [VM 인터프리터 소스 / VM 바이트코드]
#   분석 샘플: LILAC.txt(Femboy v16.3), main_lua.txt, fetch_lua.txt — 블롭 6개 전부 복호 확인
# ─────────────────────────────────────────────
_LPH_DICT_RE = re.compile(
    r'\{((?:\s*(?:\[\"(?:\\.|[^\"\\])*\"\]|\[\'(?:\\.|[^\'\\])*\'\]|[A-Za-z_]\w*)=\"(?:\\.|[^\"\\])*\"\s*,?){10})\}'
)
_LPH_DICT_ENT = re.compile(
    r'(?:\[\"((?:\\.|[^\"\\])*)\"\]|\[\'((?:\\.|[^\'\\])*)\'\]|([A-Za-z_]\w*))=\"((?:\\.|[^\"\\])*)\"'
)


def _lua_unescape_simple(t: str) -> str:
    out = []
    i, n = 0, len(t)
    while i < n:
        c = t[i]
        if c == "\\" and i + 1 < n:
            nx = t[i + 1]
            if nx.isdigit():
                j, dgt = i + 1, ""
                while j < n and len(dgt) < 3 and t[j].isdigit():
                    dgt += t[j]
                    j += 1
                out.append(chr(int(dgt) & 255))
                i = j
                continue
            out.append({"n": "\n", "r": "\r", "t": "\t"}.get(nx, nx))
            i += 2
            continue
        out.append(c)
        i += 1
    return "".join(out)


def _lph_find_dicts(source: str) -> list[dict]:
    """소스 전체에서 '1글자 키 → 5글자 값' 10개짜리 단축 사전 테이블을 찾는다."""
    found: list[dict] = []
    seen = set()
    for m in _LPH_DICT_RE.finditer(source):
        d: dict = {}
        for e in _LPH_DICT_ENT.finditer(m.group(1)):
            k = e.group(1) if e.group(1) is not None else (e.group(2) if e.group(2) is not None else e.group(3))
            d[_lua_unescape_simple(k)] = _lua_unescape_simple(e.group(4))
        if len(d) != 10 or not all(len(k) == 1 and len(v) == 5 for k, v in d.items()):
            continue
        if not all(32 <= ord(c) < 127 for k, v in d.items() for c in k + v):
            continue
        sig = tuple(sorted(d.items()))
        if sig in seen:
            continue
        seen.add(sig)
        found.append(d)
    return found


def _printable_ratio(b: bytes, n: int = 4000) -> float:
    h = b[:n]
    if not h:
        return 0.0
    return sum(1 for x in h if 32 <= x < 127 or x in (9, 10, 13)) / len(h)


def _lph_lzma_stream(raw: bytes) -> Optional[bytes]:
    try:
        d = lzma.LZMADecompressor(
            format=lzma.FORMAT_RAW,
            filters=[{"id": lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 0, "dict_size": 1 << 24}],
        )
        return d.decompress(raw)
    except Exception:
        return None


def _b85_words_perm(exp: str, idx: dict, w: tuple) -> bytes:
    n = len(exp) // 5 * 5
    out = bytearray(n // 5 * 4)
    w0, w1, w2, w3, w4 = w
    g = idx.__getitem__
    o = 0
    for i in range(0, n, 5):
        v = (g(exp[i]) * w0 + g(exp[i + 1]) * w1 + g(exp[i + 2]) * w2
             + g(exp[i + 3]) * w3 + g(exp[i + 4]) * w4) & 0xFFFFFFFF
        out[o:o + 4] = v.to_bytes(4, "little")
        o += 4
    return bytes(out)


def _lph_variant_decode(body: str, dicts: list, hint: Optional[tuple] = None):
    """LPH 본문 → (압축해제 bytes, info) | (None, None)"""
    if not dicts or len(body) < 40:
        return None, None
    payload = body[4:] if body.startswith("LPH") else body  # 'LPH' + 변종 문자 1개
    perms = list(itertools.permutations([85 ** k for k in range(5)]))
    if hint and tuple(hint) in perms:
        perms.remove(tuple(hint))
        perms.insert(0, tuple(hint))
    for d in dicts:
        alpha = [chr(c) for c in range(32, 127) if chr(c) not in d]
        if len(alpha) != 85:
            continue
        idx = {c: i for i, c in enumerate(alpha)}
        exp = payload.translate({ord(k): v for k, v in d.items()})
        if any(c not in idx for c in set(exp)):
            continue
        head = exp[:10000]
        for perm in perms:
            hraw = _b85_words_perm(head, idx, perm)
            if hraw[:1] != b"\x00":          # LZMA range-coder 첫 바이트는 항상 0
                continue
            hdec = _lph_lzma_stream(hraw)
            if not hdec or len(hdec) < 64:
                continue
            full = _lph_lzma_stream(_b85_words_perm(exp, idx, perm))
            if full and len(full) > 32:
                return full, {
                    "variant": "shortcut-dict-b85+lzma",
                    "weights": list(perm),
                    "alphabet": f"{alpha[0]!r}..{alpha[-1]!r} ({len(alpha)})",
                    "shortcut_keys": "".join(sorted(d)),
                }
    return None, None


def _lph_body_to_blob_legacy(body: str) -> Optional[bytes]:
    """Decode one LPH long-string body → decompressed bytes (or None). (표준 ascii85 + raw LZMA1)"""
    if len(body) < 40:
        return None
    # Prefer little-endian (v14.7+); fall back to big-endian for older public samples
    for le in (True, False):
        try:
            decoded = ascii85_decode(body, little_endian=le)
            if len(decoded) < 16:
                continue
            dec = try_lzma(decoded)
            if dec and len(dec) > 32:
                return dec
            # Some older builds skip LZMA and embed plain Lua / bytecode
            if le and (b"function" in decoded[:2000] or decoded[:4] in (b"\x1bLua", b"\x1bLJ")):
                return decoded
        except Exception:
            continue
    return None


def _lph_body_to_blob_ex(body: str, dicts: Optional[list] = None, hint: Optional[tuple] = None):
    """변종(단축사전) 먼저, 실패하면 레거시 ascii85. → (bytes|None, info|None)"""
    if dicts:
        blob, info = _lph_variant_decode(body, dicts, hint)
        if blob:
            return blob, info
    blob = _lph_body_to_blob_legacy(body)
    return blob, ({"variant": "ascii85+lzma"} if blob else None)


def _lph_body_to_blob(body: str, dicts: Optional[list] = None) -> Optional[bytes]:
    return _lph_body_to_blob_ex(body, dicts)[0]


@lru_cache(maxsize=2)
def _lph_collect(source: str) -> tuple:
    """소스의 모든 LPH 블롭을 한 번만 복호 (결과 캐시: 수 MB 샘플은 한 번에 수 초 걸림)."""
    layers: list[dict] = []
    dicts = _lph_find_dicts(source)
    hint = None
    for m in re.finditer(r"\[(=*)\[(LPH[\s\S]*?)\]\1\]", source):
        blob, info = _lph_body_to_blob_ex(m.group(2), dicts, hint)
        if not blob:
            continue
        if info and info.get("weights"):
            hint = tuple(info["weights"])
        kind, text = "unknown", None
        if blob[:4] in (b"\x1bLua", b"\x1bLJ"):
            kind = "bytecode"
        else:
            if _printable_ratio(blob) >= 0.85:
                for enc in ("utf-8", "latin-1"):
                    try:
                        t = blob.decode(enc)
                    except Exception:
                        continue
                    if sum(1 for k in ("function", "local", "return", "end", "setmetatable") if k in t) >= 2 \
                            and not t.startswith("\x1b"):
                        kind, text = "interpreter", t
                        break
            if kind == "unknown" and len(blob) > 10_000:
                kind = "bytecode"
        layers.append({"kind": kind, "size": len(blob), "text": text,
                       "raw_head": blob[:32].hex(), "magic": blob[:4], "variant": info})
    return tuple(layers)


def peel_lph(source: str) -> list[str]:
    """Extract and decode LPH long-string payloads (v14.7 envelope, older, and shortcut-dict variant).

    After peel:
      interpreter layer → VM interpreter as plain loadable Lua (returned as text)
      bytecode layer    → VM bytecode blob (only a short marker is returned)
    """
    recovered: list[str] = []
    for L in _lph_collect(source):
        if L["kind"] == "interpreter" and L.get("text"):
            recovered.append(L["text"])
        elif L["kind"] == "bytecode":
            recovered.append(
                f"-- [decomrap:lph-bytecode layer size={L['size']} magic={L['magic']!r}]\n"
            )
    return recovered


def peel_lph_layers(source: str) -> dict:
    """Structured peel: separate interpreter source vs bytecode layers."""
    layers = [dict(L) for L in _lph_collect(source)]
    interp = next((L["text"] for L in layers if L["kind"] == "interpreter" and L.get("text")), None)
    return {"layers": layers, "interpreter": interp, "n_bytecode": sum(1 for L in layers if L["kind"] == "bytecode")}



# ─────────────────────────────────────────────
# HarryLua VM (v12.0) — 정적 문자열 복호
#   decoder:  char = (byte − K − (i−1)·STEP) mod 256   (숫자 배열 → 문자열)
#   샘플: protected_harrylua_lua_2.txt — 환경 키(string/table/getfenv …)와 분석툴 이름 검사 문자열이 전부 이 방식
# ─────────────────────────────────────────────
_HARRY_DEC_RE = re.compile(
    r"local function ([A-Za-z_]\w*)\(([A-Za-z_]\w*)\)\s*local ([A-Za-z_]\w*)=\{\};\s*"
    r"for ([A-Za-z_]\w*)=1,#\2 do \3\[\4\]=([A-Za-z_]\w*)\(\(\2\[\4\]-(?:\((\d+)-(\d+)\)|(\d+))-\(\4-1\)\*(\d+)\)%256\);\s*"
    r"end;\s*return ([A-Za-z_]\w*)\(\3\);\s*end"
)
_HARRY_ANTI_TOOLS = {"Cobalt", "ConstantDumper", "HttpSpy", "Hydroxide", "SimpleSpy", "TurtleSpy"}


def _lua_quote(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        elif 32 <= o < 127:
            out.append(ch)
        else:
            out.append("\\%03d" % (o & 255))
    out.append('"')
    return "".join(out)


def decode_harrylua_strings(source: str) -> tuple[str, dict]:
    """HarryLua 문자열 디코더 호출  NAME({n,n,…})  →  "문자열"  로 치환."""
    m = _HARRY_DEC_RE.search(source)
    if not m:
        return source, {}
    name = m.group(1)
    K = (int(m.group(6)) - int(m.group(7))) if m.group(6) else int(m.group(8))
    step = int(m.group(9))
    call = re.compile(re.escape(name) + r"\(\{([\d,\s]+)\}\)")
    decoded: list[str] = []

    def repl(mm):
        try:
            arr = [int(x) for x in mm.group(1).split(",") if x.strip()]
            s = "".join(chr((v - K - i * step) % 256) for i, v in enumerate(arr))
        except Exception:
            return mm.group(0)
        decoded.append(s)
        return _lua_quote(s)

    out = call.sub(repl, source)
    return out, {
        "decoder": name,
        "K": K,
        "step": step,
        "count": len(decoded),
        "strings": sorted(set(decoded))[:80],
        "anti_analysis_names": sorted({s for s in decoded if s in _HARRY_ANTI_TOOLS}),
    }


# ─────────────────────────────────────────────
# Decompy / unveilr 부분 출력 (샌드박스 트레이스가 연산 한도로 중단된 파일)
# ─────────────────────────────────────────────
def analyze_decompy_trace(source: str) -> dict:
    lits = re.findall(r'local\s+(Regex\w*)\s*=\s*buffer\.fromstring\s*"((?:\\.|[^"\\])*)"', source)
    patches = re.findall(r"buffer\.writeu32\(\s*(Regex\w*)\s*,\s*(\d+)\s*,\s*\d+\s*\)", source)
    per: dict = {}
    for name, off in patches:
        p = per.setdefault(name, {"writeu32": 0, "last_offset": 0})
        p["writeu32"] += 1
        p["last_offset"] = max(p["last_offset"], int(off))
    return {
        "literals": {n: len(v) for n, v in lits},
        "decode_progress": per,
        "aborted_by_op_limit": bool(re.search(r"too many operations", source[-600:])),
    }



# ─────────────────────────────────────────────
# 3) Deobfuscation / cleanup engine
# ─────────────────────────────────────────────

def decode_string_char_calls(source: str) -> str:
    def repl(m):
        nums = [int(x) for x in re.findall(r"\d+", m.group(1)) if int(x) < 256]
        if not nums:
            return m.group(0)
        try:
            s = "".join(chr(n) for n in nums)
            if all(32 <= ord(c) < 127 or c in "\n\t" for c in s):
                return json.dumps(s)
        except Exception:
            pass
        return m.group(0)

    return re.sub(r"string\.char\s*\(([^)]+)\)", repl, source)


def structural_cleanup(source: str) -> str:
    s = source
    s = decode_string_char_calls(s)
    s = re.sub(r"[ \t]+\n", "\n", s)
    s = re.sub(r"\n{3,}", "\n\n", s)
    return s


def our_deobfuscate(source: str, analysis: Analysis) -> dict:
    save_vm_profiles_to_disk()
    hits = detect_all_vms(source)
    if hits:
        multi = handle_by_family(source, hits)
        # also peel luraph if present
        if any(h["id"] in LURAPH_FAMILY for h in hits):
            peeled = peel_lph(source)
            if peeled:
                best = structural_cleanup(max(peeled, key=len))
                multi["source"] = (
                    multi["source"].split("\n\n", 1)[0]
                    + "\n\n"
                    + best
                )
                multi["mode"] = multi.get("mode", "") + "+lph_peel"
                multi["ok"] = True
                multi["status"] = "complete"
        return multi

    steps = []
    patched, at_logs = neutralize_anti_tamper(source)
    steps.extend(at_logs)

    dump: dict = {}
    patched, rbx_notes = apply_roblox_env_notes(patched, dump)
    steps.extend(rbx_notes)

    dump.update(dump_constants_and_strings(patched))
    steps.append(f"dump strings={dump['string_count']} string.char_decoded={len(dump['decoded_string_char'])}")

    peeled = peel_lph(patched)
    if peeled:
        steps.append(f"peeled LPH chunks={len(peeled)}")
        best = max(peeled, key=len)
        best = structural_cleanup(best)
        header = (
            "-- [our_engine] Luraph envelope peel\n"
            f"-- obfuscator={analysis.obfuscator} version={analysis.version}\n"
            f"-- steps: {', '.join(steps)}\n"
        )
        if dump.get("roblox_env"):
            header += "-- roblox_env: server stub active\n"
        header += "\n"
        return {
            "ok": True,
            "status": "complete",
            "source": header + best,
            "dump": dump,
            "steps": steps,
            "mode": "lph_peel",
        }

    # plain / light
    if analysis.is_plain_lua or analysis.complexity == "low":
        cleaned = structural_cleanup(patched)
        header = (
            "-- [our_engine] structural cleanup / plain lua\n"
            f"-- notes: {'; '.join(analysis.notes)}\n"
            f"-- steps: {', '.join(steps)}\n"
        )
        if dump.get("roblox_env"):
            header += "-- roblox_env: server stub active\n"
        header += "\n"
        if dump.get("decoded_string_char"):
            header += "-- decoded string.char:\n"
            for s in dump["decoded_string_char"][:30]:
                header += f"--   {s}\n"
            header += "\n"
        return {
            "ok": False,
            "status": "partial" if cleaned != source or dump.get("decoded_string_char") else "unresolved",
            "source": header + cleaned,
            "dump": dump,
            "steps": steps,
            "mode": "plain_cleanup",
        }

    # generic string obfuscation
    cleaned = structural_cleanup(patched)
    extra = ""
    if dump.get("decoded_string_char") or dump.get("strings"):
        extra = "\n-- === DUMPED STRINGS ===\n"
        for s in (dump.get("decoded_string_char") or []) + (dump.get("strings") or [])[:80]:
            extra += f"-- {s}\n"

    header = (
        "-- [our_engine] partial deobf (full VM lift not possible statically)\n"
        f"-- obfuscator={analysis.obfuscator} complexity={analysis.complexity}\n"
        f"-- anti-tamper: {analysis.features.get('anti_tamper_hints')}\n"
        f"-- steps: {', '.join(steps)}\n"
    )
    if dump.get("roblox_env"):
        header += "-- roblox_env: server stub active\n"
    header += "\n"
    status = "partial" if (cleaned != source or dump.get("decoded_string_char") or dump.get("decoded_hex") or rbx_notes) else "unresolved"
    return {
        "ok": False,
        "status": status,
        "source": header + cleaned[:120000] + extra,
        "dump": dump,
        "steps": steps,
        "mode": "partial",
    }


# ─────────────────────────────────────────────
# 4) Compiler / syntax check (Lua-ish)
# ─────────────────────────────────────────────

# ─────────────────────────────────────────────
# 5) Roblox / Luau offline environment (server-side only)
# 실제 실행 없이 분석·덤프·안티탬퍼 우회에 쓰는 완전 스텁
# 모든 처리는 서버에서 수행. 클라이언트는 UI만 담당.
# ─────────────────────────────────────────────

ROBLOX_ENV_STUB = r'''-- [Decomrap] Server-side Roblox/Luau offline stub (no real execution)
-- Injected/noted during dump so GetService / Instance / task never break static analysis.
local function _noop() end
local function _id(...) return ... end
local function _tbl() return setmetatable({}, {__index=function() return _noop end, __call=function() return _tbl() end}) end

local Vector3 = {new=function(x,y,z) return {X=x or 0,Y=y or 0,Z=z or 0, Magnitude=0} end}
local CFrame = {new=function(...) return {Position=Vector3.new(), LookVector=Vector3.new(0,0,-1)} end}
local UDim2 = {new=function(xS,xO,yS,yO) return {X={Scale=xS or 0,Offset=xO or 0},Y={Scale=yS or 0,Offset=yO or 0}} end}
local Color3 = {new=function(r,g,b) return {R=r or 0,G=g or 0,B=b or 0} end, fromRGB=function(r,g,b) return Color3.new(r/255,g/255,b/255) end}
local RaycastParams = {new=function() return {} end}
local Enum = setmetatable({}, {__index=function() return setmetatable({}, {__index=function(_,k) return k end}) end})

local task = {
  spawn=function(f,...) if type(f)=="function" then pcall(f,...) end end,
  defer=function(f,...) if type(f)=="function" then pcall(f,...) end end,
  wait=function(t) return t or 0 end,
  delay=function(t,f) if type(f)=="function" then pcall(f) end end,
  cancel=_noop,
}

local Instance = {
  new=function(className)
    local inst = {
      ClassName=className or "Instance", Name=className or "Instance", Parent=nil,
      FindFirstChild=function() return nil end,
      WaitForChild=function() return _tbl() end,
      GetChildren=function() return {} end,
      GetDescendants=function() return {} end,
      Destroy=_noop, Clone=function(self) return self end,
      IsA=function(_,c) return c==className end,
      SetAttribute=_noop, GetAttribute=function() return nil end,
    }
    return setmetatable(inst, {__index=function() return _noop end})
  end
}

local function _service(name)
  local s = {
    Name=name, ClassName=name,
    GetService=function(_, n) return _service(n) end,
    FindFirstChild=function() return nil end,
    WaitForChild=function() return _tbl() end,
    GetChildren=function() return {} end,
    PlayerAdded={Connect=function(_,fn) return {Disconnect=_noop} end},
    PlayerRemoving={Connect=function(_,fn) return {Disconnect=_noop} end},
    Heartbeat={Connect=function(_,fn) return {Disconnect=_noop} end},
    RenderStepped={Connect=function(_,fn) return {Disconnect=_noop} end},
    Stepped={Connect=function(_,fn) return {Disconnect=_noop} end},
    LocalPlayer=nil,
  }
  if name=="Players" then
    s.LocalPlayer = {
      Name="LocalPlayer", UserId=0, Character=nil,
      CharacterAdded={Connect=function(_,fn) return {Disconnect=_noop} end},
      Kick=_noop,
    }
    s.GetPlayers=function() return {} end
  end
  if name=="HttpService" then
    s.JSONEncode=function(_,t) return "{}" end
    s.JSONDecode=function(_,s) return {} end
    s.GenerateGUID=function() return "00000000-0000-0000-0000-000000000000" end
    s.GetAsync=function() return "" end
    s.PostAsync=function() return "" end
  end
  if name=="RunService" then
    s.IsClient=function() return false end
    s.IsServer=function() return true end
    s.IsStudio=function() return false end
  end
  return setmetatable(s, {__index=function() return _noop end})
end

local game = setmetatable({
  GetService=function(_, name) return _service(name) end,
  FindService=function(_, name) return _service(name) end,
  PlaceId=0, GameId=0, JobId="",
}, {__index=function() return _service("Unknown") end})

local workspace = _service("Workspace")
local script = Instance.new("LocalScript")
script.Name = "DecomrapStubScript"

-- common aliases
Players = game:GetService("Players")
RunService = game:GetService("RunService")
ReplicatedStorage = game:GetService("ReplicatedStorage")
HttpService = game:GetService("HttpService")
TweenService = game:GetService("TweenService")
UserInputService = game:GetService("UserInputService")
Lighting = game:GetService("Lighting")
Debris = game:GetService("Debris")
SoundService = game:GetService("SoundService")
TextService = game:GetService("TextService")
CollectionService = game:GetService("CollectionService")
-- end stub
'''

ROBLOX_ENV_DOC = """
서버 내장 Roblox/Luau 오프라인 환경 스텁 (실제 실행 없이 분석/덤프용).
모든 기능은 서버에서만 수행됩니다.

제공 스텁:
  game, workspace, script, Players, RunService, ReplicatedStorage,
  HttpService, TweenService, UserInputService, Lighting, Debris,
  task.spawn / task.wait / task.defer / task.delay,
  Instance.new, Vector3, CFrame, UDim2, Color3, RaycastParams, Enum,
  print / warn / error / pcall / xpcall

덤프 파이프라인 (서버):
  1) Roblox 시그니처 + 안티탬퍼 강도 측정
  2) 약하면 바로 상수/문자열 덤프
  3) 강하면 neutralize_anti_tamper 후 메모리 덤프 재시도
  4) envelope peel (base85+LZMA) + string.char/hex 복구
  5) Roblox 전용 패턴 정리 + structural cleanup
  6) 결과 소스에 스텁 사용 여부 메타 기록
"""


def is_roblox_script(source: str) -> bool:
    """Roblox/Luau 스크립트 여부 휴리스틱 (서버 전용)."""
    if not source:
        return False
    head = source[:12000]
    strong = [
        r"game\s*:\s*GetService\s*\(",
        r"\bInstance\s*\.\s*new\s*\(",
        r"\bPlayers\s*\.\s*LocalPlayer\b",
        r"\btask\s*\.\s*(?:spawn|wait|defer|delay)\b",
        r"\bworkspace\s*:\s*(?:FindFirstChild|WaitForChild|GetService)\b",
    ]
    weak = [
        r"\bgame\s*\.\s*Players\b",
        r"\bworkspace\b",
        r"\bRunService\b",
        r"\bReplicatedStorage\b",
        r"\bHttpService\b",
        r"\bSharedTable\b",
        r"--\!\s*strict",
        r"\blocal\s+script\b",
        r"\bEnum\s*\.\s*\w+",
        r"\bVector3\s*\.\s*new\b",
        r"\bCFrame\s*\.\s*new\b",
        r"\bUDim2\s*\.\s*new\b",
    ]
    score = sum(2 for p in strong if re.search(p, head, re.I))
    score += sum(1 for p in weak if re.search(p, head, re.I))
    return score >= 2


def apply_roblox_env_notes(source: str, dump: dict) -> tuple[str, list[str]]:
    """
    Roblox 스크립트면 덤프 메타에 env 정보를 붙이고,
    위험한 런타임 호출을 정적 안전 형태로 완화한 소스/노트를 반환.
    실제 Lua VM 실행은 하지 않음 — 전부 서버 정적 처리.
    """
    notes = []
    if not is_roblox_script(source):
        return source, notes
    notes.append("roblox_env_detected")
    dump["roblox_env"] = True
    dump["roblox_stub_available"] = True
    # 안전한 정적 치환 (실행 없이 분석 방해 요소 제거)
    out = source
    reps = [
        (r"game\s*:\s*HttpGet\s*\([^)]*\)", '"--[HttpGet stubbed]"', "HttpGet stubbed"),
        (r"HttpService\s*:\s*GetAsync\s*\([^)]*\)", '""', "HttpService:GetAsync stubbed"),
        (r"HttpService\s*:\s*PostAsync\s*\([^)]*\)", '""', "HttpService:PostAsync stubbed"),
        (r"require\s*\(\s*\d+\s*\)", "function() return {} end", "require(assetId) stubbed"),
    ]
    for pat, rep, msg in reps:
        new, n = re.subn(pat, rep, out, flags=re.I)
        if n:
            out = new
            notes.append(f"{msg} x{n}")
    return out, notes



# ─────────────────────────────────────────────
# Recovery pipeline v3: real Lua runtime (sandbox dump) + real compiler
# ─────────────────────────────────────────────

def to_text(s: str) -> str:
    """internal bytes-as-latin-1 str → real unicode text for display/download"""
    try:
        return s.encode("latin-1").decode("utf-8")
    except Exception:
        try:
            return s.encode("latin-1", "replace").decode("utf-8", "replace")
        except Exception:
            return s


def compile_check_lua(source: str) -> dict:
    """진짜 Lua 컴파일러(load)로 구문 검사. 런타임이 없으면 괄호/키워드 휴리스틱으로 대체."""
    r = compile_check(source)
    if r.get("ok") is None:
        h = _heuristic_check(source)
        h["note"] = "Lua 런타임을 못 찾아 휴리스틱 검사로 대체됨: " + str(r.get("error"))
        h["engine"] = "heuristic"
        return h
    errors = [] if r["ok"] else [str(r.get("error"))]
    return {
        "ok": bool(r["ok"]),
        "errors": errors,
        "warnings": [],
        "bytes": len(source),
        "lines": source.count("\n") + 1,
        "engine": f"real compiler ({r.get('version')}, {r.get('backend')})",
        "note": "실제 Lua 컴파일러로 파싱했습니다(실행 안 함). Luau 전용 문법은 변환 후 검사합니다.",
    }


def _heuristic_check(source: str) -> dict:
    errors, warnings = [], []
    s = re.sub(r"--\[\[[\s\S]*?\]\]", "", source)
    s = re.sub(r"--[^\n]*", "", s)
    s = re.sub(r"\[(=*)\[[\s\S]*?\]\1\]", '""', s)
    s = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
    s = re.sub(r"'(?:\\.|[^'\\])*'", "''", s)
    for name, l, r in (("()", s.count("("), s.count(")")), ("{}", s.count("{"), s.count("}")),
                       ("[]", s.count("["), s.count("]"))):
        if l != r:
            errors.append(f"unbalanced {name}: {l} vs {r}")
    opens = len(re.findall(r"\b(function|if|for|while|repeat)\b", s))
    ends = len(re.findall(r"\bend\b", s))
    if abs(opens - ends) > 2:
        warnings.append(f"keyword open≈{opens} end≈{ends}")
    if not source.strip():
        errors.append("empty source")
    return {"ok": not errors, "errors": errors, "warnings": warnings, "bytes": len(source),
            "lines": source.count("\n") + 1}


def _compiles(src: str) -> tuple[bool, str, str]:
    """Compile-check Lua/Luau. Normalize known Luau syntax first to avoid futile waits."""
    if has_luau_syntax(src):
        conv, notes = luau_to_lua(src)
        if notes:
            r2 = compile_check(conv)
            if r2.get("ok"):
                return True, conv, "luau→lua: " + ", ".join(sorted(set(notes)))
            if r2.get("ok") is None:
                return False, src, "no-compiler"
    r = compile_check(src)
    if r.get("ok"):
        return True, src, ""
    if r.get("ok") is None:
        return False, src, "no-compiler"
    return False, src, str(r.get("error"))


def _flat(src: str) -> str:
    """layout-independent form: comments dropped, everything on one line. Two sources with the
    same flat bytecode differ only in whitespace/comments/escape spelling of strings."""
    toks = [t for t in tokenize(src) if t[0] != "comment"]
    return join_tokens(toks)


def _format_verified(src: str) -> tuple[str, str]:
    """normalise escapes + beautify; accept only if stripped bytecode is identical."""
    attempts = []
    try:
        norm, n = normalize_escapes(src)
        attempts.append(("escapes+format", beautify(norm)))
    except Exception:
        pass
    try:
        attempts.append(("format", beautify(src)))
    except Exception:
        pass
    try:
        flat_src = _flat(src)
    except Exception:
        return src, "unformatted"
    for label, cand in attempts:
        try:
            # Formatting must preserve the token stream; compiling two copies in a
            # subprocess added 20s per attempt and was the source of the UI stall.
            if flat_src == _flat(cand):
                return cand, label
        except Exception:
            continue
    return src, "unformatted"


def _static_candidates(source: str, hits: list[dict]) -> list[tuple[str, str]]:
    cands: list[tuple[str, str]] = []
    if any(h["id"] in LURAPH_FAMILY for h in hits) or "LPH" in source[:200000] or re.search(
        r"Luraph Obfuscator v\d+|This file was protected using Luraph", source[:4000], re.I
    ):
        # Prefer structured peel (interpreter vs bytecode) for v14.7+
        try:
            structured = peel_lph_layers(source)
            if structured.get("interpreter"):
                cands.append(("lph-envelope", structured["interpreter"]))
            for t in peel_lph(source):
                if t and not t.startswith("-- [decomrap:lph-bytecode") and t not in [c[1] for c in cands]:
                    cands.append(("lph-envelope", t))
        except Exception:
            for t in peel_lph(source):
                cands.append(("lph-envelope", t))
    return cands


def analyze_luraph_vm(source: str) -> dict:
    """Static-only structural report for Luraph samples; never executes the input."""
    header = re.search(r"Luraph Obfuscator v([0-9.]+)", source[:1000], re.I)
    version = header.group(1) if header else None
    payloads = []
    for m in re.finditer(r"\[(=*)\[(LPH[\s\S]*?)\]\1\]", source):
        body = m.group(2)
        payloads.append({"marker": body[:4], "encoded_chars": len(body) - 4,
                         "groups5": max(0, (len(body) - 4) // 5), "offset": m.start()})
    # Numeric dispatch comparisons and table-indexed opcode lookups are common in
    # generated Luraph interpreters. Keep these as candidates, not asserted mappings.
    parse_num = lambda x: int(x.replace("_", ""), 0) if x.lower().startswith(("0x", "0b")) else int(x)
    eq_ops = [parse_num(x) for x in re.findall(r"\b[A-Za-z_]\w*\s*==\s*(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d+)", source)]
    ge_ops = [parse_num(x) for x in re.findall(r"\b[A-Za-z_]\w*\s*>=\s*(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d+)", source)]
    eq_ops = [v for v in eq_ops if 0 <= v <= 65535]
    ge_ops = [v for v in ge_ops if 0 <= v <= 65535]
    return {
        "version": version,
        "layout": "buffer-dispatch" if "buffer." in source else ("helper-table-dispatch" if "setmetatable" in source else "unknown"),
        "payloads": payloads,
        "function_count": len(re.findall(r"\bfunction\b", source)),
        "helper_table_entries": len(re.findall(r"(?:^|[,\{])\s*(?:\[[^]]+\]|[A-Za-z_]\w*)\s*=\s*function", source)),
        "opcode_equality_candidates": sorted(set(eq_ops)),
        "opcode_range_boundaries": sorted(set(ge_ops)),
        "opcode_candidate_count": len(set(eq_ops)),
        "buffer_api_calls": len(re.findall(r"\bbuffer\.[A-Za-z_]\w*", source)),
        "bytecode_dispatch_hints": [x for x in ("register-array", "operand-arrays", "buffer-reader", "setmetatable") if
            ((x == "register-array" and re.search(r"\br\[[^]]+\]", source)) or
             (x == "operand-arrays" and re.search(r"\b[eno]\[U\]", source)) or
             (x == "buffer-reader" and "buffer." in source) or
             (x == "setmetatable" and "setmetatable" in source))],
        "execution_performed": False,
        "note": "정적 구조 분석입니다. opcode 의미와 원본 변수/제어흐름 복원은 별도 lifting 단계가 필요합니다."
    }


def _trace_source(res: dict, hits: list[dict]) -> str:
    out = ["-- ⚠ 원본 소스가 아니라 '실행 트레이스'로 재구성한 코드입니다.",
           "-- VM 바이트코드는 원본 문장으로 되돌릴 수 없어서, 실제 실행 중 일어난 호출(print/game/Instance/loadstring …)을 그대로 기록했습니다."]
    prints = [to_text(p) for p in (res.get("prints") or [])]
    if prints:
        out.append("-- ── 실행 출력 ──")
        for p in prints[:60]:
            out.append("--   " + p.replace("\n", " ⏎ ")[:200])
    urls = res.get("urls") or []
    if urls:
        out.append("-- ── 접근 시도한 URL ──")
        for u in urls[:30]:
            out.append("--   " + to_text(u)[:300])
    strs = [to_text(s) for s in (res.get("strings") or [])]
    if strs:
        out.append("-- ── 복호화된 문자열(상위 40) ──")
        for s in strs[:40]:
            out.append("--   " + s.replace("\n", " ⏎ ")[:160])
    out.append("")
    out.append(to_text(res.get("trace") or ""))
    return "\n".join(out) + "\n"


# ═══════════════════════════════════════════════════════════════
# Luraph v14.7 exclusive engine (merged) — decoder → lifter → source
# ═══════════════════════════════════════════════════════════════

_L147_INIT = 1024.0
OPCODES_V147 = {
    2:   ("TEST",      "if R[{K}] then goto {F}"),
    18:  ("LOADNIL",   "R[{F}] = nil"),
    19:  ("LEN",       "R[{F}] = #R[{L}]"),
    23:  ("GETTABLE",  "R[{K}] = R[{L}][K[{b}]]"),
    39:  ("CALL",      "R[{N}](...)"),
    40:  ("LOADVMK",   "R[{K}] = VMK[{L}]"),
    50:  ("EQ_JMP",    "if R[{F}] == R[{L}] then goto {K}"),
    51:  ("GETTABLE2", "R[{N}] = R[{I}][const]"),
    61:  ("LOADK",     "R[{L}] = K[{g}]"),
    75:  ("LOADK2",    "R[{D}] = K[{g}]"),
    82:  ("GETGLOBAL", "R[?] = _G[const]"),
    83:  ("SETGLOBAL", "_G[const] = R[?]"),
    90:  ("EQ",        "R[{F}] = (R[{K}] == R[{L}])"),
    94:  ("MOVE",      "R[{K}] = R[{F}]"),
    95:  ("CONCAT",    "R[?] = concat(...)"),
    106: ("VARARG",    "vararg"),
    107: ("VARARG2",   "vararg"),
    121: ("MOVE",      "R[{F}] = R[{L}]"),
    122: ("CALL1",     "R[{K}](R[{K}+1])"),
    123: ("LE",        "R[{F}] = (R[{K}] <= R[{L}])"),
    128: ("DIVK",      "R[?] = R[?] / K[?]"),
    130: ("CALL",      "call R[e..]"),
    135: ("MOVE",      "R[?] = R[?]"),
    136: ("GETVARARG", "R[{K}] = vararg[{Z}]"),
    140: ("LT",        "R[{K}] = (R[{L}] < R[{F}])"),
    153: ("SUBK",      "R[{F}] = R[{K}] - K[{D}]"),
    154: ("UNM",       "R[?] = -R[?]"),
    155: ("SETTABLEK", "R[{F}][K[{D}]] = K[{g}]"),
    156: ("ADDK",      "R[{L}] = K[{b}] + R[{K}]"),
    157: ("SUBK",      "R[{F}] = R[{K}] - K[{D}]"),
    176: ("GETGLOBAL", "R[{F}] = _G[K[{D}]]"),
    180: ("SETTABLE",  "R[{F}][R[{K}]] = K[{D}]"),
    181: ("CALL",      "R[{L}](R[{L}+1], R[{L}+2])"),
    182: ("TEST",      "if not R[{Z}] then goto {j}"),
    183: ("SUBKK",     "R[{F}] = K[{g}] - K[{D}]"),
    184: ("LT_JMP",    "if not (R[{i}] < K[{C}]) then goto {Z}"),
    186: ("BAND",      "R[{Z}] = R[{j}] & R[{i}]"),
    191: ("MOVE",      "R[{N}] = R[{l}]"),
    195: ("SUBI",      "l -= I"),
    197: ("GETFIELD",  "R[{Z}] = R[{j}][K[{g}]]"),
    198: ("CALL",      "R[e] = R[e](...)"),
    200: ("GETTABLE",  "R[{N}] = R[{l}][const]"),
    202: ("ADDK",      "R[{K}] = R[{L}] + K[{b}]"),
    203: ("SUB",       "R[{Z}] = R[{j}] - R[{i}]"),
    205: ("GETUPVAL",  "R[{K}] = U[{F}]"),
    206: ("ADDKK",     "R[{K}] = K[{b}] + K[{D}]"),
    207: ("CALL",      "R[{K}](R[{K}+1], R[{K}+2])"),
    216: ("DIVK",      "R[{Z}] = R[{i}] / K[{C}]"),
    218: ("LEK",       "R[{Z}] = (R[{i}] <= K[{C}])"),
    220: ("SETUP",     "S = j; z = 0"),
    228: ("GE",        "R[{j}] = (R[{Z}] >= K[{g}])"),
    230: ("CALL_M",    "R[e] = R[e](...) multi"),
    232: ("SETTABLEK", "R[{F}][K[{D}]] = R[{K}]"),
    234: ("CALL",      "R[{c}](table.unpack(R, c+1, Q))"),
    235: ("VARARG",    "vararg"),
    240: ("CLOSURE",   "R[{j}] = P[{Z}]"),
}
_JUMP_OPS_V147 = {2, 50, 140, 123, 182, 184}
_TAG_STRING_V147 = 0x36


def detect_luraph_v147(source: str) -> bool:
    explicit = re.search(r"Luraph Obfuscator v([0-9.]+)", source[:2000], re.I)
    if explicit:
        return explicit.group(1) == "14.7"
    if "LPH" not in source:
        return False
    if "52200625" not in source and "*614125" not in source:
        return False
    return len(re.findall(r"\[=+\[.*?\]=+\]", source, re.S)) >= 1


def _extract_lph_payloads(source: str) -> list:
    return re.findall(r"\[=+\[(.*?)\]=+\]", source, re.S)


def _decode_base85_v147(payload: str, drop: int = 5) -> bytes:
    data = payload[drop - 1:] if len(payload) >= drop else payload
    if data.startswith("LPH") and len(data) > 4:
        data = data[4:]
    data = data.replace("z", "!!!!!")
    out = bytearray()
    n = len(data)
    for i in range(0, n - 4, 5):
        b1, b2, b3, b4, b5 = (ord(c) for c in data[i:i + 5])
        value = ((b5 - 33) + (b4 - 33) * 85 + (b3 - 33) * 7225
                 + (b2 - 33) * 614125 + (b1 - 33) * 52200625)
        out += struct.pack("<I", value & 0xFFFFFFFF)
    return bytes(out)


def _try_system_lzma_v147(raw: bytes):
    if not raw:
        return None
    synth = bytes([3]) + struct.pack("<I", 1 << 24) + b"\xff" * 8 + raw
    for candidate in (raw, synth, b"\x5d\x00\x00\x80\x00" + raw):
        try:
            return lzma.decompress(candidate)
        except Exception:
            continue
    return None


def peel_luraph_v147(source: str) -> dict:
    steps = []
    payloads = _extract_lph_payloads(source)
    steps.append(f"long-bracket payloads={len(payloads)}")
    if not payloads:
        return {"ok": False, "vm_source": None, "bytecode": None, "payloads": 0,
                "steps": steps, "error": "no LPH long-bracket payloads"}
    streams = []
    for idx, p in enumerate(payloads[:4]):
        coded = _decode_base85_v147(p, drop=5)
        steps.append(f"payload[{idx}] base85 → {len(coded)} B")
        decoded = _try_system_lzma_v147(coded)
        if decoded is None:
            steps.append(f"payload[{idx}] system-lzma FAIL")
        else:
            steps.append(f"payload[{idx}] system-lzma → {len(decoded)} B")
        streams.append(decoded)
    vm = streams[0] if streams else None
    bc = streams[1] if len(streams) > 1 else None
    if vm and bc is None and len(payloads) == 1:
        head = vm[:64]
        if b"function" in head or b"local" in head or b"return" in head:
            steps.append("single payload → VM interpreter")
        else:
            bc, vm = vm, None
            steps.append("single payload → bytecode")
    ok = bool(vm or bc)
    return {"ok": ok, "vm_source": vm, "bytecode": bc, "payloads": len(payloads),
            "steps": steps, "error": None if ok else "decompress empty"}


def _scan_strings_v147(data: bytes, limit: int = 4000) -> list:
    out = []
    i, n = 0, len(data)
    while i < n and len(out) < limit:
        if data[i] == _TAG_STRING_V147 and i + 1 < n:
            j, length, shift, ok = i + 1, 0, 0, False
            while j < n and shift < 28:
                b = data[j]
                length |= (b & 0x7F) << shift
                j += 1
                if (b & 0x80) == 0:
                    ok = True
                    break
                shift += 7
            if ok and 3 <= length <= 400 and j + length <= n:
                chunk = data[j:j + length]
                if all(32 <= c < 127 or c in (9, 10, 13) for c in chunk):
                    try:
                        s = chunk.decode("utf-8")
                        if s not in out:
                            out.append(s)
                    except Exception:
                        pass
                    i = j + length
                    continue
        i += 1
    return out


def decode_bytecode_surface_v147(data: bytes) -> dict:
    strings = _scan_strings_v147(data)
    hist = {}
    for b in data:
        if 2 <= b <= 240:
            hist[b] = hist.get(b, 0) + 1
    top_ops = sorted(hist.items(), key=lambda x: -x[1])[:40]
    candidates = []
    pos, n = 0, len(data)
    while pos < n and len(candidates) < 50000:
        result = shift = 0
        try:
            while True:
                b = data[pos]
                pos += 1
                result |= (b & 0x7F) << shift
                if (b & 0x80) == 0:
                    break
                shift += 7
                if shift > 63:
                    raise ValueError("ovf")
            candidates.append(result)
        except (IndexError, ValueError):
            break
    instr_guess = []
    idx = i = 0
    while i < len(candidates) and len(instr_guess) < 8000:
        v = candidates[i]
        if v in OPCODES_V147 or (4 <= v <= 240 and hist.get(v, 0) > 5):
            ops = {}
            for k, name in enumerate(("A", "B", "C", "D", "E")):
                if i + 1 + k < len(candidates):
                    ops[name] = candidates[i + 1 + k]
            instr_guess.append({"idx": idx, "op": int(v), "operands": ops})
            idx += 1
            i += 1 + min(3, max(0, len(candidates) - i - 1))
        else:
            i += 1
    return {
        "size": len(data),
        "strings": strings,
        "string_count": len(strings),
        "top_opcodes": top_ops,
        "leb_values": len(candidates),
        "instructions_guess": instr_guess,
    }


def _fmt_tmpl_v147(tmpl: str, operands: dict, strings: dict) -> str:
    class Safe(dict):
        def __missing__(self, key):
            return f"?{key}"
    d = Safe(operands)
    for k, v in list(d.items()):
        if isinstance(v, int) and v in strings:
            d[k] = json.dumps(strings[v])
    try:
        return tmpl.format(**d)
    except Exception:
        return tmpl


def lift_instructions_v147(instrs: list, strings: list) -> list:
    str_map = {i: s for i, s in enumerate(strings)}
    lines = []
    for ins in instrs:
        name, tmpl = OPCODES_V147.get(ins["op"], (f"OP{ins['op']}", "???"))
        body = _fmt_tmpl_v147(tmpl, ins["operands"], str_map)
        op_str = " ".join(f"{k}={v}" for k, v in ins["operands"].items())
        lines.append(f"{ins['idx']:5d}  {name:<12s} {op_str:<40s} ; {body}")
    return lines


def generate_lua_source_v147(instrs: list, strings: list, meta: dict) -> str:
    str_map = {i: s for i, s in enumerate(strings)}
    out = [
        "-- Luraph v14.7 recovered (Decomrap merged engine)",
        f"-- bytecode_size={meta.get('size')}  strings={meta.get('string_count')}  instr≈{len(instrs)}",
        "-- register-level reconstruction; original names discarded by Luraph",
        "",
    ]
    if strings:
        out.append("local __S = {")
        for i, s in enumerate(strings[:500]):
            out.append(f"  [{i}] = {json.dumps(s)},")
        out.append("}")
        out.append("")
    out.append("local function main(...)")
    out.append("  local R = {}")
    out.append("  local U = {}")
    out.append("  while true do")
    for ins in instrs[:6000]:
        name, tmpl = OPCODES_V147.get(ins["op"], (f"OP{ins['op']}", "unknown"))
        body = _fmt_tmpl_v147(tmpl, ins["operands"], str_map)
        lua_line = re.sub(r"K\[(\d+)\]", r"__S[\1]", body)
        lua_line = re.sub(r"goto (\d+)", r"-- goto \1", lua_line)
        out.append(f"    -- [{ins['idx']}] {name}")
        out.append(f"    {lua_line}")
    out.append("    break")
    out.append("  end")
    out.append("end")
    out.append("")
    out.append("return main(...)")
    return "\n".join(out)



# ═══════════════════════════════════════════════════════════════
# Luraph v15.1 static recovery engine (buffer/metatable VM)
# Full live decrypt needs Luau sandbox; this path does offline peel + surface
# ═══════════════════════════════════════════════════════════════

def detect_luraph_v151(source: str) -> bool:
    head = source[:2500]
    explicit = re.search(r"Luraph Obfuscator v([0-9.]+)", head, re.I)
    if explicit:
        return explicit.group(1) == "15.1"
    if "return setmetatable({" in head and re.search(r"buffer\.(?:fromstring|readu8|writeu8)", source[:12000]):
        if "LPH" in source[:200000] or re.search(r"\[=\[LPH", source[:80000]):
            return True
    return False


def _extract_lph_brackets_v15(source: str) -> list:
    """v15.x long-bracket LPH payloads (any = depth)."""
    out = []
    for m in re.finditer(r"\[(=*)\[(LPH.*?)\]\1\]", source, re.S):
        out.append(m.group(2))
    return out


def _decode_base85_stream(payload: str, drop: int = 5) -> bytes:
    data = payload[drop - 1:] if len(payload) >= drop else payload
    if data.startswith("LPH") and len(data) > 4:
        # skip LPH + one marker char when present (LPH? / LPH! / LPH%)
        if len(data) > 4 and not (33 <= ord(data[3]) <= 126 and data[3].isalnum()):
            data = data[4:]
        else:
            data = data[3:]
    data = data.replace("z", "!!!!!")
    out = bytearray()
    n = len(data)
    i = 0
    while i + 5 <= n:
        chunk = data[i:i + 5]
        if any(ord(c) < 33 or ord(c) > 117 for c in chunk):
            i += 1
            continue
        b1, b2, b3, b4, b5 = (ord(c) for c in chunk)
        value = ((b5 - 33) + (b4 - 33) * 85 + (b3 - 33) * 7225
                 + (b2 - 33) * 614125 + (b1 - 33) * 52200625)
        out += struct.pack("<I", value & 0xFFFFFFFF)
        i += 5
    return bytes(out)


def _try_lzma_variants(raw: bytes):
    if not raw:
        return None
    synth = bytes([3]) + struct.pack("<I", 1 << 24) + b"\xff" * 8 + raw
    for candidate in (raw, synth, b"\x5d\x00\x00\x80\x00" + raw, raw[1:], raw[2:]):
        try:
            return lzma.decompress(candidate)
        except Exception:
            continue
    return None


def _scan_printable_runs(data: bytes, limit: int = 4000) -> list:
    out = []
    i, n = 0, len(data)
    while i < n and len(out) < limit:
        if 32 <= data[i] < 127:
            j = i
            while j < n and 32 <= data[j] < 127:
                j += 1
            if j - i >= 4:
                s = data[i:j].decode("ascii", errors="ignore")
                if s not in out:
                    out.append(s)
            i = j
        else:
            i += 1
    return out


def _xor_peel(data: bytes, max_keys: int = 8) -> list:
    """Try single-byte XOR keys on a bounded prefix; keep high-ASCII runs."""
    results = []
    sample = data[: min(len(data), 32768)]
    for key in range(1, 64):  # 좁은 키 공간 — 전체 255 스캔은 대형 페이로드에서 폭주
        dec = bytes(b ^ key for b in sample)
        printable = sum(1 for b in dec if 32 <= b < 127 or b in (9, 10, 13))
        ratio = printable / max(1, len(dec))
        if ratio < 0.80:
            continue
        runs = _scan_printable_runs(dec, limit=80)
        score = sum(1 for r in runs if re.search(r"[A-Za-z]{4,}", r))
        if score >= 3:
            full = bytes(b ^ key for b in data[: min(len(data), 200000)])
            results.append((score, key, runs, full))
        if len(results) >= max_keys:
            break
    results.sort(key=lambda x: -x[0])
    return results[:5]


def peel_luraph_v151(source: str) -> dict:
    steps = []
    payloads = _extract_lph_brackets_v15(source)
    steps.append(f"LPH long-bracket 개수={len(payloads)}")
    apis = sorted(set(re.findall(r"\b(?:buffer|bit32|string|table|math)\.\w+", source[:20000])))
    steps.append(f"stdlib 별칭={len(apis)} → {', '.join(apis[:12])}")
    blobs = []
    for idx, p in enumerate(payloads[:6]):
        raw = _decode_base85_stream(p, drop=5)
        steps.append(f"payload[{idx}] base85 → {len(raw)} B")
        dec = _try_lzma_variants(raw)
        if dec:
            steps.append(f"payload[{idx}] lzma 성공 → {len(dec)} B")
            blobs.append(("lzma", dec))
        else:
            # XOR heuristic on base85 output
            xors = _xor_peel(raw)
            if xors:
                score, key, runs, dec = xors[0]
                steps.append(f"payload[{idx}] xor key={key} score={score} runs={len(runs)}")
                blobs.append(("xor", dec))
            else:
                steps.append(f"payload[{idx}] 압축해제 실패 — raw 보관")
                blobs.append(("raw", raw))
    return {
        "ok": bool(payloads or apis),
        "payloads": len(payloads),
        "blobs": blobs,
        "apis": apis,
        "steps": steps,
        "pow2": re.search(r"\{\[0\]=1,2,4,8,16,32,64,128", source[:4000]) is not None,
    }


def recover_luraph_v151(source: str) -> dict:
    """Luraph v15.1 복원: 탐지 → LPH 버퍼 추출 → 문자열/API 표면 → 부분 리프트."""
    logs = []
    t0 = time.time()

    def log(stage, name, ok, message, detail=""):
        logs.append({
            "stage": stage, "name": name, "ok": ok,
            "message": message, "detail": (detail or "")[:2000],
        })

    if not detect_luraph_v151(source):
        log("detect", "luraph_v151", False, "Luraph v15.1 아님")
        return {
            "success": False, "status": "unsupported", "source": None,
            "tool_used": "luraph_v151_engine", "warning": "Luraph v15.1 시그니처 없음",
            "logs": logs, "dump": {}, "obfuscator": "unknown", "version": None,
        }

    log("detect", "luraph_v151", True, "Luraph v15.1 시그니처 일치")
    peel = peel_luraph_v151(source)
    for s in peel["steps"]:
        log("peel", "v151", True, s)

    strings = []
    for kind, blob in peel.get("blobs") or []:
        if not isinstance(blob, (bytes, bytearray)):
            continue
        strings.extend(_scan_printable_runs(bytes(blob), limit=2500))
    seen = set()
    uniq = []
    for s in strings:
        if s not in seen and len(s) >= 4:
            seen.add(s)
            uniq.append(s)
    strings = uniq[:2500]
    log("decode", "strings", True, f"출력 가능 문자열={len(strings)}")
    apis = peel.get("apis") or []
    log("decode", "apis", True, f"API={len(apis)}")

    lines = [
        "-- Luraph v15.1 복원 결과 (Decomrap 정적 엔진)",
        f"-- 원본 크기={len(source)}B  LPH 페이로드={peel.get('payloads')}  문자열={len(strings)}",
        "-- 참고: v15.1은 실행 시점 상수 복호화(lazy decrypt)를 씀.",
        "-- 이 패스는 셸 API 목록 + LPH 버퍼에서 뽑은 문자열 표면을 출력함.",
        "-- 완전한 제어흐름/레지스터 리프트는 라이브 Luau 샌드박스 경로가 필요함.",
        "",
        "-- ──── 셸 stdlib / buffer API 별칭 ────",
    ]
    for a in apis:
        lines.append(f"--   {a}")
    if peel.get("pow2"):
        lines.append("--   pow2 테이블 감지 (디스패치 헬퍼)")
    lines.append("")
    lines.append("-- ──── LPH 버퍼 출력 가능 문자열 ────")
    lines.append("local __S = {")
    for i, s in enumerate(strings[:1000]):
        lines.append(f"  [{i}] = {json.dumps(s)},")
    lines.append("}")
    lines.append("")
    lines.append("-- ──── 구조 메모 ────")
    lines.append("-- VM 형태: return setmetatable({ ... API 맵 ... }, 메타테이블)")
    lines.append("-- 페이로드: buffer.fromstring / readu8 / writeu8 기반 바이트코드 스트림")
    lines.append("-- 안티탬퍼: 환경 프로브 → 크래시/스핀 (동적 실행 전 격리 필요)")
    lines.append("-- 다음 단계: 클로저 메이커 훅 + 라이브 상수 페치로 전체 소스 리프트")
    lines.append("")
    lines.append("return __S")

    final = "\n".join(lines)
    log("done", "recover", True, f"소요={time.time()-t0:.2f}s 결과={len(final)}B")
    return {
        "success": True,
        "status": "ok" if strings else "partial",
        "source": final,
        "tool_used": "luraph_v151_engine",
        "warning": "정적 표면 복원 — 라이브 상수 복호화는 이 경로에 없음" if strings else "문자열 추출 실패",
        "logs": logs,
        "dump": {
            "string_count": len(strings),
            "decrypted_strings": strings[:150],
            "apis": apis,
            "payloads": peel.get("payloads"),
            "pow2_table": bool(peel.get("pow2")),
        },
        "obfuscator": "Luraph",
        "version": "15.1",
    }


def recover_luraph_v147(source: str) -> dict:
    """Dedicated L14.7 path: peel → surface decode → opcode lift → Lua emit."""
    logs = []
    t0 = time.time()

    def log(stage, name, ok, message, detail=""):
        logs.append({"stage": stage, "name": name, "ok": ok, "message": message, "detail": (detail or "")[:2000]})

    if not detect_luraph_v147(source):
        log("detect", "luraph_v147", False, "not Luraph v14.7")
        return {"success": False, "status": "unsupported", "source": None,
                "tool_used": "luraph_v147_engine", "warning": "not Luraph v14.7",
                "logs": logs, "dump": {}, "obfuscator": "unknown", "version": None}

    log("detect", "luraph_v147", True, "Luraph v14.7 signature matched")
    peel = peel_luraph_v147(source)
    for s in peel["steps"]:
        log("peel", "envelope", True, s)

    if not peel["ok"]:
        log("peel", "envelope", False, peel.get("error") or "peel failed")
        surface = decode_bytecode_surface_v147(source.encode("latin-1", errors="replace")[:2_000_000])
        handler_inventory = _luraph_handler_inventory(source)
        lines = [
            "-- Decomrap L14.7 static report (peel incomplete)",
            f"-- source_bytes={len(source)}",
            f"-- steps: {'; '.join(peel.get('steps') or [])}",
            f"-- surface strings={surface.get('string_count')} leb={surface.get('leb_values')}",
            "-- strings sample:",
        ]
        for s in (surface.get("strings") or [])[:40]:
            lines.append(f"--   {json.dumps(s)[:120]}")
        lines.append(f"-- extracted handler candidates={handler_inventory.get('handler_count', 0)}")
        lines.append("-- numeric handler keys=" + ", ".join(map(str, handler_inventory.get("numeric_handler_keys", [])[:200])))
        lines.append("-- handler inventory (structural only):")
        lines.append("-- " + json.dumps(handler_inventory.get("handlers", [])[:100], ensure_ascii=True, separators=(",", ":"))[:30000])
        lines.append("-- top opcodes:")
        for op, cnt in (surface.get("top_opcodes") or [])[:15]:
            name = OPCODES_V147.get(op, (f"OP{op}",))[0]
            lines.append(f"--   {op} ({name}): {cnt}")
        return {"success": False, "status": "partial", "source": "\n".join(lines),
                "tool_used": "luraph_v147_engine|peel-fail",
                "warning": "envelope peel failed; static report only",
                "logs": logs, "dump": {"strings": surface.get("strings", [])[:80],
                                       "string_count": surface.get("string_count"),
                                       "vm_handler_inventory": handler_inventory},
                "obfuscator": "Luraph", "version": "14.7"}

    vm_src, bytecode = peel["vm_source"], peel["bytecode"]
    if vm_src:
        log("peel", "vm_interpreter", True, f"recovered {len(vm_src)} bytes interpreter")
    if bytecode:
        log("peel", "bytecode", True, f"recovered {len(bytecode)} bytes bytecode")

    surface = decode_bytecode_surface_v147(bytecode or b"")
    log("decode", "surface", True,
        f"strings={surface['string_count']} leb={surface['leb_values']} instr_guess={len(surface['instructions_guess'])}")

    instrs = surface["instructions_guess"]
    strings = surface["strings"]
    disasm = lift_instructions_v147(instrs, strings)
    log("lift", "opcodes", True, f"lifted {len(disasm)} instructions")
    lua = generate_lua_source_v147(instrs, strings, surface)

    parts = [lua]
    if disasm:
        parts.append("\n-- ──── annotated disassembly ────\n")
        parts.append("\n".join(disasm[:3000]))
    if vm_src:
        try:
            vm_text = vm_src.decode("utf-8", errors="replace")
        except Exception:
            vm_text = vm_src.decode("latin-1", errors="replace")
        parts.append("\n-- ──── recovered VM interpreter (source) ────\n")
        parts.append(vm_text[:120000])

    final = "\n".join(parts)
    log("done", "recover", True, f"elapsed={time.time()-t0:.2f}s final_bytes={len(final)}")
    return {
        "success": True,
        "status": "ok" if instrs or strings else "partial",
        "source": final,
        "tool_used": "luraph_v147_engine",
        "warning": None if instrs else "instruction lift sparse",
        "logs": logs,
        "dump": {
            "string_count": len(strings),
            "decrypted_strings": strings[:120],
            "top_opcodes": surface.get("top_opcodes", [])[:20],
            "instruction_count": len(instrs),
            "bytecode_size": surface.get("size"),
            "vm_interpreter_size": len(vm_src) if vm_src else 0,
        },
        "obfuscator": "Luraph",
        "version": "14.7",
    }




# ═══════════════════════════════════════════════════════════════
# Luraph v14.4.x / v14.6 static VM registration + envelope inspector
# ═══════════════════════════════════════════════════════════════

def detect_luraph_v14_legacy(source: str) -> bool:
    return bool(re.search(
        r"This file was protected using Luraph Obfuscator v14\.(?:4(?:\.2)?|6)\b",
        source[:1200], re.I
    ))


def _lph_v14_decode_payload(payload: str) -> bytes:
    """Decode the v14.4/v14.6 wrapper's 5-char base85 groups.
    The wrapper strips the four-byte LPH marker, expands 'z' to five
    zero-digit characters, and string.pack('>I4', value) writes big-endian.
    This only peels the transport encoding; it does not decrypt the VM blob.
    """
    data = re.sub(r"\s+", "", payload)
    if data.startswith("LPH") and len(data) >= 4:
        data = data[4:]
    data = data.replace("z", "!!!!!")
    out = bytearray()
    for pos in range(0, len(data) - 4, 5):
        group = data[pos:pos + 5]
        if len(group) != 5:
            break
        digits = [ord(ch) - 33 for ch in group]
        if any(d < 0 or d >= 85 for d in digits):
            continue
        value = 0
        for digit in digits:
            value = value * 85 + digit
        out.extend(struct.pack(">I", value & 0xFFFFFFFF))
    return bytes(out)


def _lph_blob_strings(blob: bytes, min_len: int = 4, limit: int = 160) -> list[str]:
    found, seen = [], set()
    for match in re.finditer(rb"[\x20-\x7e]{%d,}" % min_len, blob):
        try:
            value = match.group().decode("ascii")
        except Exception:
            continue
        if value not in seen:
            seen.add(value)
            found.append(value[:240])
            if len(found) >= limit:
                break
    return found


def analyze_luraph_v14_legacy(source: str) -> dict:
    header = re.search(r"Luraph Obfuscator v([0-9.]+)", source[:1200], re.I)
    version = header.group(1) if header else "14.x"
    payloads = re.findall(r"\[(=*)\[(LPH[\s\S]*?)\]\1\]", source)
    blobs = []
    for idx, (_, payload) in enumerate(payloads[:8]):
        decoded = _lph_v14_decode_payload(payload)
        blobs.append({
            "index": idx,
            "encoded_chars": len(payload),
            "decoded_bytes": len(decoded),
            "decoded_prefix_hex": decoded[:32].hex(),
            "decoded_ascii_strings": _lph_blob_strings(decoded, limit=30),
            "transport_decode_only": True,
        })

    # Handler/helper structure is reported as candidates, not assumed semantics.
    helper_names = re.findall(r"\b([A-Za-z_]\w*)\s*=\s*function\s*\(", source)
    api_names = sorted(set(re.findall(
        r"\b(?:string|table|math|bit32|coroutine|buffer)\.([A-Za-z_]\w*)", source
    )))
    equality_ops = []
    for token in re.findall(r"\b[A-Za-z_]\w*\s*==\s*(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d+)", source):
        try:
            equality_ops.append(int(token.replace("_", ""), 0))
        except ValueError:
            pass
    range_ops = []
    for token in re.findall(r"\b[A-Za-z_]\w*\s*<=?\s*(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d+)", source):
        try:
            range_ops.append(int(token.replace("_", ""), 0))
        except ValueError:
            pass

    if version.startswith("14.4"):
        layout = "v14.4.2 legacy closure/table VM"
    elif version.startswith("14.6"):
        layout = "v14.6 legacy closure/table VM"
    else:
        layout = "Luraph v14 legacy VM"

    return {
        "version": version,
        "layout": layout,
        "payload_count": len(payloads),
        "payloads": blobs,
        "helper_function_count": len(helper_names),
        "helper_function_names_sample": helper_names[:100],
        "standard_api_names": api_names,
        "numeric_dispatch_equality_candidates": sorted(set(x for x in equality_ops if 0 <= x <= 65535)),
        "numeric_dispatch_range_candidates": sorted(set(x for x in range_ops if 0 <= x <= 65535)),
        "buffer_api_calls": len(re.findall(r"\bbuffer\.[A-Za-z_]\w*", source)),
        "vm_families_registered": ["luraph_v14_legacy_closure_vm", "luraph_v14_dispatch"],
        "execution_performed": False,
        "limitations": [
            "LPH base85 transport layer decoded only; payload bytes remain encrypted/packed.",
            "Opcode equality/range values are candidates, not verified opcode meanings.",
            "Original identifiers, control-flow graph and exact source statements are not recoverable from this report alone.",
        ],
    }


def recover_luraph_v14_legacy(source: str) -> dict:
    report = analyze_luraph_v14_legacy(source)
    version = report["version"]
    lines_out = [
        f"-- Decomrap — Luraph v{version} static VM recovery report",
        "-- This is a structural report, not reconstructed original source.",
        f"-- VM layout: {report['layout']}",
        f"-- Payloads: {report['payload_count']}",
        f"-- Helper functions: {report['helper_function_count']}",
        "-- Transport decode: v14 big-endian base85 groups; payload encryption/packing remains.",
        "",
        "-- API surface: " + ", ".join(report["standard_api_names"][:100]),
        "-- Dispatch equality candidates: " + ", ".join(map(str, report["numeric_dispatch_equality_candidates"][:160])),
        "-- Dispatch range candidates: " + ", ".join(map(str, report["numeric_dispatch_range_candidates"][:160])),
    ]
    for blob in report["payloads"]:
        lines_out.extend([
            "",
            f"-- Payload {blob['index']}: encoded={blob['encoded_chars']} chars decoded={blob['decoded_bytes']} bytes",
            f"-- Prefix hex: {blob['decoded_prefix_hex']}",
        ])
        for value in blob["decoded_ascii_strings"][:20]:
            lines_out.append("-- String candidate: " + value.replace("\n", " ")[:200])
    lines_out.extend(["", "-- Limitations:"])
    lines_out.extend("-- " + item for item in report["limitations"])
    return {
        "success": False,
        "status": "partial",
        "source": "\n".join(lines_out) + "\n",
        "tool_used": "luraph_v14_legacy_static_vm",
        "warning": "v14 payload transport was decoded and VM structure registered, but the encrypted bytecode has not been lifted into original Lua statements.",
        "obfuscator": "Luraph",
        "version": version,
        "dump": {"luraph_vm_analysis": report},
        "logs": [
            {"stage": "detect", "name": "Luraph v14 legacy VM", "ok": True, "message": f"v{version} matched"},
            {"stage": "peel", "name": "LPH base85", "ok": True, "message": f"{report['payload_count']} payload(s) inspected"},
            {"stage": "lift", "name": "VM bytecode", "ok": False, "message": "bytecode encryption/format not yet resolved"},
        ],
    }




# ═══════════════════════════════════════════════════════════════
# Luraph cross-version static VM registry (v13.x–v16.x and unknown)
# ═══════════════════════════════════════════════════════════════

def detect_luraph_version(source: str) -> Optional[str]:
    """Read the explicit Luraph header without guessing from VM syntax."""
    m = re.search(r"Luraph Obfuscator\s+v([0-9]+(?:\.[0-9]+){0,3})", source[:3000], re.I)
    return m.group(1) if m else None


def _lua_string_literals(source: str, limit: int = 600) -> list[str]:
    """Extract plausible plaintext strings; skip encoded LPH payload blocks."""
    out, seen = [], set()
    for m in re.finditer(r"\\[(=*)\\[(.*?)\\]\\1\\]", source, re.S):
        value = m.group(2)
        if value.startswith("LPH") or len(value) > 512 or re.search(r"\\bfunction\\b|\\breturn\\b", value):
            continue
        if len(value) >= 3 and value not in seen:
            seen.add(value)
            out.append(value[:240])
            if len(out) >= limit:
                return out
    for m in re.finditer(r"""(['"])((?:\\\\.|(?!\\1)[^\\\\])*)\\1""", source):
        raw = m.group(2)
        try:
            value = bytes(raw, "utf-8").decode("unicode_escape")
        except Exception:
            value = raw
        if len(value) < 3 or value.startswith("LPH"):
            continue
        alpha_ratio = sum(ch.isalpha() for ch in value) / max(1, len(value))
        if len(value) >= 8 and alpha_ratio < 0.20:
            continue
        if value not in seen:
            seen.add(value)
            out.append(value[:240])
            if len(out) >= limit:
                break
    return out


def analyze_luraph_cross_version(source: str) -> dict:
    """Version-agnostic structural inventory. No protected code is executed."""
    version = detect_luraph_version(source) or "unknown"
    head = source[:50000]
    payload_matches = list(re.finditer(r"\[(=*)\[(LPH[\s\S]*?)\]\1\]", source))
    payloads = []
    for i, m in enumerate(payload_matches[:20]):
        body = m.group(2)
        payloads.append({
            "index": i, "offset": m.start(), "encoded_chars": len(body),
            "marker": body[:8], "long_bracket_depth": len(m.group(1)),
        })

    strings = _lua_string_literals(source, 3000)
    api_calls = sorted(set(re.findall(
        r"\b(string|table|math|bit32|buffer|coroutine|utf8|debug|os)\.([A-Za-z_]\w*)",
        source
    )))
    api_calls = [a + "." + b for a, b in api_calls]
    function_names = re.findall(
        r"\b([A-Za-z_]\w*)\s*=\s*function\s*\(", source
    )
    keyed_functions = re.findall(
        r"\[\s*(?:([0-9]+)|(['\"])(.*?)\2)\s*\]\s*=\s*function\s*\(", source
    )
    numeric_constants = []
    for token in re.findall(r"(?<![\w.])(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d{1,8})(?![\w.])", source):
        try:
            n = int(token.replace("_", ""), 0)
            if 0 <= n <= 65535:
                numeric_constants.append(n)
        except ValueError:
            pass

    features = {
        "setmetatable_dispatch": "setmetatable" in source,
        "buffer_api": bool(re.search(r"\bbuffer\.(?:fromstring|readu8|readu16|readu32|writeu8)", source)),
        "bit32_api": "bit32." in source,
        "loadstring_layer": "loadstring" in source,
        "string_pack": "string.pack" in source,
        "closure_table_vm": bool(re.search(r"\[\s*\d+\s*\]\s*=\s*function", source)),
        "long_bracket_payloads": bool(payloads),
        "task_or_roblox_api": bool(re.search(r"\b(task|game|workspace|Instance)\.", source)),
    }
    if version.startswith("14."):
        family = "luraph-v14-legacy-or-dispatch-vm"
    elif version.startswith("15."):
        family = "luraph-v15-buffer-or-table-vm"
    elif version.startswith("13."):
        family = "luraph-v13-legacy-vm"
    elif version.startswith("16."):
        family = "luraph-v16-vm-unverified"
    else:
        family = "luraph-unknown-version-vm"

    return {
        "version": version, "family": family, "source_bytes": len(source.encode("utf-8", "replace")),
        "payloads": payloads, "payload_count": len(payload_matches),
        "function_count": len(re.findall(r"\bfunction\b", source)),
        "named_function_assignments": function_names[:500],
        "numeric_keyed_function_count": len(keyed_functions),
        "api_calls": api_calls, "string_count": len(strings), "strings": strings,
        "numeric_constant_candidates": sorted(set(numeric_constants))[:1000],
        "features": features, "execution_performed": False,
        "recovery_level": "static-structure-only",
        "limitations": [
            "VM opcode semantics and operand layouts are not inferred from numeric constants alone.",
            "Encrypted/compressed LPH payloads require the exact version-specific decoder and key schedule.",
            "A source-level control-flow reconstruction requires verified opcode semantics and runtime state.",
        ],
    }



# ═══════════════════════════════════════════════════════════════
# Luraph VM handler extraction and control-flow inventory
# ═══════════════════════════════════════════════════════════════

def _lua_lex_tokens(source: str) -> list[dict]:
    """Small Lua/Luau lexer preserving offsets; strings/comments are opaque."""
    tokens = []
    i, n = 0, len(source)
    while i < n:
        c = source[i]
        if c.isspace():
            i += 1
            continue
        if source.startswith("--", i):
            # Long comment: --[=[ ... ]=]
            m = re.match(r'--\[(=*)\[', source[i:])
            if m:
                close = "]" + m.group(1) + "]"
                j = source.find(close, i + m.end())
                i = n if j < 0 else j + len(close)
            else:
                j = source.find("\n", i + 2)
                i = n if j < 0 else j + 1
            continue
        if c in "'\"":
            q, j = c, i + 1
            while j < n:
                if source[j] == "\\":
                    j += 2
                elif source[j] == q:
                    j += 1
                    break
                else:
                    j += 1
            tokens.append({"v": source[i:j], "s": i, "e": j, "kind": "string"})
            i = j
            continue
        if c == "[":
            m = re.match(r'\[(=*)\[', source[i:])
            if m:
                close = "]" + m.group(1) + "]"
                j = source.find(close, i + m.end())
                j = n if j < 0 else j + len(close)
                tokens.append({"v": source[i:j], "s": i, "e": j, "kind": "string"})
                i = j
                continue
        if c.isalpha() or c == "_":
            j = i + 1
            while j < n and (source[j].isalnum() or source[j] == "_"):
                j += 1
            tokens.append({"v": source[i:j], "s": i, "e": j, "kind": "id"})
            i = j
            continue
        if c.isdigit():
            j = i + 1
            while j < n and (source[j].isalnum() or source[j] in "._"):
                j += 1
            tokens.append({"v": source[i:j], "s": i, "e": j, "kind": "number"})
            i = j
            continue
        op = next((x for x in ("...", "..", "==", "~=", "<=", ">=", "::", "//", "<<", ">>") if source.startswith(x, i)), None)
        if op:
            tokens.append({"v": op, "s": i, "e": i + len(op), "kind": "symbol"})
            i += len(op)
        else:
            tokens.append({"v": c, "s": i, "e": i + 1, "kind": "symbol"})
            i += 1
    return tokens


def _lua_function_end(tokens: list[dict], start_index: int) -> Optional[int]:
    """Return token index of matching `end` for a function token."""
    depth, repeat_depth = 0, 0
    for k in range(start_index, len(tokens)):
        v = tokens[k]["v"]
        if v == "function":
            depth += 1
        elif v == "if":
            depth += 1
        elif v == "do":
            depth += 1
        elif v == "repeat":
            depth += 1
            repeat_depth += 1
        elif v == "until":
            if repeat_depth:
                depth -= 1
                repeat_depth -= 1
        elif v == "end":
            depth -= 1
            if depth == 0:
                return k
    return None


def _luraph_handler_inventory(source: str, limit: int = 1200) -> dict:
    """Extract top-level table function entries and summarize their VM behavior."""
    toks = _lua_lex_tokens(source)
    handlers = []
    seen = set()
    # Locate [constant] = function(...) and identifier = function(...) entries.
    for i, tok in enumerate(toks):
        if tok["v"] != "function":
            continue
        key, name, lhs_start = None, None, tok["s"]
        if i >= 3 and toks[i-1]["v"] == "=":
            if toks[i-2]["kind"] == "number":
                key = toks[i-2]["v"]
                if i >= 5 and toks[i-3]["v"] == "[" and toks[i-4]["v"] == "]":
                    lhs_start = toks[i-4]["s"]
            elif toks[i-2]["kind"] == "id":
                name = toks[i-2]["v"]
                lhs_start = toks[i-2]["s"]
        # Exact bracket form [123] = function has tokens [ 123 ] = function.
        if i >= 4 and toks[i-1]["v"] == "=" and toks[i-2]["v"] == "]" and toks[i-3]["kind"] == "number" and toks[i-4]["v"] == "[":
            key = toks[i-3]["v"]
            lhs_start = toks[i-4]["s"]
        end_i = _lua_function_end(toks, i)
        if end_i is None:
            continue
        body_start = tok["e"]
        body_end = toks[end_i]["s"]
        # Ignore deeply nested function expressions; inventory assignment-level handlers.
        prefix = source[max(0, lhs_start-100):lhs_start]
        if key is None and name is None:
            continue
        ident = (key, name, lhs_start)
        if ident in seen:
            continue
        seen.add(ident)
        body = source[body_start:body_end]
        params = ""
        if i + 1 < len(toks) and toks[i+1]["v"] == "(":
            par = i + 2
            while par < len(toks) and toks[par]["v"] != ")":
                par += 1
            if par < len(toks):
                params = source[toks[i+1]["s"]:toks[par]["e"]]
        # Summaries are candidates, not semantic opcode claims.
        thresholds = re.findall(r'\b(?:if|elseif)\s+([^;\n]{1,100}?)\s+then', body)
        table_refs = sorted(set(re.findall(r'\b(?:[A-Za-z_]\w*)\s*\[\s*(\d{1,4})\s*\]', body)), key=lambda x: int(x))
        api_refs = sorted(set(re.findall(r'\b(buffer|bit32|string|table|math|coroutine|utf8)\.([A-Za-z_]\w*)', body)))
        returns = len(re.findall(r'\breturn\b', body))
        ops = sorted(set(re.findall(r'(?<![<>=~])(?:==|~=|<=|>=|//|<<|>>|[+\-*/%^<>=])', body)))
        handlers.append({
            "key": key, "name": name, "params": params[:500],
            "source_offset": lhs_start, "body_bytes": len(body),
            "branch_conditions": thresholds[:40],
            "table_index_candidates": table_refs[:100],
            "api_calls": [a+"."+b for a,b in api_refs],
            "return_count": returns, "operator_set": ops,
            "body_preview": body[:1800],
        })
        if len(handlers) >= limit:
            break
    numeric_keys = [int(h["key"]) for h in handlers if h["key"] and h["key"].isdigit()]
    return {
        "handler_count": len(handlers),
        "numeric_handler_keys": sorted(set(numeric_keys)),
        "named_handler_count": sum(1 for h in handlers if h["name"]),
        "handlers": handlers,
        "lexer_token_count": len(toks),
        "note": "Handler keys and branch predicates are structural candidates; no opcode meaning is assigned without behavioral validation."
    }


def _luraph_vm_recovery_report(source: str) -> dict:
    base = analyze_luraph_cross_version(source)
    inv = _luraph_handler_inventory(source)
    # Extract direct dispatch/table patterns without asserting their meaning.
    dispatch = []
    for pat in (
        r'\b([A-Za-z_]\w*)\s*\[\s*([A-Za-z_]\w*)\s*\]\s*\(',
        r'\b([A-Za-z_]\w*)\s*\[\s*(\d{1,4})\s*\]\s*[,;)]',
        r'\b([A-Za-z_]\w*)\s*\[\s*([A-Za-z_]\w*)\s*\]\s*[,;)]',
    ):
        for m in re.finditer(pat, source):
            dispatch.append({"table": m.group(1), "index": m.group(2), "offset": m.start()})
            if len(dispatch) >= 500:
                break
    base["vm_handler_inventory"] = inv
    base["dispatch_access_candidates"] = dispatch[:500]
    base["recovery_level"] = "vm-handler-inventory-and-static-control-flow"
    base["limitations"] = [
        "This pass extracts handler bodies, branch predicates, table-index references and API calls; these are not yet proven opcode semantics.",
        "Version-specific payload decoding and encryption keys must be recovered before lifting encrypted bytecode.",
        "Source-level control flow requires a verified operand schema and behavioral tests against known input/output pairs.",
        "Exact original variable names, comments and formatting cannot generally be recovered from an obfuscated representation."
    ]
    return base


def recover_luraph_cross_version(source: str) -> dict:
    report = _luraph_vm_recovery_report(source)
    version = report["version"]
    strings = report["strings"]
    lines = [
        f"-- Decomrap Luraph cross-version recovery report v{version}",
        "-- Static structural recovery; protected bytecode was not executed.",
        f"-- VM family: {report['family']}",
        f"-- Input bytes: {report['source_bytes']}",
        f"-- Functions: {report['function_count']}  keyed handlers: {report['numeric_keyed_function_count']}",
        f"-- LPH payloads: {report['payload_count']}  strings: {report['string_count']}",
        "-- Feature flags:",
    ]
    for key, value in report["features"].items():
        lines.append(f"--   {key}: {value}")
    lines.append("-- API surface: " + ", ".join(report["api_calls"][:120]))
    lines.append("-- Numeric constants are candidates only; they are NOT opcode mappings.")
    inv = report.get("vm_handler_inventory", {})
    lines.append(f"-- Extracted VM handler candidates: {inv.get('handler_count', 0)}")
    lines.append("-- Numeric handler keys: " + ", ".join(map(str, inv.get("numeric_handler_keys", [])[:300])))
    lines.append("-- Handler body inventory (JSON; structural evidence only):")
    lines.append("-- " + json.dumps(inv.get("handlers", [])[:160], ensure_ascii=True, separators=(",", ":"))[:48000].replace("\\n", " "))
    lines.append("")
    lines.append("local __decomrap_strings = {")
    for i, value in enumerate(strings[:500], 1):
        # JSON string syntax is compatible with Lua for ordinary escaped strings.
        lines.append(f"  [{i}] = {json.dumps(value, ensure_ascii=True)},")
    lines.extend(["}", "", "return __decomrap_strings", "", "-- Recovery limitations:"])
    lines.extend("-- " + item for item in report["limitations"])
    return {
        "success": False, "status": "partial", "source": "\n".join(lines) + "\n",
        "tool_used": "luraph_cross_version_static_vm",
        "warning": "정적 구조/문자열 복원 단계입니다. VM 명령어 의미가 검증되지 않아 원본 제어흐름 복원은 완료되지 않았습니다.",
        "obfuscator": "Luraph", "version": version,
        "dump": {"luraph_vm_analysis": report},
        "logs": [
            {"stage": "detect", "name": "Luraph version registry", "ok": True, "message": f"v{version} / {report['family']}"},
            {"stage": "analyze", "name": "VM structure", "ok": True, "message": f"{report['function_count']} functions; {report['payload_count']} payloads"},
            {"stage": "lift", "name": "verified opcode lifting", "ok": False, "message": "opcode map not verified for this version"},
        ],
    }





# ═══════════════════════════════════════════════════════════════
# Luraph evidence-driven VM recovery layer
# ═══════════════════════════════════════════════════════════════

def _luraph_classify_handler(handler: dict) -> dict:
    """Classify handler behavior from observable source features only."""
    body = handler.get("body_preview", "")
    compact = re.sub(r"\s+", "", body)
    apis = set(handler.get("api_calls", []))
    classes = []
    if re.search(r"\b(?:buffer\.readu8|buffer\.readu16|buffer\.readu32|string\.byte)\b", body):
        classes.append("operand_or_byte_read")
    if re.search(r"\b(?:buffer\.writeu8|buffer\.writeu16|buffer\.writeu32|string\.char)\b", body):
        classes.append("byte_or_string_write")
    if re.search(r"(?<![<>=~])[+\-*/%^]", body):
        classes.append("arithmetic_candidate")
    if re.search(r"\b(?:bit32\.(?:band|bor|bxor|lshift|rshift|arshift)|[&|~]|<<|>>)\b", body):
        classes.append("bitwise_candidate")
    if re.search(r"\b(?:return|select|unpack|table\.unpack)\b", body):
        classes.append("return_or_call")
    if re.search(r"\b(?:setmetatable|rawget|rawset|type|typeof)\b", body):
        classes.append("table_or_type_operation")
    if re.search(r"\b(?:coroutine\.yield|coroutine\.resume|pcall|xpcall)\b", body):
        classes.append("call_or_yield")
    if re.search(r"\b(?:if|elseif)\b", body):
        classes.append("conditional")
    if not classes:
        classes.append("unknown")
    return {
        "candidate_operation_classes": classes,
        "body_compact_bytes": len(compact),
        "evidence_strength": "low" if classes == ["unknown"] else "heuristic",
        "semantic_opcode_verified": False,
    }


def _luraph_opcode_evidence(source: str, inventory: dict) -> dict:
    """Build an evidence ledger; never equate numeric constants with opcodes."""
    branch_values = []
    branch_re = re.compile(
        r"\b(?:if|elseif)\s+([^;\n]{1,160}?)\s*(==|~=|<=|>=|<|>)\s*(0[xX][0-9a-fA-F_]+|\d{1,8})\s+then"
    )
    for m in branch_re.finditer(source):
        raw = m.group(3)
        try:
            value = int(raw.replace("_", ""), 0)
        except ValueError:
            continue
        if 0 <= value <= 0xFFFFFFFF:
            branch_values.append({
                "lhs": m.group(1).strip()[:100],
                "operator": m.group(2),
                "value": value,
                "offset": m.start(),
            })

    handlers = []
    for h in inventory.get("handlers", []):
        row = dict(h)
        row.update(_luraph_classify_handler(h))
        handlers.append(row)

    # Cursor/operand-reader patterns are evidence for a bytecode reader, not a
    # complete operand schema.
    cursor_patterns = {
        "increment_by_one": len(re.findall(r"\b[A-Za-z_]\w*\s*=\s*[A-Za-z_]\w*\s*\+\s*1\b", source)),
        "buffer_reads": len(re.findall(r"\bbuffer\.readu(?:8|16|32|64)\s*\(", source)),
        "buffer_writes": len(re.findall(r"\bbuffer\.writeu(?:8|16|32|64)\s*\(", source)),
        "string_byte_reads": len(re.findall(r"\bstring\.byte\s*\(", source)),
        "unpack_calls": len(re.findall(r"\b(?:string\.)?unpack\s*\(", source)),
    }
    decoder_signals = {
        "base85_alphabet_arithmetic": bool(re.search(r"\*\s*85|\b85\s*\*", source)),
        "lzma_range_decoder_shape": all(x in source for x in ("0x00FFFFFF", "2048", "1024")),
        "xor_operations": len(re.findall(r"\b(?:bit32\.bxor|bxor)\s*\(", source)),
        "pack_unpack_calls": len(re.findall(r"\bstring\.(?:pack|unpack)\s*\(", source)),
        "compression_api": bool(re.search(r"\b(?:decompress|inflate|lzma)\b", source, re.I)),
    }
    return {
        "branch_comparison_evidence": branch_values[:1500],
        "branch_comparison_count": len(branch_values),
        "handler_semantic_candidates": handlers[:1200],
        "cursor_and_operand_reader_signals": cursor_patterns,
        "decoder_signals": decoder_signals,
        "verified_opcode_map": False,
        "note": "These are source-derived evidence candidates. Numeric branch values are not assigned opcode meanings without verified dispatch and operand behavior.",
    }


def _luraph_add_evidence(source: str, result: dict) -> dict:
    """Attach version-specific structural evidence to any Luraph recovery path."""
    if not isinstance(result, dict):
        return result
    try:
        inventory = _luraph_handler_inventory(source, limit=1200)
        evidence = _luraph_opcode_evidence(source, inventory)
        report = result.setdefault("dump", {}).setdefault("luraph_vm_analysis", {})
        report["advanced_vm_evidence"] = evidence
        report["vm_handler_inventory"] = inventory
        result.setdefault("logs", []).append({
            "stage": "vm-analysis",
            "name": "handler/operand evidence extraction",
            "ok": True,
            "message": (
                f"{inventory.get('handler_count', 0)} handler candidates; "
                f"{evidence.get('branch_comparison_count', 0)} branch comparisons; "
                f"verified opcode map=False"
            ),
        })
        # Keep status honest: a successful static parse is not a successful lift.
        if result.get("status") == "ok" and not evidence.get("verified_opcode_map"):
            result["status"] = "partial"
            result["success"] = False
        # Add concise, reproducible evidence to textual output.
        summary = [
            "",
            "-- Advanced VM evidence (heuristic; not a verified devirtualization)",
            f"-- Handler candidates: {inventory.get('handler_count', 0)}",
            f"-- Branch comparison candidates: {evidence.get('branch_comparison_count', 0)}",
            "-- Operand reader signals: " + json.dumps(evidence.get("cursor_and_operand_reader_signals", {}), sort_keys=True),
            "-- Decoder signals: " + json.dumps(evidence.get("decoder_signals", {}), sort_keys=True),
            "-- Verified opcode map: false",
        ]
        if isinstance(result.get("source"), str):
            result["source"] = result["source"].rstrip() + "\n" + "\n".join(summary) + "\n"
        result["recovery_capabilities"] = {
            "version_detection": True,
            "payload_transport_analysis": True,
            "handler_inventory": True,
            "branch_evidence": True,
            "operand_reader_evidence": True,
            "verified_bytecode_lifting": False,
            "exact_original_source_recovery": False,
        }
    except Exception as exc:
        result.setdefault("logs", []).append({
            "stage": "vm-analysis", "name": "advanced evidence extraction",
            "ok": False, "message": f"{type(exc).__name__}: {exc}",
        })
    return result


def recover(source: str, forced: Optional[list[dict]] = None) -> dict:
    logs: list[dict] = []

    # Explicit version registry: known dedicated engines first, then a safe
    # cross-version structural fallback for Luraph releases without a verified lifter.
    _lph_version = detect_luraph_version(source)
    if _lph_version and not forced:
        if detect_luraph_v14_legacy(source):
            return _luraph_add_evidence(source, recover_luraph_v14_legacy(source))
        if _lph_version.startswith(("15.0", "15.2")):
            return _luraph_add_evidence(source, recover_luraph_cross_version(source))

    if detect_luraph_v14_legacy(source) and not forced:
        return _luraph_add_evidence(source, recover_luraph_v14_legacy(source))

    def log(stage, name, ok, msg, detail=""):
        logs.append({"stage": stage, "name": name, "ok": ok, "message": msg, "detail": detail})

    # Dedicated Luraph v15.1 path — buffer/metatable VM surface recovery
    if detect_luraph_v151(source) and not forced:
        r151 = recover_luraph_v151(source)
        if r151.get("source"):
            return _luraph_add_evidence(source, r151)

    # Dedicated Luraph v14.7 path (merged engine) — peel → lift → source
    if detect_luraph_v147(source) and not forced:
        r147 = recover_luraph_v147(source)
        if r147.get("source"):
            return _luraph_add_evidence(source, r147)

    analysis = analyze_code(source)
    hits = forced or detect_all_vms(source)
    log(1, "코드 분석 / VM 감지", True,
        f"{analysis.obfuscator} {analysis.version or ''} conf={analysis.confidence:.0%} complexity={analysis.complexity}",
        "hits: " + ", ".join(f"{h['id']}:{h['score']}" for h in hits[:8]))

    probe_info = probe()
    if not probe_info.get("available"):
        log(2, "Lua 런타임", False, "사용 가능한 Lua 런타임 없음",
            str(probe_info.get("error")) + " — requirements.txt 의 lupa 설치 확인")
    else:
        log(2, "Lua 런타임", True, f"{probe_info['lua_version']} via {probe_info['backend']}")

    steps: list[str] = []
    dump: dict = {}
    chosen = None  # (kind, text)
    sandbox_res: dict = {}

    if source.startswith("\x1bLua") or source.startswith("\x1bLJ"):
        steps.append("precompiled bytecode input (luac/LuaJIT) – 소스 디컴파일 불가, 실행만 시도")

    # Luraph 대형 VM: 구문검증/샌드박스 스킵 (제한시간 내 무한대기 방지)
    _lph_fast = (
        "Luraph Obfuscator" in source[:2000]
        or detect_luraph_v151(source)
        or detect_luraph_v147(source)
        or any(h.get("id", "").startswith("luraph") for h in hits)
    )
    if _lph_fast and len(source) > 50_000:
        log(3, "원본 컴파일", True, "스킵 — Luraph 대형 VM (정적 경로)", f"size={len(source)}")
        steps.append("Luraph 대형 VM: 구문검증/샌드박스 스킵")
        # 정적 후보만 돌리고 조기 반환 시도
        static = _static_candidates(source, hits)
        for kind, text_cand in static:
            ok, usable, _ = _compiles(text_cand) if len(text_cand) < 80_000 else (False, text_cand, "too large")
            if ok:
                steps.append(f"static {kind} peel OK ({len(text_cand)}B)")
                return {
                    "success": True,
                    "status": "ok",
                    "source": usable,
                    "tool_used": f"static:{kind}",
                    "warning": "Luraph 대형 VM — 샌드박스 미실행",
                    "logs": logs,
                    "dump": {},
                    "obfuscator": analysis.obfuscator,
                    "version": analysis.version,
                }
        # 전용 엔진이 이미 위에서 처리 못 했으면 버전 공통 정적 분석기 사용
        if _lph_version:
            return _luraph_add_evidence(source, recover_luraph_cross_version(source))
        log(4, "샌드박스 실행(덤프)", True, "스킵 — Luraph 대형 VM")
        report = [
            "-- Luraph 대형 스크립트 정적 경로 (구문검증 타임아웃 회피)",
            f"-- size={len(source)} hits=" + ", ".join(f"{h['id']}:{h['score']}" for h in hits[:8]),
            "-- 전용 v14.7 / v15.1 엔진이 시그니처를 못 잡았거나 forced 모드입니다.",
        ]
        return {
            "success": False,
            "status": "partial",
            "source": "\n".join(report),
            "tool_used": "luraph_static_skip",
            "warning": "구문검증/샌드박스 스킵됨",
            "logs": logs,
            "dump": {},
            "obfuscator": analysis.obfuscator,
            "version": analysis.version,
        }

    run_ok, run_src, cnote = _compiles(source)
    log(3, "원본 컴파일", run_ok, "OK" if run_ok else f"실패: {cnote}", cnote if run_ok else "")
    if cnote and run_ok:
        steps.append(cnote)

    static = _static_candidates(source, hits)
    for kind, text in static:
        ok, usable, _ = _compiles(text)
        if ok:
            steps.append(f"static {kind} peel OK ({len(text)}B)")
            chosen = (kind, usable)
            break

    lph_static = analyze_luraph_vm(source) if any(h["id"] in LURAPH_FAMILY for h in hits) or "Luraph Obfuscator" in source[:1000] else None
    static_only_lph = bool(lph_static and (len(source) > 100_000 or lph_static.get("version", "").startswith(("14.", "15."))))
    if run_ok and probe_info.get("available") and not static_only_lph:
        sandbox_res = run_sandbox(run_src, timeout=int(os.environ.get("SANDBOX_TIMEOUT", "8")))
        if sandbox_res.get("fatal") or sandbox_res.get("compile_error"):
            log(4, "샌드박스 실행(덤프)", False, "실행 실패",
                str(sandbox_res.get("fatal") or sandbox_res.get("compile_error"))[:500])
        else:
            nl = len(sandbox_res.get("layers") or [])
            log(4, "샌드박스 실행(덤프)", bool(sandbox_res.get("ok")),
                f"layers={nl} events={sandbox_res.get('events')} prints={len(sandbox_res.get('prints') or [])} "
                f"retry={sandbox_res.get('attempts')}",
                (to_text(sandbox_res.get("error") or "") or "정상 종료"))
            if sandbox_res.get("timeout"):
                steps.append("sandbox timeout (무한루프/반복 감지, 부분 결과)")
    else:
        reason = "Luraph 대형 VM은 안전/시간 제한으로 정적 분석 우선" if static_only_lph else "컴파일 실패 또는 런타임 없음"
        log(4, "샌드박스 실행(덤프)", False, "건너뜀", reason)

    # ── choose best recovered text ──
    layer_meta = []
    layers = list(sandbox_res.get("layers") or [])
    textual = [l for l in layers if not l.get("bytecode") and not l.get("src", "").startswith("-- [decomrap:http-stub]")]
    textual.sort(key=lambda l: (l.get("depth", 0), l.get("size", 0)), reverse=True)
    for l in textual[:8]:
        ok, usable, note = _compiles(l["src"])
        layer_meta.append({"depth": l.get("depth"), "size": l.get("size"), "compiles": ok, "note": note[:120]})
        if ok and chosen is None:
            chosen = ("loadstring-layer", usable)
            steps.append(f"loadstring 레이어 depth={l.get('depth')} size={l.get('size')} 채택")
    for l in layers:
        if l.get("bytecode"):
            layer_meta.append({"depth": l.get("depth"), "size": l.get("size"), "bytecode": True})

    kind = None
    out_src = None
    strong_hits = [h for h in hits if h.get("score", 0) >= 5]
    if chosen is None and run_ok and not layers and not strong_hits and readability(run_src)["score"] >= 0.7:
        kind = "plain"
        if run_src is source:
            out_src, fmt = _format_verified(source)
        else:
            try:
                out_src, fmt = beautify(source), "format(Luau, 미검증)"
            except Exception:
                out_src, fmt = source, "unformatted"
        steps.append("난독화 아님 — 정리만 수행 (" + fmt + ")")
    elif chosen:
        kind = chosen[0]
        out_src, fmt = _format_verified(chosen[1])
        steps.append("포맷: " + fmt)
    elif sandbox_res.get("trace") or sandbox_res.get("prints") or sandbox_res.get("strings"):
        kind = "trace"
        out_src = _trace_source(sandbox_res, hits)

    if out_src is None and lph_static:
        report = ["-- Decomrap v3.1 static VM report (not deobfuscated source)",
                  "-- Original statements are not recovered; this file contains structural findings only.",
                  "-- Luraph version: " + str(lph_static.get("version") or "unknown"),
                  "-- VM layout: " + str(lph_static.get("layout")),
                  "-- Function count: " + str(lph_static.get("function_count")),
                  "-- Opcode equality candidates: " + ", ".join(map(str, lph_static.get("opcode_equality_candidates", [])[:256])),
                  "-- Opcode range boundaries: " + ", ".join(map(str, lph_static.get("opcode_range_boundaries", [])[:128])),
                  "-- Buffer API calls: " + str(lph_static.get("buffer_api_calls")),
                  "-- Payload metadata: " + json.dumps(lph_static.get("payloads", []), ensure_ascii=True),
                  "-- Next required stage: bytecode decoder + opcode semantic lifting."]
        out_src = "\n".join(report) + "\n"
        kind = "analysis"
        steps.append("static VM report emitted; source recovery not claimed")

    header = ["-- Decomrap v3.1 — " + {
        "loadstring-layer": "loadstring 레이어에서 복원한 소스",
        "lph-envelope": "Luraph envelope(base85+LZMA) 복원 소스",
        "trace": "실행 트레이스 재구성 (원본 아님)",
        "plain": "정리된 소스 (난독화 아님)",
        "analysis": "정적 VM 분석 보고서 (원본 복원 아님)",
        None: "복원 실패",
    }[kind],
        "-- detected: " + (", ".join(f"{h['name']}" for h in hits[:5]) or analysis.obfuscator)]
    if steps:
        header.append("-- steps: " + "; ".join(steps)[:400])
    if kind in ("loadstring-layer", "lph-envelope", "plain") and sandbox_res.get("prints"):
        uniq = []
        for p_ in sandbox_res["prints"]:
            if to_text(p_)[:60] not in uniq:
                uniq.append(to_text(p_)[:60])
        header.append("-- runtime output: " + " | ".join(uniq[:6]))

    final_src = None
    chk = {"ok": False, "errors": ["no source"], "warnings": []}
    if out_src is not None:
        body = out_src if kind == "trace" else to_text(out_src)
        final_src = "\n".join(header) + "\n\n" + body
        chk = compile_check_lua(out_src if run_src is source or kind != "plain" else run_src)
        log(5, "결과 컴파일 검증", chk.get("ok"), "OK" if chk.get("ok") else f"errors={chk.get('errors')}",
            chk.get("engine", ""))
    else:
        log(5, "결과 컴파일 검증", False, "복원된 소스 없음")

    if kind in ("loadstring-layer", "lph-envelope", "plain") and chk.get("ok"):
        status = "complete"
    elif kind in ("trace", "analysis", "loadstring-layer", "lph-envelope", "plain"):
        status = "partial"
    else:
        status = "unresolved"
    success = status == "complete"

    warning = None
    if status == "partial" and kind == "trace":
        warning = ("VM 보호 스크립트라서 원본 문장은 복원하지 못했고, 실행 트레이스로 재구성했습니다. "
                   "print/API 호출/URL/복호화 문자열은 정확하지만 변수명·제어흐름은 원본과 다릅니다.")
    elif status == "partial" and kind == "analysis":
        warning = "정적 VM 분석 보고서입니다. 원본 Lua 문장과 opcode 의미는 아직 복원되지 않았습니다."
    elif status == "partial":
        warning = "복원 소스가 컴파일 검증을 통과하지 못했습니다."
    elif status == "unresolved":
        warning = ("복원 실패: 스크립트가 실행 중 아무것도 남기지 않았거나 컴파일/실행이 막혔습니다. "
                   "로그의 샌드박스 단계 상세를 확인하세요.")

    dump.update(dump_constants_and_strings(source))
    rt_strings = [to_text(s) for s in (sandbox_res.get("strings") or [])]
    dump.update({
        "decrypted_strings": rt_strings[:300],
        "prints": [to_text(p) for p in (sandbox_res.get("prints") or [])],
        "urls": [to_text(u) for u in (sandbox_res.get("urls") or [])],
        "layers": layer_meta,
        "undefined_globals": sandbox_res.get("undefined") or [],
        "events": sandbox_res.get("events"),
        "sandbox_error": to_text(sandbox_res.get("error") or ""),
        "sandbox_backend": sandbox_res.get("backend"),
        "extra_proxies": sandbox_res.get("extra_proxies"),
        "trace_excerpt": to_text((sandbox_res.get("trace") or "")[:6000]),
        "families": [h["id"] for h in hits],
    })
    if rt_strings:
        dump["strings"] = rt_strings[:250] + [s for s in dump.get("strings", []) if s not in set(rt_strings)][:100]
    dump["roblox_env"] = is_roblox_script(source)
    if lph_static:
        dump["luraph_vm_analysis"] = lph_static

    log(6, "검증", success, "성공" if success else ("부분" if status == "partial" else "실패"), warning or "")
    return {
        "success": success,
        "status": status,
        "version": analysis.version,
        "obfuscator": hits[0]["name"] if hits else analysis.obfuscator,
        "analysis": {
            "confidence": analysis.confidence, "complexity": analysis.complexity,
            "features": analysis.features, "notes": analysis.notes, "is_plain": analysis.is_plain_lua,
        },
        "source": final_src,
        "dump": dump,
        "warning": warning,
        "logs": logs,
        "tool_used": f"decomrap3:{kind or 'none'}",
        "compile": chk,
        "hits": hits,
    }


def run_pipeline(source: str) -> dict:
    return recover(source)


def save_run(filename: str, result: dict, source: str) -> str:
    _ensure_data()
    rid = uuid.uuid4().hex[:12]
    rec = {
        "id": rid,
        "created_at": time.time(),
        "filename": filename,
        "success": result.get("success"),
        "status": result.get("status"),
        "version": result.get("version"),
        "obfuscator": result.get("obfuscator"),
        "tool_used": result.get("tool_used"),
        "warning": result.get("warning"),
        "logs": result.get("logs") or [],
        "source_preview": (result.get("source") or "")[:3000],
        "source_full": result.get("source"),
        "input_preview": source[:2000],
        "input_full": source if len(source) < 500_000 else source[:500_000],
        "dump": result.get("dump"),
        "analysis": result.get("analysis"),
        "fix_history": [],
    }
    with _LOCK:
        _RUNS[rid] = rec
        _ORDER.insert(0, rid)
        del _ORDER[80:]
    try:
        (DATA_DIR / f"{rid}.json").write_text(
            json.dumps({k: v for k, v in rec.items() if k not in ("input_full", "source_full")}, ensure_ascii=False),
            encoding="utf-8",
        )
    except Exception:
        pass
    return rid


# ─────────────────────────────────────────────
# FastAPI
# ─────────────────────────────────────────────

app = FastAPI(title="Decomrap", version="3.1.0")


def _check_admin(token: Optional[str]):
    if ADMIN_TOKEN and token != ADMIN_TOKEN:
        raise HTTPException(401, "admin token required")


INDEX = """<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Decomrap v3.1 — Multi-VM Lua Deobfuscator</title>
<style>
:root{--bg:#0b1220;--card:#131c2e;--border:#243047;--text:#e8eef8;--muted:#8b9bb4;--accent:#3b82f6;--ok:#22c55e;--warn:#f59e0b;--fail:#ef4444}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--text);line-height:1.5}
.wrap{max-width:1100px;margin:0 auto;padding:1.25rem 1rem 4rem}
h1{font-size:1.55rem;margin:0 0 .25rem}h2{font-size:1.1rem;margin:0 0 .75rem}
.muted{color:var(--muted);font-size:.9rem}
.card{background:var(--card);border:1px solid var(--border);border-radius:12px;padding:1.15rem;margin:1rem 0}
.grid{display:grid;gap:1rem} @media(min-width:800px){.grid-2{grid-template-columns:1fr 1fr}}
label{display:block;margin:.55rem 0 .25rem;font-weight:600;font-size:.92rem}
input,select,textarea{width:100%;padding:.55rem .7rem;border-radius:8px;border:1px solid #334155;background:#0f172a;color:var(--text)}
button,.btn{display:inline-block;margin:.4rem .35rem .4rem 0;background:var(--accent);color:#fff;border:0;padding:.6rem 1.1rem;border-radius:8px;font-weight:700;cursor:pointer;text-decoration:none;font-size:.92rem}
button.secondary{background:#334155}button.ok{background:var(--ok)}button.warn{background:var(--warn);color:#111}
button:disabled{opacity:.5;cursor:not-allowed}
.progress{height:10px;background:#1e293b;border-radius:6px;overflow:hidden;margin:.6rem 0}
.progress>div{height:100%;background:linear-gradient(90deg,#3b82f6,#22c55e);width:0%;transition:width .35s}
.badge{display:inline-block;padding:.15rem .45rem;border-radius:6px;font-size:.75rem;font-weight:700}
.badge.ok{background:#14532d;color:#86efac}.badge.partial{background:#78350f;color:#fde68a}.badge.fail{background:#7f1d1d;color:#fecaca}
.tabs{display:flex;gap:.4rem;flex-wrap:wrap;margin-bottom:.8rem}
.tab{padding:.4rem .8rem;border-radius:8px;background:#1e293b;cursor:pointer;font-size:.85rem}
.tab.active{background:var(--accent)}
pre,code{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:.82rem}
pre{background:#0a0f1a;border:1px solid var(--border);border-radius:8px;padding:.8rem;overflow:auto;max-height:360px;white-space:pre-wrap}
.stat-row{display:flex;flex-wrap:wrap;gap:.6rem}
.stat{flex:1;min-width:120px;background:#0f172a;border-radius:8px;padding:.6rem;text-align:center}
.stat b{display:block;font-size:1.3rem}
.compare{display:grid;grid-template-columns:1fr 1fr;gap:.6rem}
.compare pre{max-height:280px}
.hidden{display:none}
a{color:#60a5fa}
</style></head><body><div class="wrap">
<h1>Decomrap <span class="muted">Multi-VM Lua / Luau Deobfuscator</span></h1>
<p class="muted">자동 난독화기 감지 · 수동 엔진/버전 선택 · 복원 진행률 · 부분 결과 · 엔진별 통계 · 원본 비교 · 컴파일러 검증 · <a href="/admin">admin</a> · <a href="/vms">/vms</a></p>

<div class="tabs">
  <div class="tab active" data-tab="run">복원 실행</div>
  <div class="tab" data-tab="detect">자동 감지</div>
  <div class="tab" data-tab="stats">엔진 통계</div>
  <div class="tab" data-tab="compare">원본 비교</div>
  <div class="tab" data-tab="compile">컴파일 검증</div>
</div>

<!-- RUN -->
<div id="panel-run" class="card">
  <h2>복원 (Deobfuscate)</h2>
  <div class="grid grid-2">
    <div>
      <label>파일 업로드 (.lua / .txt / .luau)</label>
      <input type="file" id="fileInput" accept=".lua,.txt,.luau,.luac">
      <label>또는 소스 붙여넣기</label>
      <textarea id="sourceText" rows="6" placeholder="보호된 Lua 소스를 붙여넣으세요"></textarea>
    </div>
    <div>
      <label>엔진 선택 (수동 / 자동)</label>
      <select id="engineSelect">
        <option value="auto">자동 감지 (추천)</option>
      </select>
      <label>버전 (엔진별)</label>
      <select id="versionSelect"><option value="*">모든 버전</option></select>
      <label>옵션</label>
      <label style="font-weight:400"><input type="checkbox" id="optPartial" checked> 부분 복원 결과도 다운로드</label>
      <label style="font-weight:400"><input type="checkbox" id="optClassify" checked> 실패 샘플 자동 분류</label>
    </div>
  </div>
  <button id="btnRun">복원 시작</button>
  <button class="secondary" id="btnCancel" disabled>취소</button>
  <div class="progress"><div id="progBar"></div></div>
  <div id="progText" class="muted">대기 중…</div>
  <div id="runResult" class="hidden" style="margin-top:1rem">
    <span id="statusBadge" class="badge"></span>
    <div id="resultMeta" class="muted" style="margin:.4rem 0"></div>
    <div style="margin:.5rem 0">
      <a class="btn ok" id="dlFull" download>전체 결과 다운로드</a>
      <a class="btn secondary" id="dlPartial" download>부분 결과 다운로드</a>
      <button class="secondary" id="btnToCompare">원본 비교로 이동</button>
    </div>
    <pre id="resultPreview"></pre>
  </div>
</div>

<!-- DETECT -->
<div id="panel-detect" class="card hidden">
  <h2>자동 난독화기 / VM 감지</h2>
  <textarea id="detectSource" rows="8" placeholder="감지할 소스 붙여넣기"></textarea>
  <button id="btnDetect">감지 실행</button>
  <div id="detectOut" style="margin-top:1rem"></div>
</div>

<!-- STATS -->
<div id="panel-stats" class="card hidden">
  <h2>엔진별 성공률 통계</h2>
  <p class="muted">서버에 저장된 최근 실행 기록 기반 (DATA_DIR). 실패 샘플은 자동 분류됩니다.</p>
  <div class="stat-row" id="statCards"></div>
  <div style="margin-top:1rem">
    <button id="btnRefreshStats">새로고침</button>
    <button class="secondary" id="btnFailedList">실패한 샘플 목록</button>
  </div>
  <pre id="statsDetail" style="margin-top:.8rem"></pre>
</div>

<!-- COMPARE -->
<div id="panel-compare" class="card hidden">
  <h2>원본 ↔ 복원 결과 비교</h2>
  <div class="compare">
    <div><label>원본</label><pre id="cmpOrig">—</pre></div>
    <div><label>복원</label><pre id="cmpRestored">—</pre></div>
  </div>
  <div id="cmpMeta" class="muted"></div>
</div>

<!-- COMPILE -->
<div id="panel-compile" class="card hidden">
  <h2>실제 Lua 컴파일러 검증</h2>
  <p class="muted">서버의 실제 Lua 런타임으로 파싱합니다(실행 안 함). 런타임이 없을 때만 휴리스틱으로 대체됩니다.</p>
  <textarea id="compileSource" rows="8" placeholder="검증할 Lua 소스"></textarea>
  <button id="btnCompile">검증 실행</button>
  <pre id="compileOut" style="margin-top:.8rem"></pre>
</div>

<script>
(function(){
const engines = [];
let lastOrig='', lastRestored='', lastRid='';
let runAbort = null;
let progressTimer = null;

async function loadVMs(){
  try{
    const r = await fetch('/vms');
    const j = await r.json();
    const sel = document.getElementById('engineSelect');
    (j.profiles||j||[]).forEach(p=>{
      engines.push(p);
      const o=document.createElement('option');
      o.value=p.id;
      o.textContent=p.name + (p.versions? ' ['+p.versions.join(',')+']':'');
      sel.appendChild(o);
    });
  }catch(e){ console.warn('loadVMs', e); }
}
loadVMs();

const engSel = document.getElementById('engineSelect');
if(engSel){
  engSel.addEventListener('change', function(e){
    const id=e.target.value;
    const vs=document.getElementById('versionSelect');
    vs.innerHTML='<option value="*">모든 버전</option>';
    const p=engines.find(function(x){ return x.id===id; });
    if(p && p.versions){
      p.versions.forEach(function(v){
        const o=document.createElement('option');
        o.value=v; o.textContent=v;
        vs.appendChild(o);
      });
    }
  });
}

document.querySelectorAll('.tab').forEach(function(t){
  t.addEventListener('click', function(){
    document.querySelectorAll('.tab').forEach(function(x){ x.classList.remove('active'); });
    t.classList.add('active');
    ['run','detect','stats','compare','compile'].forEach(function(n){
      var el = document.getElementById('panel-'+n);
      if(el) el.classList.toggle('hidden', t.dataset.tab!==n);
    });
  });
});

function setProgress(pct, text){
  var bar = document.getElementById('progBar');
  var txt = document.getElementById('progText');
  if(bar) bar.style.width = (pct||0)+'%';
  if(txt) txt.textContent = text||'';
}

function stopProgress(){
  if(progressTimer){ clearTimeout(progressTimer); progressTimer=null; }
}

async function getSource(){
  var fi = document.getElementById('fileInput');
  if(fi && fi.files && fi.files[0]){
    try { return await fi.files[0].text(); }
    catch(e){ console.warn(e); }
  }
  var ta = document.getElementById('sourceText');
  return (ta && ta.value) || '';
}

function resetRunButtons(running){
  var btn = document.getElementById('btnRun');
  var cancel = document.getElementById('btnCancel');
  if(btn) btn.disabled = !!running;
  if(cancel) cancel.disabled = !running;
}

var btnRun = document.getElementById('btnRun');
if(btnRun){
  btnRun.addEventListener('click', async function(){
    var src;
    try { src = await getSource(); }
    catch(e){ alert('소스를 읽지 못했습니다: '+e); return; }
    if(!src || !String(src).trim()){ alert('소스나 파일을 넣어주세요'); return; }

    lastOrig = src;
    resetRunButtons(true);
    document.getElementById('runResult').classList.add('hidden');
    setProgress(5, '준비 중…');

    var stages = [
      [12,'업로드 및 정규화…'],
      [28,'자동 난독화기 / VM 시그니처 스캔…'],
      [45,'Lua 샌드박스 실행 · loadstring/print/API 덤프…'],
      [62,'레이어 추출 · 복호화 문자열 수집…'],
      [78,'구조 정리 및 멀티 패스…'],
      [86,'VM 구조 분석 및 결과 정리…'],
      [94,'제한 시간 내 구문 검증…']
    ];
    var i=0;
    stopProgress();
    function tick(){
      if(i < stages.length){
        setProgress(stages[i][0], stages[i][1]);
        i++;
        progressTimer = setTimeout(tick, 320 + Math.random()*200);
      }
    }
    tick();

    if(runAbort){ try{ runAbort.abort(); }catch(e){} }
    runAbort = new AbortController();

    var fd = new FormData();
    fd.append('file', new Blob([src], {type:'text/plain;charset=utf-8'}), 'input.lua');
    var eng = (document.getElementById('engineSelect')||{}).value || 'auto';
    var ver = (document.getElementById('versionSelect')||{}).value || '*';
    if(eng && eng !== 'auto') fd.append('engine', eng);
    if(ver && ver !== '*') fd.append('version', ver);

    try{
      var r = await fetch('/run', { method:'POST', body:fd, signal: runAbort.signal });
      stopProgress();
      var rid = r.headers.get('X-Run-Id') || '';
      lastRid = rid;
      var ok = r.headers.get('X-Success') === '1';
      var text = await r.text();
      lastRestored = text;

      if(!r.ok && r.status === 422){
        try{
          var j = JSON.parse(text);
          text = (j.warning||'') + '\\n' + (j.logs||[]).join('\\n') + '\\n' + JSON.stringify(j,null,2);
          lastRestored = text;
        }catch(_e){}
        ok = false;
      }

      setProgress(100, ok ? '복원 성공' : (r.ok ? '부분/미해결 (다운로드 가능)' : '오류 HTTP '+r.status));
      var badge = document.getElementById('statusBadge');
      if(badge){
        badge.className = 'badge ' + (ok ? 'ok' : (text.length > 200 ? 'partial' : 'fail'));
        badge.textContent = ok ? 'COMPLETE' : ((r.headers.get('X-Status')||'').toUpperCase() || 'PARTIAL / UNRESOLVED');
      }
      var meta = document.getElementById('resultMeta');
      if(meta) meta.textContent = 'status='+(r.headers.get('X-Status')||'')+' · run_id='+rid+' · bytes='+text.length+(eng!=='auto'?' · engine='+eng:'')+(ok?'':' · server-side only');
      var prev = document.getElementById('resultPreview');
      if(prev) prev.textContent = text.slice(0,12000) + (text.length>12000 ? '\\n…' : '');

      var blobUrl = URL.createObjectURL(new Blob([text], {type:'text/plain;charset=utf-8'}));
      var a1 = document.getElementById('dlFull');
      if(a1){ a1.href = blobUrl; a1.download = 'deobf_'+(rid||'out')+'.lua'; }
      var a2 = document.getElementById('dlPartial');
      if(a2){ a2.href = blobUrl; a2.download = 'partial_'+(rid||'out')+'.lua'; }

      document.getElementById('runResult').classList.remove('hidden');
    }catch(e){
      stopProgress();
      if(e && e.name === 'AbortError'){
        setProgress(0, '취소됨');
      }else{
        setProgress(0, '오류: '+(e && e.message ? e.message : e));
        console.error(e);
      }
    }finally{
      resetRunButtons(false);
      runAbort = null;
    }
  });
}

var btnCancel = document.getElementById('btnCancel');
if(btnCancel){
  btnCancel.addEventListener('click', function(){
    if(runAbort){
      try{ runAbort.abort(); }catch(e){}
    }
    stopProgress();
    setProgress(0, '취소 요청…');
    resetRunButtons(false);
  });
}

var btnToCompare = document.getElementById('btnToCompare');
if(btnToCompare){
  btnToCompare.addEventListener('click', function(){
    var tab = document.querySelector('.tab[data-tab="compare"]');
    if(tab) tab.click();
    var o = document.getElementById('cmpOrig');
    var r = document.getElementById('cmpRestored');
    var m = document.getElementById('cmpMeta');
    if(o) o.textContent = (lastOrig||'').slice(0,12000);
    if(r) r.textContent = (lastRestored||'').slice(0,12000);
    if(m) m.textContent = 'run_id='+lastRid+' · orig='+(lastOrig||'').length+' · restored='+(lastRestored||'').length;
  });
}

var btnDetect = document.getElementById('btnDetect');
if(btnDetect){
  btnDetect.addEventListener('click', async function(){
    var src = (document.getElementById('detectSource')||{}).value || '';
    if(!src.trim()){ alert('소스 필요'); return; }
    try{
      var r = await fetch('/detect', {
        method:'POST',
        headers:{'Content-Type':'application/json'},
        body: JSON.stringify({source:src})
      });
      var j = await r.json();
      var html = '<div class="stat-row">';
      (j.hits||[]).forEach(function(h){
        html += '<div class="stat"><b>'+h.score+'</b>'+h.name+'<div class="muted">'+((h.versions||[]).join(', '))+'</div></div>';
      });
      html += '</div><pre>'+JSON.stringify(j,null,2)+'</pre>';
      document.getElementById('detectOut').innerHTML = html;
    }catch(e){
      document.getElementById('detectOut').textContent = '오류: '+e;
    }
  });
}

async function refreshStats(){
  try{
    var r = await fetch('/admin/api/runs?limit=200');
    var j = await r.json();
    var runs = j.runs || j || [];
    var by = {};
    runs.forEach(function(run){
      var eng = (run.obfuscator || run.tool_used || 'unknown').split('+')[0] || 'unknown';
      if(!by[eng]) by[eng] = {ok:0, partial:0, fail:0, total:0};
      by[eng].total++;
      if(run.success) by[eng].ok++;
      else if((run.status||'')==='partial') by[eng].partial++;
      else by[eng].fail++;
    });
    var cards = document.getElementById('statCards');
    if(!cards) return;
    cards.innerHTML = '';
    Object.entries(by).sort(function(a,b){ return b[1].total - a[1].total; }).forEach(function(entry){
      var k=entry[0], v=entry[1];
      var rate = v.total ? Math.round(100*v.ok/v.total) : 0;
      cards.innerHTML += '<div class="stat"><b>'+rate+'%</b>'+k+'<div class="muted">'+v.ok+'ok / '+v.partial+'part / '+v.fail+'fail ('+v.total+')</div></div>';
    });
    document.getElementById('statsDetail').textContent = JSON.stringify({total_runs:runs.length, by_engine:by}, null, 2);
  }catch(e){
    var d = document.getElementById('statsDetail');
    if(d) d.textContent = '통계 로드 실패: '+e;
  }
}
var btnRefresh = document.getElementById('btnRefreshStats');
if(btnRefresh) btnRefresh.addEventListener('click', refreshStats);
var statsTab = document.querySelector('.tab[data-tab="stats"]');
if(statsTab) statsTab.addEventListener('click', refreshStats);

var btnFailed = document.getElementById('btnFailedList');
if(btnFailed){
  btnFailed.addEventListener('click', async function(){
    try{
      var r = await fetch('/admin/api/runs?limit=100&failed=1');
      var j = await r.json();
      document.getElementById('statsDetail').textContent = JSON.stringify(j, null, 2);
    }catch(e){
      document.getElementById('statsDetail').textContent = '오류: '+e;
    }
  });
}

var btnCompile = document.getElementById('btnCompile');
if(btnCompile){
  btnCompile.addEventListener('click', async function(){
    var src = (document.getElementById('compileSource')||{}).value || '';
    var fd = new FormData();
    fd.append('source', src);
    try{
      var r = await fetch('/compile_text', {method:'POST', body:fd});
      var j = await r.json();
      document.getElementById('compileOut').textContent = JSON.stringify(j, null, 2);
    }catch(e){
      document.getElementById('compileOut').textContent = '오류: '+e;
    }
  });
}
})();
</script>
</div></body></html>
"""

@app.get("/", response_class=HTMLResponse)
def index():
    return INDEX


@app.get("/health")
def health():
    p = probe()
    return {
        "ok": True,
        "version": "3.1.0",
        "lua_runtime": p,
        "vm_profiles": len(VM_PROFILES),
        "roblox_env": True,
        "server_side_only": True,
    }


@app.post("/run")
async def run(
    file: UploadFile = File(...),
    engine: Optional[str] = Form(None),
    version: Optional[str] = Form(None),
):
    raw = await file.read()
    max_bytes = int(os.environ.get("MAX_UPLOAD_BYTES", str(2 * 1024 * 1024)))
    if len(raw) > max_bytes:
        raise HTTPException(413, f"파일이 너무 큽니다. 최대 {max_bytes} bytes")
    if raw.startswith(b"\xef\xbb\xbf"):
        raw = raw[3:]
    source = raw.decode("latin-1")  # bytes-as-str: 어떤 바이트도 손실 없이 Lua 로 전달
    if len(source.strip()) < 2:
        raise HTTPException(400, "빈 파일")

    forced_hits: list[dict] = []
    if engine and engine.strip() and engine != "auto":
        hits = detect_all_vms(source)
        forced = [h for h in hits if h["id"] == engine]
        if not forced:
            for p in VM_PROFILES:
                if p["id"] == engine:
                    forced = [{
                        "id": p["id"], "name": p["name"], "versions": p.get("versions") or [],
                        "score": 99, "matched": ["manual"], "vm_hints": p.get("vm_hints") or [],
                        "refs": p.get("refs") or [],
                    }]
                    break
        forced_hits = forced

    result = await run_in_threadpool(recover, source, forced_hits or None)
    if forced_hits:
        result["forced_engine"] = engine
        result["forced_version"] = version
        result["tool_used"] += f"|forced:{engine}" + (f":{version}" if version else "")

    rid = save_run(file.filename or "script.lua", result, source)

    if result.get("source"):
        body = f"-- run_id: {rid}\n-- tool: {result.get('tool_used')}\n"
        if result.get("warning"):
            body += "-- " + str(result["warning"]).replace("\n", "\n-- ") + "\n"
        body += "\n" + result["source"]
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": 'attachment; filename="deobf_out.lua"',
                "X-Run-Id": rid,
                "X-Success": "1" if result.get("success") else "0",
                "X-Status": result.get("status") or "",
            },
        )

    return JSONResponse(
        {
            "success": False,
            "run_id": rid,
            "version": result.get("version"),
            "obfuscator": result.get("obfuscator"),
            "warning": result.get("warning"),
            "logs": [
                f"[{x.get('stage')}] {'OK' if x.get('ok') else 'FAIL'} {x.get('name')}: {x.get('message')} {x.get('detail') or ''}"
                for x in result.get("logs") or []
            ],
            "admin": f"/admin/run/{rid}",
            "dump_string_count": (result.get("dump") or {}).get("string_count"),
        },
        status_code=422,
    )


@app.post("/compile")
async def compile_file(file: UploadFile = File(...)):
    raw = await file.read()
    return await run_in_threadpool(compile_check_lua, raw.decode("latin-1"))


@app.post("/compile_text")
async def compile_text(source: str = Form("")):
    return await run_in_threadpool(compile_check_lua, source.encode("utf-8").decode("latin-1"))


@app.get("/admin", response_class=HTMLResponse)
def admin(token: Optional[str] = Query(None)):
    _check_admin(token)
    q = f"?token={token}" if token else ""
    rows = []
    with _LOCK:
        ids = list(_ORDER[:40])
        items = [_RUNS[i] for i in ids if i in _RUNS]
    for r in items:
        st = "OK" if r.get("success") else "FAIL"
        rows.append(
            f"<tr><td>{time.strftime('%m-%d %H:%M', time.localtime(r['created_at']))}</td>"
            f"<td>{r.get('filename')}</td><td>{r.get('obfuscator')} {r.get('version') or ''}</td>"
            f"<td>{st}</td><td><a href='/admin/run/{r['id']}{q}'>상세</a></td></tr>"
        )
    html = f"""<!DOCTYPE html><html lang=ko><head><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1">
<title>Admin</title>
<style>body{{font-family:system-ui;background:#0f1419;color:#e7ecf3;margin:1rem}}
a{{color:#60a5fa}} table{{width:100%;border-collapse:collapse}} td,th{{border-bottom:1px solid #333;padding:.4rem;text-align:left}}</style>
</head><body>
<a href="/">메인</a>
<h1>Admin</h1>
<table><tr><th>시간</th><th>파일</th><th>분석</th><th>결과</th><th></th></tr>
{''.join(rows) or '<tr><td colspan=5>기록 없음</td></tr>'}
</table></body></html>"""
    return HTMLResponse(html)


@app.get("/admin/run/{rid}", response_class=HTMLResponse)
def admin_run(rid: str, token: Optional[str] = Query(None)):
    _check_admin(token)
    with _LOCK:
        rec = _RUNS.get(rid)
    if not rec:
        raise HTTPException(404, "not found")
    q = f"?token={token}" if token else ""
    logs = ""
    for s in rec.get("logs") or []:
        logs += f"<div>[{s.get('stage')}] {'OK' if s.get('ok') else 'FAIL'} <b>{s.get('name')}</b>: {s.get('message')}<pre style='white-space:pre-wrap;background:#111;padding:.5rem'>{(s.get('detail') or '')[:2000]}</pre></div>"
    dump = rec.get("dump") or {}
    strs = "\n".join((dump.get("decrypted_strings") or dump.get("decoded_string_char") or [])[:60] + (dump.get("strings") or [])[:40])
    prints = "\n".join(dump.get("prints") or [])
    import html as _h
    strs, prints = _h.escape(strs), _h.escape(prints)
    html = f"""<!DOCTYPE html><html lang=ko><head><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1">
<title>Run {rid}</title>
<style>body{{font-family:system-ui;background:#0f1419;color:#e7ecf3;margin:1rem;max-width:900px}}
a{{color:#60a5fa}} pre{{background:#111;padding:.7rem;overflow:auto;max-height:280px}}
button{{background:#f59e0b;border:0;padding:.5rem 1rem;border-radius:8px;font-weight:700}}
textarea{{width:100%;min-height:70px;background:#0f172a;color:#e7ecf3;border:1px solid #334155}}</style>
</head><body>
<a href="/admin{q}">← 목록</a>
<h2>{rec.get('filename')}</h2>
<p>{rec.get('obfuscator')} {rec.get('version')} · {rec.get('tool_used')}</p>
<p style="color:#fca5a5">{rec.get('warning') or ''}</p>
<h3>로그</h3>{logs}
<h3>실행 출력 (print)</h3><pre>{prints or '(없음)'}</pre>
<h3>복호화/덤프 문자열</h3><pre>{strs or '(없음)'}</pre>
<h3>소스 미리보기</h3><pre>{(rec.get('source_preview') or '')[:4000]}</pre>
</body></html>"""
    return HTMLResponse(html)


@app.get("/admin/api/runs")
def api_runs(token: Optional[str] = Query(None)):
    _check_admin(token)
    with _LOCK:
        return [
            {
                "id": _RUNS[i]["id"],
                "filename": _RUNS[i].get("filename"),
                "success": _RUNS[i].get("success"),
                "status": _RUNS[i].get("status"),
                "obfuscator": _RUNS[i].get("obfuscator"),
                "version": _RUNS[i].get("version"),
            }
            for i in _ORDER[:50]
            if i in _RUNS
        ]



@app.get("/vms")
def list_vms():
    save_vm_profiles_to_disk()
    return {
        "count": len(VM_PROFILES),
        "profiles": [
            {
                "id": p["id"],
                "name": p["name"],
                "versions": p["versions"],
                "refs": p["refs"],
                "vm_hints": p["vm_hints"],
            }
            for p in VM_PROFILES
        ],
        "stored_at": str(DATA_DIR / "vm_profiles.json"),
    }


@app.post("/detect")
async def detect_only(request: Request):
    content_type = request.headers.get("content-type", "")
    src = ""
    if "application/json" in content_type:
        body = await request.json()
        src = body.get("source") or ""
    elif "multipart" in content_type:
        form = await request.form()
        f = form.get("file")
        if f:
            raw = await f.read()
            try:
                src = raw.decode("utf-8")
            except Exception:
                src = raw.decode("latin-1", errors="replace")
        else:
            src = form.get("source") or ""
    else:
        src = (await request.body()).decode("utf-8", errors="replace")
    if not src.strip():
        raise HTTPException(400, "empty source")
    hits = detect_all_vms(src)
    try:
        analysis = analyze_code(src)
        return {
            "hits": hits,
            "obfuscator": getattr(analysis, "obfuscator", None),
            "version": getattr(analysis, "version", None),
            "confidence": getattr(analysis, "confidence", None),
            "features": getattr(analysis, "features", None),
            "notes": getattr(analysis, "notes", None),
        }
    except Exception:
        return {"hits": hits, "count": len(hits)}



if __name__ == "__main__":
    import uvicorn
    uvicorn.run("main:app", host="0.0.0.0", port=int(os.environ.get("PORT", 8000)), reload=True)
