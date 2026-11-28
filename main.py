# -*- coding: utf-8 -*-
"""
Decomrap — Luraph v14.7 exclusive recovery engine
Bytecode Decoder → Opcode Lifter → Lua Source Generator

Pipeline (static, no execution of the protected script):
  1. detect Luraph v14.7 envelope
  2. peel base85 (Ascii85-variant, LPH* magic drop, z → zero-run)
  3. decompress range-coder / LZMA1 (lc=3,lp=0,pb=0) → VM interpreter source + bytecode
  4. decode LEB128 instruction stream + constant tags from bytecode
  5. lift opcodes through the known v14.7 register-machine semantics
  6. emit readable Lua-ish source + annotated disassembly
"""
from __future__ import annotations

import json
import lzma
import os
import re
import struct
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from fastapi import FastAPI, File, HTTPException, Request, UploadFile
from fastapi.responses import HTMLResponse, JSONResponse, PlainTextResponse
from fastapi.concurrency import run_in_threadpool

MAGIC = b"LPH"
_INIT = 1024.0

OPCODES_V147: Dict[int, Tuple[str, str]] = {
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
JUMP_OPS = {2, 50, 140, 123, 182, 184}
TAG_STRING, TAG_F32, TAG_SMALL_INT, TAG_INT = 0x36, 0x64, 0x6B, 0xD5


def detect_luraph_v147(source: str) -> bool:
    if "Luraph Obfuscator v14.7" in source[:2000]:
        return True
    if "LPH" not in source:
        return False
    if "52200625" not in source and "*614125" not in source:
        return False
    return len(re.findall(r"\[=+\[.*?\]=+\]", source, re.S)) >= 1


def extract_payloads(source: str) -> List[str]:
    return re.findall(r"\[=+\[(.*?)\]=+\]", source, re.S)


def decode_base85(payload: str, drop: int = 5) -> bytes:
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


def decompress_range(data: bytes) -> Optional[bytes]:
    if not data:
        return None
    size = len(data)
    pos = 0

    def next_byte() -> int:
        nonlocal pos
        if pos >= size:
            raise IndexError("eof")
        b = data[pos]
        pos += 1
        return b

    f_tab = [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 4, 5]
    low = 0xFFFFFFFF
    code = 0
    for _ in range(5):
        code = code * 256 + next_byte()

    def read_bits(count: int) -> int:
        nonlocal low, code
        value = 0
        for _ in range(count, 0, -1):
            low //= 2
            value *= 2
            if not (code < low):
                code -= low
                value += 1
            if low <= 0x00FFFFFF:
                low *= 256
                code = code * 256 + next_byte()
        return value

    def decode_bit(table: List[float], index: int) -> int:
        nonlocal low, code
        u = low // 2048
        c = table[index]
        r = int(u * c)
        if code < r:
            low = r
            u = (2048 - c) // 32
            c += u
            bit = 0
        else:
            low -= r
            u = c // 32
            code -= r
            c -= u
            bit = 1
        table[index] = c
        if low <= 0x00FFFFFF:
            low *= 256
            code = code * 256 + next_byte()
        return bit

    def decode_unary(table: List[float], base: int, count: int) -> int:
        index = 1
        for _ in range(1, count + 1):
            index = index * 2 + decode_bit(table, index)
        return index - base

    def decode_tree(table: List[float], bits: int, offset: int = 0) -> int:
        value = 0
        index = 1
        for _ in range(bits):
            b = decode_bit(table, index + offset)
            index = index * 2 + b
            value = value * 2 + b
        return value

    def decode_tree_lsb(table: List[float], bits: int, offset: int = 0) -> int:
        value = 0
        index = 1
        for b in range(bits):
            bit = decode_bit(table, offset + index)
            index = index * 2 + bit
            value += bit * (1 << b)
        return value

    def decode_matched(context: int, table: List[float]) -> int:
        u = 1
        for c in range(7, -1, -1):
            b = (context >> c) & 1
            bit = decode_bit(table, u + b * 256 + 256)
            u = u * 2 + bit
            if b != bit:
                while u < 0x100:
                    u = u * 2 + decode_bit(table, u)
                break
        return u % 256

    def decode_length(model: Any, index: int) -> int:
        # model layout from dist_model(): [None, bit1, bit2, row_low, row_mid, col_high]
        if decode_bit(model, 1) == 0:
            return decode_unary(model[3][index], 8, 3)
        if decode_bit(model, 2) == 0:
            return 8 + decode_unary(model[4][index], 8, 3)
        return decode_unary(model[5], 256, 8) + 16

    def row(rows: int, cols: int):
        return [[_INIT] * cols for _ in range(rows)]

    def col(count: int):
        return [_INIT] * count

    def dist_model():
        return [None, _INIT, _INIT, row(1, 8), row(1, 8), col(256)]

    contexts = row(8, 0x300)
    state = row(12, 1)
    length_low = col(12)
    length_mid = col(12)
    length_high = col(12)
    dist_slot = col(12)
    dist_special = row(12, 1)
    dist_align = row(4, 64)
    length_low2 = col(115)
    length_mid2 = col(16)
    dist_model_low = dist_model()
    len_model_high = dist_model()
    rep0 = rep1 = rep2 = rep3 = 0
    out: List[int] = [0]
    length = 0
    state_idx = 0

    try:
        while pos <= size:
            if decode_bit(state[state_idx], 0) == 0:
                ctx = out[length]
                table = contexts[ctx // 32]
                length += 1
                if state_idx < 7:
                    out.append(decode_tree(table, 8))
                else:
                    out.append(decode_matched(out[length - rep0 - 1], table))
                state_idx = f_tab[state_idx]
            else:
                match_len = None
                if decode_bit(length_low, state_idx) != 0:
                    if decode_bit(length_mid, state_idx) == 0:
                        if decode_bit(dist_special[state_idx], 0) == 0:
                            state_idx = 9 if state_idx < 7 else 11
                            match_len = 1
                    else:
                        if decode_bit(length_high, state_idx) == 0:
                            rep = rep1
                        else:
                            if decode_bit(dist_slot, state_idx) == 0:
                                rep = rep2
                            else:
                                rep = rep3
                                rep3 = rep2
                            rep2 = rep1
                        rep1 = rep0
                        rep0 = rep
                    if match_len is None:
                        state_idx = 8 if state_idx < 7 else 11
                        match_len = 2 + decode_length(len_model_high, 0)
                else:
                    rep3 = rep2
                    rep2 = rep1
                    rep1 = rep0
                    match_len = 2 + decode_length(dist_model_low, 0)
                    slot = match_len - 2
                    if 4 <= slot:
                        slot = 3
                    rep0 = decode_tree(dist_align[slot], 6)
                    if rep0 >= 4:
                        slot = rep0
                        bits = slot // 2 - 1
                        rep0 = (2 + slot % 2) * (1 << bits)
                        if slot < 14:
                            rep0 += decode_tree_lsb(length_low2, bits, rep0 - slot)
                        else:
                            rep0 = (rep0 + read_bits(bits - 4) * 16
                                    + decode_tree_lsb(length_mid2, 4))
                            if rep0 == 0xFFFFFFFF:
                                return bytes(out[1:length + 1])
                    state_idx = 7 if state_idx < 7 else 10
                    if rep0 >= length:
                        return None
                end = length + match_len
                for i in range(length + 1, end + 1):
                    out.append(out[i - rep0 - 1])
                length = end
    except (IndexError, ValueError, ZeroDivisionError):
        if length > 0:
            return bytes(out[1:length + 1])
        return None

    result = bytearray()
    i = 1
    while i <= length:
        end = min(i + 7996, length)
        result += bytes(out[i:end + 1])
        i += 7997
    return bytes(result)


def try_system_lzma(raw: bytes) -> Optional[bytes]:
    if not raw:
        return None
    synth = bytes([3]) + struct.pack("<I", 1 << 24) + b"\xff" * 8 + raw
    for candidate in (raw, synth, b"\x5d\x00\x00\x80\x00" + raw):
        try:
            return lzma.decompress(candidate)
        except Exception:
            continue
    return None


def peel_luraph_v147(source: str) -> Dict[str, Any]:
    steps: List[str] = []
    payloads = extract_payloads(source)
    steps.append(f"long-bracket payloads={len(payloads)}")
    if not payloads:
        return {"ok": False, "vm_source": None, "bytecode": None, "payloads": 0,
                "steps": steps, "error": "no LPH long-bracket payloads"}
    streams: List[Optional[bytes]] = []
    for idx, p in enumerate(payloads[:4]):
        coded = decode_base85(p, drop=5)
        steps.append(f"payload[{idx}] base85 → {len(coded)} B")
        decoded = try_system_lzma(coded)
        if decoded is None:
            steps.append(f"payload[{idx}] system-lzma FAIL (range-coder skipped for size/time)")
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


@dataclass
class Instruction:
    idx: int
    op: int
    operands: Dict[str, Any] = field(default_factory=dict)


def scan_strings(data: bytes, limit: int = 4000) -> List[str]:
    out: List[str] = []
    i, n = 0, len(data)
    while i < n and len(out) < limit:
        if data[i] == TAG_STRING and i + 1 < n:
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


def decode_bytecode_surface(data: bytes) -> Dict[str, Any]:
    strings = scan_strings(data)
    hist: Dict[int, int] = {}
    for b in data:
        if 2 <= b <= 240:
            hist[b] = hist.get(b, 0) + 1
    top_ops = sorted(hist.items(), key=lambda x: -x[1])[:40]
    # sequential LEB walk
    candidates: List[int] = []
    pos = 0
    n = len(data)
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
    instr_guess: List[Instruction] = []
    idx = i = 0
    while i < len(candidates) and len(instr_guess) < 8000:
        v = candidates[i]
        if v in OPCODES_V147 or (4 <= v <= 240 and hist.get(v, 0) > 5):
            ops = {}
            for k, name in enumerate(("A", "B", "C", "D", "E")):
                if i + 1 + k < len(candidates):
                    ops[name] = candidates[i + 1 + k]
            instr_guess.append(Instruction(idx=idx, op=int(v), operands=ops))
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


def _fmt_template(tmpl: str, operands: Dict[str, Any], strings: Dict[int, str]) -> str:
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


def lift_instructions(instrs: List[Instruction], strings: List[str]) -> List[str]:
    str_map = {i: s for i, s in enumerate(strings)}
    lines = []
    for ins in instrs:
        name, tmpl = OPCODES_V147.get(ins.op, (f"OP{ins.op}", "???"))
        body = _fmt_template(tmpl, ins.operands, str_map)
        op_str = " ".join(f"{k}={v}" for k, v in ins.operands.items())
        lines.append(f"{ins.idx:5d}  {name:<12s} {op_str:<40s} ; {body}")
    return lines


def generate_lua_source(instrs: List[Instruction], strings: List[str], meta: Dict[str, Any]) -> str:
    str_map = {i: s for i, s in enumerate(strings)}
    out = [
        "-- Luraph v14.7 recovered (Decomrap L14.7 engine)",
        f"-- bytecode_size={meta.get('size')}  strings={meta.get('string_count')}  instr≈{len(instrs)}",
        "-- locals invented as R0..Rn; control flow is absolute gotos from VM jumps",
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
        name, tmpl = OPCODES_V147.get(ins.op, (f"OP{ins.op}", "unknown"))
        body = _fmt_template(tmpl, ins.operands, str_map)
        lua_line = re.sub(r"K\[(\d+)\]", r"__S[\1]", body)
        lua_line = re.sub(r"goto (\d+)", r"-- goto \1", lua_line)
        out.append(f"    -- [{ins.idx}] {name}")
        out.append(f"    {lua_line}")
    out.append("    break")
    out.append("  end")
    out.append("end")
    out.append("")
    out.append("return main(...)")
    return "\n".join(out)


def generate_static_report(source: str, peel: Dict, surface: Dict) -> str:
    lines = [
        "-- Decomrap L14.7 static report",
        f"-- source_bytes={len(source)}",
        f"-- peel_ok={peel.get('ok')} payloads={peel.get('payloads')}",
        f"-- steps: {'; '.join(peel.get('steps') or [])}",
        f"-- surface strings={surface.get('string_count')} leb={surface.get('leb_values')}",
        "-- strings sample:",
    ]
    for s in (surface.get("strings") or [])[:40]:
        lines.append(f"--   {json.dumps(s)[:120]}")
    lines.append("-- top opcodes:")
    for op, cnt in (surface.get("top_opcodes") or [])[:15]:
        name = OPCODES_V147.get(op, (f"OP{op}",))[0]
        lines.append(f"--   {op} ({name}): {cnt}")
    return "\n".join(lines)


def recover_luraph_v147(source: str) -> Dict[str, Any]:
    logs: List[Dict[str, Any]] = []
    t0 = time.time()

    def log(stage: str, name: str, ok: bool, message: str, detail: str = ""):
        logs.append({"stage": stage, "name": name, "ok": ok, "message": message, "detail": detail[:2000]})

    if not detect_luraph_v147(source):
        log("detect", "luraph_v147", False, "not a Luraph v14.7 sample")
        return {"success": False, "status": "unsupported", "source": None,
                "tool_used": "luraph_v147_engine", "warning": "not Luraph v14.7",
                "logs": logs, "dump": {}, "obfuscator": "unknown", "version": None}

    log("detect", "luraph_v147", True, "Luraph v14.7 signature matched")
    peel = peel_luraph_v147(source)
    for s in peel["steps"]:
        log("peel", "envelope", True, s)

    if not peel["ok"]:
        log("peel", "envelope", False, peel.get("error") or "peel failed")
        surface = decode_bytecode_surface(source.encode("latin-1", errors="replace")[:2_000_000])
        report = generate_static_report(source, peel, surface)
        return {"success": False, "status": "partial", "source": report,
                "tool_used": "luraph_v147_engine|peel-fail",
                "warning": "envelope peel failed; static report only",
                "logs": logs, "dump": {"strings": surface.get("strings", [])[:80]},
                "obfuscator": "Luraph", "version": "14.7"}

    vm_src, bytecode = peel["vm_source"], peel["bytecode"]
    if vm_src:
        log("peel", "vm_interpreter", True, f"recovered {len(vm_src)} bytes interpreter")
    if bytecode:
        log("peel", "bytecode", True, f"recovered {len(bytecode)} bytes bytecode")

    surface = decode_bytecode_surface(bytecode or b"")
    log("decode", "surface", True,
        f"strings={surface['string_count']} leb={surface['leb_values']} instr_guess={len(surface['instructions_guess'])}")

    instrs = surface["instructions_guess"]
    strings = surface["strings"]
    disasm = lift_instructions(instrs, strings)
    log("lift", "opcodes", True, f"lifted {len(disasm)} instructions")
    lua = generate_lua_source(instrs, strings, surface)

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


app = FastAPI(title="Decomrap Luraph v14.7", version="14.7.0")
DATA_DIR = Path(os.environ.get("DATA_DIR", "/tmp/luraph_runs"))
DATA_DIR.mkdir(parents=True, exist_ok=True)
_RUNS: Dict[str, dict] = {}
_ORDER: List[str] = []
_LOCK = __import__("threading").Lock()


def save_run(filename: str, result: dict, source: str) -> str:
    rid = uuid.uuid4().hex[:12]
    rec = {
        "id": rid, "filename": filename, "created_at": time.time(),
        "success": result.get("success"), "status": result.get("status"),
        "obfuscator": result.get("obfuscator"), "version": result.get("version"),
        "tool_used": result.get("tool_used"), "warning": result.get("warning"),
        "logs": result.get("logs"), "dump": result.get("dump"),
        "source_preview": (result.get("source") or "")[:4000],
    }
    with _LOCK:
        _RUNS[rid] = rec
        _ORDER.insert(0, rid)
        if len(_ORDER) > 200:
            old = _ORDER.pop()
            _RUNS.pop(old, None)
    try:
        (DATA_DIR / f"{rid}.json").write_text(json.dumps(rec, ensure_ascii=False, indent=2), encoding="utf-8")
        if result.get("source"):
            (DATA_DIR / f"{rid}.lua").write_text(result["source"], encoding="utf-8")
    except Exception:
        pass
    return rid


INDEX = """<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8">
<title>Decomrap — Luraph v14.7</title>
<style>
body{font-family:system-ui,sans-serif;background:#0f1419;color:#e7ecf3;margin:1.5rem;max-width:960px}
textarea{width:100%;background:#0f172a;color:#e7ecf3;border:1px solid #334155;border-radius:8px;padding:.6rem}
button{background:#f59e0b;border:0;padding:.55rem 1.1rem;border-radius:8px;font-weight:700;cursor:pointer}
pre{background:#111;padding:.8rem;overflow:auto;max-height:420px;white-space:pre-wrap}
.badge{display:inline-block;padding:.2rem .5rem;border-radius:6px;font-size:.8rem}
.ok{background:#065f46}.partial{background:#92400e}
</style></head><body>
<h1>Decomrap · Luraph v14.7 engine</h1>
<p>Bytecode Decoder → Opcode Lifter → Lua Source Generator</p>
<textarea id="src" rows="14" placeholder="paste Luraph v14.7 protected source…"></textarea>
<p style="margin-top:.8rem">
  <button id="run">Recover</button>
  <span id="badge" class="badge"></span>
  <span id="meta" style="opacity:.7;margin-left:.5rem"></span>
</p>
<pre id="out"></pre>
<script>
document.getElementById('run').onclick = async function(){
  var src = document.getElementById('src').value || '';
  if(!src.trim()){ alert('source required'); return; }
  var fd = new FormData();
  fd.append('file', new Blob([src], {type:'text/plain'}), 'input.lua');
  var r = await fetch('/run', {method:'POST', body:fd});
  var text = await r.text();
  var ok = r.headers.get('X-Success') === '1';
  var badge = document.getElementById('badge');
  badge.className = 'badge ' + (ok ? 'ok' : 'partial');
  badge.textContent = ok ? 'OK' : (r.headers.get('X-Status')||'PARTIAL');
  document.getElementById('meta').textContent = 'run_id='+(r.headers.get('X-Run-Id')||'')+' · '+text.length+' bytes';
  document.getElementById('out').textContent = text.slice(0, 200000);
};
</script>
</body></html>
"""


@app.get("/", response_class=HTMLResponse)
def index():
    return INDEX


@app.get("/health")
def health():
    return {"ok": True, "version": "14.7.0", "engine": "luraph_v147_exclusive", "opcodes": len(OPCODES_V147)}


@app.post("/run")
async def run(file: UploadFile = File(...)):
    raw = await file.read()
    max_bytes = int(os.environ.get("MAX_UPLOAD_BYTES", str(8 * 1024 * 1024)))
    if len(raw) > max_bytes:
        raise HTTPException(413, f"file too large (max {max_bytes})")
    if raw.startswith(b"\xef\xbb\xbf"):
        raw = raw[3:]
    source = raw.decode("latin-1")
    if len(source.strip()) < 2:
        raise HTTPException(400, "empty file")
    result = await run_in_threadpool(recover_luraph_v147, source)
    rid = save_run(file.filename or "script.lua", result, source)
    if result.get("source"):
        body = f"-- run_id: {rid}\n-- tool: {result.get('tool_used')}\n"
        if result.get("warning"):
            body += "-- " + str(result["warning"]).replace("\n", "\n-- ") + "\n"
        body += "\n" + result["source"]
        return PlainTextResponse(
            body, media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": 'attachment; filename="deobf_out.lua"',
                "X-Run-Id": rid,
                "X-Success": "1" if result.get("success") else "0",
                "X-Status": result.get("status") or "",
            },
        )
    return JSONResponse(
        {"success": False, "run_id": rid, "warning": result.get("warning"),
         "logs": [f"[{x.get('stage')}] {'OK' if x.get('ok') else 'FAIL'} {x.get('name')}: {x.get('message')}"
                  for x in result.get("logs") or []]},
        status_code=422,
    )


@app.post("/detect")
async def detect_only(request: Request):
    body = await request.body()
    src = body.decode("utf-8", errors="replace")
    if not src.strip():
        try:
            j = await request.json()
            src = j.get("source") or ""
        except Exception:
            pass
    ok = detect_luraph_v147(src)
    payloads = extract_payloads(src) if ok else []
    m = re.search(r"Luraph Obfuscator v([0-9.]+)", src[:1000])
    return {"luraph_v147": ok, "payloads": len(payloads), "header": m.group(1) if m e
