# -*- coding: utf-8 -*-
"""
Luraph / Lua Deobfuscator Pro — single file for Render
자체 엔진 + Gemini 보완 + 컴파일 + 덤프/안티탬퍼 우회 시도

Env:
  GEMINI_API_KEY or GOOGLE_API_KEY
  GEMINI_MODEL (default gemini-2.0-flash)
  ADMIN_TOKEN
  DATA_DIR (default /tmp/luraph_runs)
"""
from __future__ import annotations

import ast
import base64
import hashlib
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
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from fastapi import FastAPI, File, Form, HTTPException, Query, UploadFile, Request
from fastapi.responses import HTMLResponse, JSONResponse, PlainTextResponse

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
        "versions": ["14.7", "14.8", "14.9", "15.x", "15.1"],
        "refs": [
            "https://github.com/caomod2077/Deobfuscator-Luraph-V15",
            "https://github.com/KryptIT/luraph-v15-v14.x-deobfuscator",
            "https://github.com/ServerDeadd/Luraph-v15.1-Deobfuscator",
            "https://github.com/coazy/luraph-v14.7-unwrap",
            "https://github.com/4fundsagent-source/luraph-deobfuscator",
            "https://github.com/mehCake/luraph-deobfuscator-py",
            "https://github.com/Nik4oo/LuraphDeobfuscator",
            "https://github.com/terrorlua/obfuscator-samples",
        ],
        "patterns": [
            r"Luraph Obfuscator v\d+",
            r"\[=*\[LPH[!%#$&]?",
            r"LPH_CRASH\s*\(",
            r"LPH_ENCSTR|LPH_ENCFUNC|LPH_NO_VIRTUALIZE|LPH_ATTRIBUTES",
            r"--\s*Luraph\s+Obfuscator",
        ],
        "vm_hints": ["base85+raw LZMA1 envelope", "custom register VM", "setmetatable dispatch", "SoA prototype"],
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
]



def detect_all_vms(source: str) -> list[dict]:
    """여러 난독화기/VM 동시 매칭 (하나만 고르지 않음)"""
    head = source[:8000]
    body = source[:250000]
    hits = []
    for prof in VM_PROFILES:
        score = 0
        matched = []
        for pat in prof["patterns"]:
            if re.search(pat, body if "LPH" in pat or "while" in pat else head, re.I):
                score += prof["weight"]
                matched.append(pat[:40])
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

    # 공통 안티탬퍼
    out, at_logs = neutralize_anti_tamper(out)
    steps.extend(at_logs)

    # Roblox 환경 적용 (덤프 안정화)
    out, rbx_notes = apply_roblox_env_notes(out, dump_extra)
    steps.extend(rbx_notes)

    ids = {h["id"] for h in hits}

    if "luraph" in ids:
        peeled = peel_lph(out)
        if peeled:
            out = max(peeled, key=len)
            steps.append(f"luraph peel chunks={len(peeled)}")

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

    lph_recovered = bool("luraph" in ids and peel_lph(source))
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



def ascii85_decode(data: str) -> bytes:
    data = re.sub(r"\s+", "", data)
    data = re.sub(r"^LPH[!%#$&]?", "", data)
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
            chunk = chunk + "u" * (5 - len(chunk))
        try:
            value = 0
            for c in chunk:
                value = value * 85 + (ord(c) - 33)
            out.extend([(value >> 24) & 255, (value >> 16) & 255, (value >> 8) & 255, value & 255])
        except Exception:
            break
    return bytes(out)


def try_lzma(raw: bytes) -> Optional[bytes]:
    for c in (raw, b"\x5d\x00\x00\x00\x04" + raw, b"\x5d\x00\x00\x01\x00" + raw):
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


def peel_lph(source: str) -> list[str]:
    """Extract and decode LPH payloads to lua/text when possible"""
    recovered = []
    for m in re.finditer(r"\[(=*)\[(LPH[!%#$&]?[\s\S]*?)\]\1\]", source):
        body = m.group(2)
        if len(body) < 40:
            continue
        try:
            decoded = ascii85_decode(body)
            dec = try_lzma(decoded)
            blob = dec or decoded
            for enc in ("utf-8", "latin-1"):
                try:
                    text = blob.decode(enc)
                    if sum(k in text for k in ("function", "local", "return", "end")) >= 2:
                        recovered.append(text)
                    break
                except Exception:
                    continue
        except Exception:
            continue
    return recovered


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
        if any(h["id"] == "luraph" for h in hits):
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

def compile_check_lua(source: str) -> dict:
    """
    Pure-Python approximate checker:
    - balance of keywords end/function/if/do
    - bracket balance
    - strips strings/comments roughly
    """
    errors = []
    warnings = []
    # strip comments/strings roughly
    s = re.sub(r"--\[\[[\s\S]*?\]\]", "", source)
    s = re.sub(r"--[^\n]*", "", s)
    s = re.sub(r"\[(=*)\[[\s\S]*?\]\1\]", '""', s)
    s = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
    s = re.sub(r"'(?:\\.|[^'\\])*'", "''", s)

    for name, left, right in [
        ("()", s.count("("), s.count(")")),
        ("{}", s.count("{"), s.count("}")),
        ("[]", s.count("["), s.count("]")),
    ]:
        if left != right:
            errors.append(f" unbalanced {name}: {left} vs {right}")

    # keyword balance heuristic
    opens = len(re.findall(r"\b(function|if|for|while|repeat)\b", s))
    ends = len(re.findall(r"\bend\b", s))
    if abs(opens - ends) > 2:
        warnings.append(f"keyword open≈{opens} end≈{ends} (heuristic)")

    # empty?
    if len(source.strip()) < 1:
        errors.append("empty source")

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "warnings": warnings,
        "bytes": len(source.encode("utf-8")),
        "lines": source.count("\n") + 1,
        "note": "괄호/문자열 기반 정적 검사이며 실제 Lua/Luau 컴파일러 검증은 아닙니다.",
    }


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
# 6) Gemini fix
# ─────────────────────────────────────────────

def gemini_fix(prompt_context: str) -> dict:
    key = (
        os.environ.get("GEMINI_API_KEY")
        or os.environ.get("GOOGLE_API_KEY")
        or os.environ.get("GOOGLE_GEMINI_API_KEY")
        or ""
    ).strip()
    if not key:
        raise RuntimeError("GEMINI_API_KEY (또는 GOOGLE_API_KEY) 환경변수가 없습니다.")

    model = os.environ.get("GEMINI_MODEL", "gemini-2.0-flash").strip() or "gemini-2.0-flash"
    system = (
        "You are a Lua/Luau deobfuscation expert for Luraph and generic obfuscators. "
        "Return JSON only: diagnosis, actions, success_likely, fixed_source, warning. "
        "Prefer readable Lua with print/functions restored when possible."
    )
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={key}"
    body = {
        "system_instruction": {"parts": [{"text": system}]},
        "contents": [{"role": "user", "parts": [{"text": prompt_context}]}],
        "generationConfig": {"temperature": 0.2, "responseMimeType": "application/json"},
    }
    req = urllib.request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"Gemini HTTP {e.code}: {e.read().decode('utf-8','replace')[:1200]}") from e

    parsed = json.loads(raw)
    text = parsed["candidates"][0]["content"]["parts"][0]["text"]
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        m = re.search(r"\{[\s\S]*\}", text)
        data = json.loads(m.group(0)) if m else {
            "diagnosis": text[:400],
            "actions": [],
            "success_likely": False,
            "fixed_source": None,
            "warning": "parse fail",
        }
    data["model"] = model
    return data


# ─────────────────────────────────────────────
# Pipeline
# ─────────────────────────────────────────────

def run_pipeline(source: str) -> dict:
    logs = []
    analysis = analyze_code(source)
    logs.append({
        "stage": 1,
        "name": "코드 분석",
        "ok": True,
        "message": f"{analysis.obfuscator} {analysis.version or ''} conf={analysis.confidence:.0%} complexity={analysis.complexity}",
        "detail": " | ".join(analysis.notes) + " | " + json.dumps(analysis.features, ensure_ascii=False)[:800],
    })

    # dump stage (전부 서버 사이드)
    weak_at = analysis.features.get("anti_tamper_hints", 0) < 5
    rbx = is_roblox_script(source)
    logs.append({
        "stage": 2,
        "name": "안티탬퍼/덤프 전략",
        "ok": True,
        "message": ("Roblox env + " if rbx else "") + ("직접 덤프" if weak_at else "무력화 후 덤프"),
        "detail": (ROBLOX_ENV_DOC.strip()[:280] if rbx else "static dump pipeline"),
    })

    result = our_deobfuscate(source, analysis)
    logs.append({
        "stage": 3,
        "name": "디컴파일/디옵",
        "ok": bool(result.get("ok")),
        "message": f"mode={result.get('mode')} steps={len(result.get('steps') or [])}",
        "detail": ", ".join(result.get("steps") or [])[:1000],
    })

    src_out = result.get("source")
    if src_out:
        chk = compile_check_lua(src_out)
        logs.append({
            "stage": 4,
            "name": "컴파일/구문 검사",
            "ok": chk["ok"],
            "message": "ok" if chk["ok"] else f"errors={chk['errors']}",
            "detail": json.dumps(chk, ensure_ascii=False)[:800],
        })
    else:
        chk = {"ok": False, "errors": ["no source"], "warnings": []}
        logs.append({"stage": 4, "name": "컴파일/구문 검사", "ok": False, "message": "소스 없음", "detail": ""})

    status = result.get("status") or ("complete" if result.get("ok") else "unresolved")
    success = bool(status == "complete" and src_out)
    warning = None
    if not success:
        label = "부분 분석 결과" if status == "partial" else "복원되지 않은 원본"
        warning = (
            f"{label}입니다. 패밀리 감지 자체는 디옵 성공이 아닙니다. "
            f"분석={analysis.obfuscator}/{analysis.version}, mode={result.get('mode')}. "
            "문자열/상수 덤프와 원본 코드를 함께 확인하세요."
        )
    logs.append({
        "stage": 5,
        "name": "검증",
        "ok": success,
        "message": "성공" if success else "부분/실패",
        "detail": warning or "",
    })

    return {
        "success": success,
        "status": status,
        "version": analysis.version,
        "obfuscator": analysis.obfuscator,
        "analysis": {
            "confidence": analysis.confidence,
            "complexity": analysis.complexity,
            "features": analysis.features,
            "notes": analysis.notes,
            "is_plain": analysis.is_plain_lua,
        },
        "source": src_out,
        "dump": result.get("dump"),
        "warning": warning,
        "logs": logs,
        "tool_used": f"our_engine:{result.get('mode')}",
        "compile": chk,
    }


def save_run(filename: str, result: dict, source: str) -> str:
    _ensure_data()
    rid = uuid.uuid4().hex[:12]
    rec = {
        "id": rid,
        "created_at": time.time(),
        "filename": filename,
        "success": result.get("success"),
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

app = FastAPI(title="Lua/Luraph Deobf Pro", version="2.2.0")


def _check_admin(token: Optional[str]):
    if ADMIN_TOKEN and token != ADMIN_TOKEN:
        raise HTTPException(401, "admin token required")


INDEX = """<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Decomrap — Multi-VM Lua Deobfuscator</title>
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
  <h2>실제 컴파일러 기반 검증 (휴리스틱 + 구조 검사)</h2>
  <p class="muted">환경에 luac/luau 가 없으면 정적 구문·구조 휴리스틱으로 검증합니다. 성공해도 의미론적 동치는 보장하지 않습니다.</p>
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
      [45,'엔진 매칭 · 안티탬퍼 무력화 · Roblox env…'],
      [62,'페이로드 추출 / 상수·문자열 복원…'],
      [78,'구조 정리 및 멀티 패스…'],
      [92,'컴파일러 휴리스틱 검증…']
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
        badge.textContent = ok ? 'COMPLETE' : 'PARTIAL / UNRESOLVED';
      }
      var meta = document.getElementById('resultMeta');
      if(meta) meta.textContent = 'run_id='+rid+' · bytes='+text.length+(eng!=='auto'?' · engine='+eng:'')+(ok?'':' · server-side only');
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
    return {
        "ok": True,
        "gemini": bool(os.environ.get("GEMINI_API_KEY") or os.environ.get("GOOGLE_API_KEY")),
        "version": "2.2.0",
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
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")
    if len(source.strip()) < 2:
        raise HTTPException(400, "빈 파일")

    # 강제 엔진이 있으면 해당 패밀리 핸들러를 우선 실행 (서버에서만)
    forced_hits: list[dict] = []
    if engine and engine.strip() and engine != "auto":
        hits = detect_all_vms(source)
        forced = [h for h in hits if h["id"] == engine]
        if not forced:
            for p in VM_PROFILES:
                if p["id"] == engine:
                    forced = [{
                        "id": p["id"],
                        "name": p["name"],
                        "versions": p.get("versions") or [],
                        "score": 99,
                        "matched": ["manual"],
                        "vm_hints": p.get("vm_hints") or [],
                        "refs": p.get("refs") or [],
                    }]
                    break
        if forced:
            forced_hits = forced

    if forced_hits:
        family = handle_by_family(source, forced_hits)
        analysis = analyze_code(source)
        chk = compile_check_lua(family.get("source") or "")
        success = bool(family.get("status") == "complete" and family.get("source"))
        result = {
            "success": success,
            "status": family.get("status") or "partial",
            "version": version or analysis.version,
            "obfuscator": forced_hits[0]["name"],
            "analysis": {
                "confidence": analysis.confidence,
                "complexity": analysis.complexity,
                "features": analysis.features,
                "notes": analysis.notes,
                "is_plain": analysis.is_plain_lua,
            },
            "source": family.get("source"),
            "dump": family.get("dump"),
            "warning": None if success else "강제 엔진 경로 — 부분/미해결일 수 있습니다.",
            "logs": [
                {"stage": 1, "name": "강제 엔진", "ok": True, "message": f"{engine}:{version or '*'}", "detail": ""},
                {"stage": 2, "name": "멀티 패스", "ok": family.get("ok"), "message": family.get("mode"), "detail": "; ".join(family.get("steps") or [])},
                {"stage": 3, "name": "컴파일 검사", "ok": chk.get("ok"), "message": "ok" if chk.get("ok") else str(chk.get("errors")), "detail": ""},
            ],
            "tool_used": f"forced:{engine}" + (f":{version}" if version else ""),
            "compile": chk,
            "hits": forced_hits,
            "forced_engine": engine,
            "forced_version": version,
        }
    else:
        result = run_pipeline(source)

    rid = save_run(file.filename or "script.lua", result, source)

    if result.get("source"):
        body = f"-- run_id: {rid}\n-- tool: {result.get('tool_used')}\n"
        if result.get("warning"):
            body += "-- " + str(result["warning"]).replace("\n", "\n-- ") + "\n"
        if (result.get("dump") or {}).get("roblox_env"):
            body += "-- roblox_env: server stub was applied\n"
        body += "\n" + result["source"]
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": f'attachment; filename="deobf_{file.filename or "out.lua"}"',
                "X-Run-Id": rid,
                "X-Success": "1" if result.get("success") else "0",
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
                f"[{x.get('stage')}] {'OK' if x.get('ok') else 'FAIL'} {x.get('name')}: {x.get('message')}"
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
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")
    return compile_check_lua(source)


@app.post("/compile_text")
async def compile_text(source: str = Form("")):
    return compile_check_lua(source)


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
    strs = "\n".join((dump.get("decoded_string_char") or [])[:40] + (dump.get("strings") or [])[:40])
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
<h3>덤프 문자열</h3><pre>{strs or '(없음)'}</pre>
<h3>소스 미리보기</h3><pre>{(rec.get('source_preview') or '')[:4000]}</pre>
<form method=post action="/admin/run/{rid}/fix{q}">
<label>Gemini 보완 힌트</label>
<textarea name=hint placeholder="print 문 복구, v14 peel 등"></textarea>
<button type=submit>Gemini 보완</button>
</form>
</body></html>"""
    return HTMLResponse(html)


@app.post("/admin/run/{rid}/fix")
async def admin_fix(rid: str, hint: str = Form(""), token: Optional[str] = Query(None)):
    _check_admin(token)
    with _LOCK:
        rec = _RUNS.get(rid)
    if not rec:
        raise HTTPException(404, "not found")

    ctx = [
        f"file={rec.get('filename')}",
        f"obfuscator={rec.get('obfuscator')} version={rec.get('version')}",
        f"warning={rec.get('warning')}",
        "logs:",
        json.dumps(rec.get("logs"), ensure_ascii=False)[:3000],
        "source_preview:",
        (rec.get("source_preview") or "")[:4000],
        "input_preview:",
        (rec.get("input_preview") or "")[:2500],
        "dump:",
        json.dumps(rec.get("dump"), ensure_ascii=False)[:2000],
        f"hint: {hint}",
        "Return JSON with fixed_source when possible.",
    ]
    try:
        out = gemini_fix("\n".join(ctx))
    except Exception as e:
        raise HTTPException(500, {"error": str(e), "hint": "GEMINI_API_KEY 또는 GOOGLE_API_KEY 를 Render 환경변수에 넣으세요."})

    entry = {"ts": time.time(), **{k: out.get(k) for k in ("diagnosis", "actions", "fixed_source", "warning", "model", "success_likely")}}
    with _LOCK:
        rec.setdefault("fix_history", []).append(entry)
        if out.get("fixed_source"):
            rec["source_full"] = out["fixed_source"]
            rec["source_preview"] = out["fixed_source"][:3000]
            if out.get("success_likely"):
                rec["success"] = True

    if out.get("fixed_source"):
        body = f"-- fixed by Gemini ({out.get('model')})\n-- {out.get('diagnosis')}\n\n{out['fixed_source']}"
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={"Content-Disposition": f'attachment; filename="fixed_{rid}.lua"'},
        )
    return JSONResponse(out)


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
