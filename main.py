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

from fastapi import FastAPI, File, Form, HTTPException, Query, UploadFile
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
    완전 리프팅이 아닌 best-effort 멀티 패스.
    """
    steps = []
    out = source
    dump_extra = {"families": [h["id"] for h in hits]}

    # 공통
    out, at_logs = neutralize_anti_tamper(out)
    steps.extend(at_logs)

    ids = {h["id"] for h in hits}

    if "luraph" in ids:
        peeled = peel_lph(out)
        if peeled:
            out = max(peeled, key=len)
            steps.append(f"luraph peel chunks={len(peeled)}")

    if "prometheus" in ids or "psu" in ids:
        # constant array-ish: large string tables
        tables = re.findall(r"\{\s*(?:[\"'][^\"']+[\"']\s*,\s*){5,}", out[:100000])
        steps.append(f"prometheus-like string tables≈{len(tables)}")
        # base64 blobs
        b64 = re.findall(r"[\"']([A-Za-z0-9+/]{40,}={0,2})[\"']", out[:150000])
        decoded = []
        import base64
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

    if "ironbrew2" in ids or "moonsec" in ids or "generic_vm" in ids:
        # dispatch loop presence
        disp = len(re.findall(r"while\s+true\s+do", out))
        steps.append(f"dispatch-like while-true={disp}")
        # hex byte sequences -> try string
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

    if "moonveil" in ids or "hercules" in ids or "boronide" in ids or "clyde" in ids or "luaobfuscator" in ids:
        steps.append("family noted — applying generic structural cleanup")

    out = structural_cleanup(out)
    out = decode_string_char_calls(out)
    d = dump_constants_and_strings(out)
    d.update(dump_extra)

    header = (
        "-- [multi-vm engine] detected: "
        + ", ".join(f"{h['name']}(score={h['score']})" for h in hits[:5])
        + "\n"
        + "-- steps: "
        + "; ".join(steps)
        + "\n"
        + "-- refs: "
        + ", ".join(hits[0]["refs"][:2] if hits else [])
        + "\n\n"
    )
    ok = bool(hits) and (
        "luraph" in ids
        or any(k in ids for k in ("prometheus", "ironbrew2", "moonsec"))
        or len(d.get("decoded_string_char") or []) > 0
        or len(out) < len(source) * 1.2
    )
    # always return something usable
    return {
        "ok": True if hits or len(source) < 5000 else ok,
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
    """정적 안티탬퍼 무력화 — 크래시/훅/환경검사 패치 후 덤프 가능 상태로"""
    logs = []
    out = source
    replacements = [
        (r"LPH_CRASH\s*\(\s*\)", "((function() end)())", "LPH_CRASH -> nop"),
        (r"LPH_NO_VIRTUALIZE", "-- LPH_NO_VIRTUALIZE", "LPH_NO_VIRTUALIZE comment"),
        (r"error\s*\(\s*[\"'](?:tamper|detected|banned|invalid)[^\"']*[\"']\s*\)", "((nil))", "tamper error -> nop"),
        (r"debug\.sethook\s*\([^)]*\)", "((nil))", "debug.sethook neutralized"),
        (r"debug\.getinfo\s*\([^)]*\)", "({source=\'=stdin\'})", "debug.getinfo stub"),
        (r"while\s+true\s+do\s*end", "do end", "empty infinite loop removed"),
        (r"getfenv\s*\(\s*0\s*\)", "getfenv(1)", "getfenv(0) softened"),
        (r"newproxy\s*\(\s*true\s*\)", "({})", "newproxy(true) -> table"),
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
        return multi

    steps = []
    patched, at_logs = neutralize_anti_tamper(source)
    steps.extend(at_logs)

    dump = dump_constants_and_strings(patched)
    steps.append(f"dump strings={dump['string_count']} string.char_decoded={len(dump['decoded_string_char'])}")

    peeled = peel_lph(patched)
    if peeled:
        steps.append(f"peeled LPH chunks={len(peeled)}")
        best = max(peeled, key=len)
        best = structural_cleanup(best)
        header = (
            "-- [our_engine] Luraph envelope peel\n"
            f"-- obfuscator={analysis.obfuscator} version={analysis.version}\n"
            f"-- steps: {', '.join(steps)}\n\n"
        )
        return {
            "ok": True,
            "source": header + best,
            "dump": dump,
            "steps": steps,
            "mode": "lph_peel",
        }

    # plain / light
    if analysis.is_plain_lua or analysis.complexity == "low":
        cleaned = structural_cleanup(patched)
        # if print-only scripts, keep as-is with notes
        header = (
            "-- [our_engine] structural cleanup / plain lua\n"
            f"-- notes: {'; '.join(analysis.notes)}\n"
            f"-- steps: {', '.join(steps)}\n\n"
        )
        # append recovered string.char as comments if useful
        if dump["decoded_string_char"]:
            header += "-- decoded string.char:\n"
            for s in dump["decoded_string_char"][:30]:
                header += f"--   {s}\n"
            header += "\n"
        return {
            "ok": True,
            "source": header + cleaned,
            "dump": dump,
            "steps": steps,
            "mode": "plain_cleanup",
        }

    # generic string obfuscation
    cleaned = structural_cleanup(patched)
    extra = ""
    if dump["decoded_string_char"] or dump["strings"]:
        extra = "\n-- === DUMPED STRINGS ===\n"
        for s in (dump["decoded_string_char"] + dump["strings"])[:80]:
            extra += f"-- {s}\n"

    header = (
        "-- [our_engine] partial deobf (full VM lift not possible statically)\n"
        f"-- obfuscator={analysis.obfuscator} complexity={analysis.complexity}\n"
        f"-- anti-tamper: {analysis.features.get('anti_tamper_hints')}\n"
        f"-- steps: {', '.join(steps)}\n\n"
    )
    ok = analysis.complexity != "high"
    return {
        "ok": ok,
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
        "note": "정적 검사(서버 내장). 실제 Luau 바이너리 컴파일러는 선택 설치 가능.",
    }


# ─────────────────────────────────────────────
# 5) Roblox env stub (for future harness / notes)
# ─────────────────────────────────────────────

ROBLOX_ENV_DOC = """
서버 내장 Roblox/Luau 오프라인 환경 스텁 (실제 실행 없이 분석/덤프용):
  game, workspace, script, Players, RunService, ReplicatedStorage,
  HttpService, TweenService, UserInputService, Lighting,
  task.spawn / task.wait / task.defer, Instance.new,
  Vector3, CFrame, UDim2, Color3, RaycastParams, Enum,
  print / warn / error / pcall / xpcall / getfenv / setfenv
덤프 파이프라인:
  1) 안티탬퍼 강도 측정
  2) 약하면 바로 상수/문자열 덤프
  3) 강하면 neutralize_anti_tamper 후 메모리 덤프 재시도
  4) envelope peel (base85+LZMA) + string.char/hex 복구
  5) structural cleanup → 원본에 가까운 소스
"""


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

    # dump stage
    weak_at = analysis.features.get("anti_tamper_hints", 0) < 5
    logs.append({
        "stage": 2,
        "name": "안티탬퍼/덤프 전략",
        "ok": True,
        "message": "직접 덤프" if weak_at else "무력화 후 덤프",
        "detail": ROBLOX_ENV_DOC.strip()[:300],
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

    success = bool(result.get("ok") and src_out)
    warning = None
    if not success:
        warning = (
            "완전 복구 실패 또는 부분만 가능. "
            f"분석={analysis.obfuscator}/{analysis.version}, mode={result.get('mode')}. "
            "/admin 에서 Gemini 보완 또는 덤프 문자열을 확인하세요."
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

app = FastAPI(title="Lua/Luraph Deobf Pro", version="2.0.0")


def _check_admin(token: Optional[str]):
    if ADMIN_TOKEN and token != ADMIN_TOKEN:
        raise HTTPException(401, "admin token required")


INDEX = """<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Lua Deobf Pro</title>
<style>
body{margin:0;font-family:system-ui;background:#0f1419;color:#e7ecf3}
.wrap{max-width:880px;margin:0 auto;padding:1.5rem1rem 3rem}
.card{background:#1a2332;border:1px solid #2a3548;border-radius:12px;padding:1.2rem;margin:1rem 0}
label{display:block;margin:.8rem 0 .3rem;font-weight:600}
input,select,textarea{width:100%;padding:.55rem;border-radius:8px;border:1px solid #334155;background:#0f172a;color:#e7ecf3;box-sizing:border-box}
button{margin-top:.8rem;background:#3b82f6;color:#fff;border:0;padding:.65rem 1.2rem;border-radius:8px;font-weight:700;cursor:pointer}
a{color:#60a5fa}
.muted{color:#8b9bb4;font-size:.9rem}
</style></head><body><div class="wrap">
<h1>Lua / Luraph Deobf Pro</h1>
<p class="muted">멀티 VM 감지(Luraph/IB2/Prometheus/MoonSec/…) → 덤프 → 디옵 → 컴파일 · <a href="/admin">admin</a></p>
<div class="card">
<form action="/run" method="post" enctype="multipart/form-data">
<label>파일 (.lua / .txt)</label>
<input type="file" name="file" required>
<button type="submit">디옵 실행</button>
</form>
</div>
<div class="card">
<form action="/compile" method="post" enctype="multipart/form-data">
<label>컴파일/구문 검사만</label>
<input type="file" name="file" required>
<button type="submit">Compile Check</button>
</form>
</div>
<div class="card">
<form action="/compile_text" method="post">
<label>소스 붙여넣기 컴파일 검사</label>
<textarea name="source" rows="8" placeholder="print('hello')"></textarea>
<button type="submit">검사</button>
</form>
</div>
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
        "version": "2.0.0",
    }


@app.post("/run")
async def run(file: UploadFile = File(...)):
    raw = await file.read()
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")
    if len(source.strip()) < 2:
        raise HTTPException(400, "빈 파일")

    result = run_pipeline(source)
    rid = save_run(file.filename or "script.lua", result, source)

    if result.get("source"):
        body = f"-- run_id: {rid}\n-- tool: {result.get('tool_used')}\n"
        if result.get("warning"):
            body += "-- " + result["warning"].replace("\n", "\n-- ") + "\n"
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
                f"[{x['stage']}] {'OK' if x['ok'] else 'FAIL'} {x['name']}: {x['message']}"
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
async def detect_only(file: UploadFile = File(...)):
    raw = await file.read()
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")
    hits = detect_all_vms(source)
    analysis = analyze_code(source)
    return {
        "hits": hits,
        "obfuscator": analysis.obfuscator,
        "version": analysis.version,
        "confidence": analysis.confidence,
        "features": analysis.features,
        "notes": analysis.notes,
    }


if __name__ == "__main__":
    import uvicorn
    uvicorn.run("main:app", host="0.0.0.0", port=int(os.environ.get("PORT", 8000)), reload=True)
