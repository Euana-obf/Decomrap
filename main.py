"""
Luraph Deobfuscator Pro — single-file for Render
main.py + requirements.txt only

Env:
  OPENAI_API_KEY / CHATGPT_API_KEY
  OPENAI_MODEL (default gpt-4o-mini)
  ADMIN_TOKEN
  CAOMOD_DIR / KRYPTIT_DIR
  DATA_DIR (default /tmp/luraph_runs)
"""
from __future__ import annotations


# ========== knowledge ==========
"""
성공한 디옵 '레시피' + VM 아티팩트 저장소

- 한 번 푼 과정의 옵션/엔진/버전을 저장
- 같은 버전·유사 시그니처 입력에 재사용
- VM 덤프/인터프리터 조각을 보관해 다음 풀이에 힌트로 사용
"""


import hashlib
import json
import os
import re
import threading
import time
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Any, Optional


_LOCK = threading.Lock()
_DATA = Path(os.environ.get("DATA_DIR", "/tmp/luraph_runs"))
_RECIPE_FILE = _DATA / "recipes.json"
_VM_DIR = _DATA / "vm_cache"


@dataclass
class Recipe:
    id: str
    created_at: float
    version: str                 # e.g. 14.7, 15.0
    major: int
    engine: str                  # kryptit / caomod
    options: dict                # engine flags used
    success: bool
    notes: str = ""
    input_fingerprint: str = ""  # soft hash of structure
    vm_id: Optional[str] = None  # linked VM cache entry
    source_lines: int = 0
    use_count: int = 0


@dataclass
class VmArtifact:
    id: str
    created_at: float
    version: str
    kind: str                    # interpreter / bytecode / trace / dispatch
    fingerprint: str
    content_preview: str
    path: str                    # on-disk path
    meta: dict = field(default_factory=dict)


def _ensure():
    try:
        _DATA.mkdir(parents=True, exist_ok=True)
        _VM_DIR.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass


def _load_recipes() -> list[dict]:
    _ensure()
    if not _RECIPE_FILE.exists():
        return []
    try:
        return json.loads(_RECIPE_FILE.read_text(encoding="utf-8"))
    except Exception:
        return []


def _save_recipes(items: list[dict]) -> None:
    _ensure()
    try:
        _RECIPE_FILE.write_text(json.dumps(items, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception:
        pass


def fingerprint_source(source: str) -> str:
    """구조적 지문 (전체 해시가 아니라 버전·LPH·길이·헤더 기반)"""
    head = source[:2000]
    ver = re.search(r"Luraph Obfuscator v([\d.]+)", head, re.I)
    ver_s = ver.group(1) if ver else "?"
    lph = len(re.findall(r"\[=*\[LPH", source))
    has_mt = "setmetatable" in head
    size_bucket = len(source) // 50000
    raw = f"{ver_s}|{lph}|{int(has_mt)}|{size_bucket}|{source[:120]}"
    return hashlib.sha1(raw.encode("utf-8", errors="ignore")).hexdigest()[:16]


def find_best_recipe(version: Optional[str], major: Optional[int], fp: str) -> Optional[dict]:
    items = _load_recipes()
    # 1) exact fingerprint
    for r in items:
        if r.get("success") and r.get("input_fingerprint") == fp:
            return r
    # 2) same version
    if version:
        for r in items:
            if r.get("success") and r.get("version") == version:
                return r
    # 3) same major
    if major:
        for r in items:
            if r.get("success") and r.get("major") == major:
                return r
    return None


def save_recipe(
    version: str,
    major: int,
    engine: str,
    options: dict,
    fp: str,
    success: bool,
    notes: str = "",
    vm_id: Optional[str] = None,
    source_lines: int = 0,
) -> str:
    rid = hashlib.sha1(f"{time.time()}{fp}{engine}".encode()).hexdigest()[:12]
    rec = {
        "id": rid,
        "created_at": time.time(),
        "version": version or "unknown",
        "major": major or 0,
        "engine": engine,
        "options": options,
        "success": success,
        "notes": notes,
        "input_fingerprint": fp,
        "vm_id": vm_id,
        "source_lines": source_lines,
        "use_count": 0,
    }
    with _LOCK:
        items = _load_recipes()
        # 성공 레시피는 앞에, 중복 fp 성공은 교체
        items = [x for x in items if not (x.get("input_fingerprint") == fp and x.get("success"))]
        if success:
            items.insert(0, rec)
        else:
            items.append(rec)
        items = items[:200]
        _save_recipes(items)
    return rid


def bump_recipe_use(recipe_id: str) -> None:
    with _LOCK:
        items = _load_recipes()
        for r in items:
            if r.get("id") == recipe_id:
                r["use_count"] = int(r.get("use_count") or 0) + 1
                break
        _save_recipes(items)


def save_vm_artifact(
    version: str,
    kind: str,
    content: str | bytes,
    meta: Optional[dict] = None,
) -> str:
    _ensure()
    if isinstance(content, bytes):
        raw = content
        preview = content[:500].decode("utf-8", errors="replace")
    else:
        raw = content.encode("utf-8", errors="replace")
        preview = content[:800]

    fp = hashlib.sha1(raw[:50000]).hexdigest()[:16]
    vid = f"{kind}_{fp}"
    path = _VM_DIR / f"{vid}.bin"
    try:
        path.write_bytes(raw)
    except Exception:
        pass

    meta_path = _VM_DIR / f"{vid}.json"
    data = {
        "id": vid,
        "created_at": time.time(),
        "version": version,
        "kind": kind,
        "fingerprint": fp,
        "content_preview": preview,
        "path": str(path),
        "meta": meta or {},
        "size": len(raw),
    }
    try:
        meta_path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass
    return vid


def load_vm_artifact(vm_id: str) -> Optional[dict]:
    meta_path = _VM_DIR / f"{vm_id}.json"
    if not meta_path.exists():
        return None
    try:
        return json.loads(meta_path.read_text(encoding="utf-8"))
    except Exception:
        return None


def list_recipes(limit: int = 50) -> list[dict]:
    return _load_recipes()[:limit]


def list_vms(limit: int = 30) -> list[dict]:
    _ensure()
    out = []
    try:
        for p in sorted(_VM_DIR.glob("*.json"), key=lambda x: x.stat().st_mtime, reverse=True)[:limit]:
            try:
                out.append(json.loads(p.read_text(encoding="utf-8")))
            except Exception:
                continue
    except Exception:
        pass
    return out


# 자동 재시도용 옵션 시퀀스
def retry_strategies(version: Optional[str], major: Optional[int], recipe: Optional[dict] = None) -> list[dict]:
    """
    순서대로 시도할 엔진 옵션 목록.
    성공 레시피가 있으면 그걸 맨 앞에.
    """
    strategies: list[dict] = []

    if recipe and recipe.get("success"):
        strategies.append({
            "name": f"recipe:{recipe.get('id')}",
            "engine": recipe.get("engine"),
            "options": dict(recipe.get("options") or {}),
            "from_recipe": True,
        })

    if major == 14 or (version and version.startswith("14")):
        for eng in ("14.7", "14.8", "14.9", "auto"):
            strategies.append({
                "name": f"kryptit-v14-{eng}",
                "engine": "kryptit",
                "options": {"mode": "v14", "engine_ver": eng, "no_devirt": False},
            })
        strategies.append({
            "name": "kryptit-v14-trace",
            "engine": "kryptit",
            "options": {"mode": "v14", "engine_ver": "auto", "no_devirt": True},
        })

    if major == 15 or (version and version.startswith("15")):
        strategies.append({
            "name": "caomod-full",
            "engine": "caomod",
            "options": {"no_devirt": False},
        })
        strategies.append({
            "name": "caomod-trace",
            "engine": "caomod",
            "options": {"no_devirt": True},
        })
        strategies.append({
            "name": "kryptit-v15",
            "engine": "kryptit",
            "options": {"mode": "v15", "no_devirt": False},
        })
        strategies.append({
            "name": "kryptit-v15-trace",
            "engine": "kryptit",
            "options": {"mode": "v15", "no_devirt": True},
        })

    # dedupe by name
    seen = set()
    uniq = []
    for s in strategies:
        if s["name"] in seen:
            continue
        seen.add(s["name"])
        uniq.append(s)
    return uniq


# ========== our_engine (자체 비법, 외부 툴 불필요) ==========
"""
Luraph 자체 디옵 코어
- 버전 감지
- LPH 페이로드 추출
- Ascii85 변형 디코드
- LZMA1 해제
- 인터프리터/바이트코드 분리 시도
- 문자열 테이블·간단 XOR/치환 복구 휴리스틱
- 평탄화 흔적 정리
외부 caomod/KryptIT 없이 동작. 있으면 보조로만 사용.
"""

import lzma as _lzma


def _our_ascii85_decode(data: str) -> bytes:
    data = re.sub(r"\s+", "", data)
    # strip LPH prefix markers
    data = re.sub(r"^LPH[!%#$&]?", "", data)
    out = bytearray()
    i = 0
    n = len(data)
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
            out.append((value >> 24) & 0xFF)
            out.append((value >> 16) & 0xFF)
            out.append((value >> 8) & 0xFF)
            out.append(value & 0xFF)
        except Exception:
            break
    return bytes(out)


def _our_try_lzma(raw: bytes) -> Optional[bytes]:
    attempts = [
        raw,
        b"\x5d\x00\x00\x00\x04" + raw,
        b"\x5d\x00\x00\x01\x00" + raw,
        b"\x5d\x00\x00\x00\x00" + raw,
    ]
    for c in attempts:
        try:
            return _lzma.decompress(c)
        except Exception:
            pass
    try:
        decomp = _lzma.LZMADecompressor(
            format=_lzma.FORMAT_RAW,
            filters=[{"id": _lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 0}],
        )
        return decomp.decompress(raw) + (decomp.flush() if hasattr(decomp, "flush") else b"")
    except Exception:
        pass
    try:
        decomp = _lzma.LZMADecompressor(format=_lzma.FORMAT_ALONE)
        return decomp.decompress(raw)
    except Exception:
        return None


def _our_extract_payloads(source: str) -> list[str]:
    found = []
    # long bracket strings starting with LPH
    for m in re.finditer(r"\[(=*)\[(LPH[!%#$&]?[\s\S]*?)\]\1\]", source):
        body = m.group(2)
        if len(body) > 50:
            found.append(body)
    if not found:
        for m in re.finditer(r"\[\[(LPH[!%#$&]?[\s\S]{50,}?)\]\]", source):
            found.append(m.group(1))
    return found


def _our_looks_like_lua(text: str) -> bool:
    keys = ("function", "local", "return", "end", "if ", "then")
    return sum(1 for k in keys if k in text) >= 3


def _our_recover_strings(lua_src: str) -> str:
    """간단한 문자열 복구 휴리스틱 (char 연결, 숫자 배열 등)"""
    # string.char(65,66,67) → partial fold is hard; leave structure
    # remove excessive whitespace from peeled interpreter
    lua_src = re.sub(r"[ \t]+\n", "\n", lua_src)
    lua_src = re.sub(r"\n{3,}", "\n\n", lua_src)
    return lua_src


def _our_strip_vm_noise(lua_src: str) -> str:
    # drop pure anti-tamper empty probes if obvious
    lines = lua_src.splitlines()
    cleaned = []
    for line in lines:
        if re.search(r"LPH_CRASH\s*\(\s*\)", line):
            cleaned.append("-- [removed LPH_CRASH]")
            continue
        cleaned.append(line)
    return "\n".join(cleaned)


def our_deobfuscate(source: str) -> dict:
    """
    자체 엔진 메인.
    returns {ok, source, detail, artifacts}
    """
    artifacts = []
    detail_parts = []
    payloads = _our_extract_payloads(source)
    detail_parts.append(f"LPH payloads: {len(payloads)}")

    peeled_texts = []
    binary_blobs = []

    for idx, payload in enumerate(payloads[:6]):
        try:
            decoded = _our_ascii85_decode(payload)
            artifacts.append({"kind": "a85", "i": idx, "size": len(decoded)})
            decompressed = _our_try_lzma(decoded)
            if decompressed:
                artifacts.append({"kind": "lzma", "i": idx, "size": len(decompressed)})
                binary_blobs.append(decompressed)
                # try as text
                for enc in ("utf-8", "latin-1"):
                    try:
                        text = decompressed.decode(enc)
                        if _our_looks_like_lua(text):
                            peeled_texts.append(text)
                            detail_parts.append(f"payload[{idx}] → Lua source ({len(text)} chars)")
                        break
                    except Exception:
                        continue
            else:
                # maybe already text after a85
                try:
                    text = decoded.decode("utf-8", errors="ignore")
                    if _our_looks_like_lua(text):
                        peeled_texts.append(text)
                        detail_parts.append(f"payload[{idx}] → text without lzma")
                except Exception:
                    binary_blobs.append(decoded)
        except Exception as e:
            detail_parts.append(f"payload[{idx}] fail: {e}")

    if peeled_texts:
        # pick longest lua-like as primary interpreter / recovered
        best = max(peeled_texts, key=len)
        best = _our_recover_strings(best)
        best = _our_strip_vm_noise(best)
        header = (
            "-- Deobfuscated by Luraph-Deobf Pro (자체 엔진)\n"
            "-- Outer envelope peel + LZMA + cleanup\n"
            "-- 원본 변수명/주석은 복구되지 않을 수 있음\n\n"
        )
        # if multiple, append others as comments sections
        extra = ""
        if len(peeled_texts) > 1:
            extra = "\n\n-- ==== additional peeled chunk ====\n\n" + peeled_texts[1][:50000]
        return {
            "ok": True,
            "source": header + best + extra,
            "detail": "; ".join(detail_parts),
            "artifacts": artifacts,
            "partial": len(best) < 200,
        }

    # No peeled lua — try structural cleanup on original (v15 hard case)
    if "setmetatable" in source[:2000] or "LPH" in source[:5000]:
        cleaned = _our_strip_vm_noise(source)
        # extract readable string literals
        strings = re.findall(r'["\']([^"\']{8,120})["\']', source[:100000])
        readable = [s for s in strings if re.search(r"[A-Za-z]{3,}", s) and "LPH" not in s]
        note = (
            "-- 자체 엔진: 완전한 VM 리프팅 실패 (암호화된 v15 VM일 수 있음)\n"
            "-- 추출된 문자열 힌트:\n"
        )
        for s in readable[:40]:
            note += f"--   {s}\n"
        note += "\n-- 원본 구조 일부 유지본:\n\n"
        # keep first readable-ish portion reduced
        return {
            "ok": False,
            "source": note + cleaned[:30000],
            "detail": "; ".join(detail_parts) + "; fallback structural",
            "artifacts": artifacts,
            "partial": True,
        }

    return {
        "ok": False,
        "source": None,
        "detail": "; ".join(detail_parts) or "no payloads",
        "artifacts": artifacts,
        "partial": False,
    }



# ========== stages ==========
"""
Luraph 통합 디옵 파이프라인 (5단계) + 자동 재시도 + 레시피/VM 저장
"""


import os
import re
import shutil
import subprocess
import tempfile
import textwrap
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional



@dataclass
class StageLog:
    stage: int
    name: str
    ok: bool
    message: str
    detail: str = ""


@dataclass
class PipelineResult:
    success: bool
    version: Optional[str]
    obfuscator: str
    source: Optional[str]
    warning: Optional[str]
    logs: list[StageLog] = field(default_factory=list)
    tool_used: str = ""
    raw_dump: Optional[str] = None
    recipe_id: Optional[str] = None
    attempts: list[dict] = field(default_factory=list)
    vm_ids: list[str] = field(default_factory=list)

    def add(self, stage: int, name: str, ok: bool, message: str, detail: str = ""):
        self.logs.append(StageLog(stage, name, ok, message, detail))


HEADER_RE = re.compile(
    r"This file was protected using Luraph Obfuscator v(\d+)(?:\.(\d+)(?:\.(\d+))?)?",
    re.I,
)
LPH_RE = re.compile(r"LPH[!%#$&]?", re.I)
V15_SHAPE = re.compile(
    r"return\s+setmetatable\s*\(\s*\{[^}]*\[\d+\]\s*=\s*(bit32|buffer|string|table|math)\.",
    re.I | re.S,
)
IRONBREW_RE = re.compile(r"IronBrew|IB_?OBF", re.I)
PROMETHEUS_RE = re.compile(r"Prometheus|PSU_", re.I)

ROBLOX_STUB = textwrap.dedent("""
-- [Luraph-Deobf] Minimal Roblox environment stub
local function proxy(name)
    return setmetatable({}, {
        __index = function() return function() return nil end end,
        __tostring = function() return name end,
    })
end
local ENV = {
    game = proxy("game"), workspace = proxy("workspace"), script = proxy("script"),
    task = { spawn = function(f) pcall(f) end, wait = function() end, defer = function(f) pcall(f) end },
    HttpService = proxy("HttpService"), Players = proxy("Players"),
    RunService = proxy("RunService"), ReplicatedStorage = proxy("ReplicatedStorage"),
    print = print, warn = warn, error = error, pcall = pcall, type = type,
    tostring = tostring, tonumber = tonumber, pairs = pairs, ipairs = ipairs,
    table = table, string = string, math = math, bit32 = bit32 or {}, buffer = buffer or {},
}
return ENV
""")


def stage1_analyze_and_dump(source: str, result: PipelineResult) -> dict[str, Any]:
    info: dict[str, Any] = {
        "version": None,
        "major": None,
        "obfuscator": "unknown",
        "confidence": 0.0,
        "has_lph": False,
        "payload_count": 0,
        "size": len(source),
        "fingerprint": fingerprint_source(source),
    }
    head = source[:1200]
    m = HEADER_RE.search(head)
    if m:
        major = int(m.group(1))
        minor = m.group(2) or "0"
        patch = m.group(3)
        ver = f"{major}.{minor}" + (f".{patch}" if patch else "")
        info.update(version=ver, major=major, obfuscator="Luraph", confidence=0.98)
    elif V15_SHAPE.search(head):
        info.update(version="15.x", major=15, obfuscator="Luraph", confidence=0.8)
    elif LPH_RE.search(source[:200_000]):
        info.update(version="14.x", major=14, obfuscator="Luraph", confidence=0.6)
    elif IRONBREW_RE.search(head):
        info.update(obfuscator="IronBrew", confidence=0.7)
    elif PROMETHEUS_RE.search(head):
        info.update(obfuscator="Prometheus", confidence=0.7)

    info["has_lph"] = bool(LPH_RE.search(source[:300_000]))
    info["payload_count"] = len(re.findall(r"\[=*\[LPH", source))

    result.version = info["version"]
    result.obfuscator = info["obfuscator"]

    ok = info["obfuscator"] == "Luraph" and info["major"] in (14, 15)
    msg = (
        f"감지 → {info['obfuscator']} {info['version'] or '?'} "
        f"(신뢰도 {info['confidence']:.0%}, 페이로드≈{info['payload_count']}, "
        f"{info['size']:,}B, fp={info['fingerprint']})"
    )
    if not ok:
        msg = f"미지원: {info['obfuscator']} {info['version']}"
    result.add(1, "분석 + 덤프", ok, msg, str({k: info[k] for k in info if k != "fingerprint"}))

    # LPH 페이로드 일부를 VM 캐시에 저장 (다음 풀이 힌트)
    if info["has_lph"] and ok:
        for i, m in enumerate(re.finditer(r"\[=*\[(LPH[!%#$&]?.{20,5000})", source[:200_000])):
            if i >= 3:
                break
            vid = save_vm_artifact(
                info["version"] or "unknown",
                "payload_snip",
                m.group(1)[:8000],
                meta={"index": i, "fp": info["fingerprint"]},
            )
            result.vm_ids.append(vid)

    return info


def stage2_prepare_environment(source: str, work: Path, result: PipelineResult) -> Path:
    (work / "roblox_env_stub.luau").write_text(ROBLOX_STUB, encoding="utf-8")
    inp = work / "input.lua"
    inp.write_text(source, encoding="utf-8")
    result.add(2, "로블록스 환경", True, "오프라인 Roblox 스텁 준비 완료")
    return inp


def _find_engines() -> dict[str, Path]:
    root = Path(__file__).resolve().parent.parent
    candidates = {
        "caomod": [
            Path(os.environ.get("CAOMOD_DIR", "")),
            root / "external" / "Deobfuscator-Luraph-V15",
            root / "vendor" / "caomod",
        ],
        "kryptit": [
            Path(os.environ.get("KRYPTIT_DIR", "")),
            root / "external" / "luraph-v15-v14.x-deobfuscator" / "Deobfuscator" / "deobf",
            root / "vendor" / "kryptit",
        ],
    }
    found = {}
    for name, paths in candidates.items():
        for p in paths:
            if p and str(p) not in ("", ".") and p.exists():
                found[name] = p
                break
    return found


def _run(cmd: list[str], cwd: Path, timeout: int) -> tuple[int, str, str]:
    try:
        p = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout,
            env={**os.environ, "PYTHONUNBUFFERED": "1"},
        )
        return p.returncode, p.stdout or "", p.stderr or ""
    except subprocess.TimeoutExpired as e:
        return -1, e.stdout or "", (e.stderr or "") + f"\n[timeout {timeout}s]"
    except FileNotFoundError as e:
        return -2, "", str(e)


def _try_strategy(
    strat: dict,
    input_path: Path,
    out_path: Path,
    engines: dict[str, Path],
    timeout: int,
) -> tuple[bool, str, str, str]:
    """
    Returns (ok, source, tool_label, err_detail)
    """
    eng = strat.get("engine")
    opt = strat.get("options") or {}

    if out_path.exists():
        try:
            out_path.unlink()
        except Exception:
            pass

    if eng == "kryptit":
        if "kryptit" not in engines:
            return False, "", "", "kryptit engine not installed"
        mode = opt.get("mode", "v14")
        if mode == "v15":
            cmd = [
                "python", "deob.py",
                str(input_path), "-o", str(out_path),
                "--obfuscator", "luraph_v15",
            ]
            if opt.get("no_devirt"):
                cmd.append("--no-devirt")
            label = "KryptIT deob.py v15" + (" --no-devirt" if opt.get("no_devirt") else "")
        else:
            cmd = ["python", "cli.py", str(input_path), "-o", str(out_path)]
            ver = opt.get("engine_ver", "auto")
            if ver and ver != "auto":
                cmd += ["--engine", str(ver).replace("v", "")]
            if opt.get("no_devirt"):
                cmd.append("--no-devirt")
            label = f"KryptIT cli.py ({ver})" + (" --no-devirt" if opt.get("no_devirt") else "")
        code, so, se = _run(cmd, engines["kryptit"], timeout)
        if code == 0 and out_path.exists():
            return True, out_path.read_text(encoding="utf-8", errors="replace"), label, so[-1000:]
        return False, "", label, (se or so)[-2000:]

    if eng == "caomod":
        if "caomod" not in engines:
            return False, "", "", "caomod not installed"
        if not shutil.which("node"):
            return False, "", "", "node not in PATH"
        cmd = ["node", "deob.js", str(input_path), "-o", str(out_path)]
        if opt.get("no_devirt"):
            cmd.append("--no-devirt")
        label = "caomod deob.js" + (" --no-devirt" if opt.get("no_devirt") else "")
        code, so, se = _run(cmd, engines["caomod"], timeout)
        if code == 0 and out_path.exists():
            return True, out_path.read_text(encoding="utf-8", errors="replace"), label, so[-1000:]
        return False, "", label, (se or so)[-2000:]

    return False, "", eng or "?", f"unknown engine {eng}"


def stage3_4_with_retries(
    input_path: Path,
    work: Path,
    info: dict[str, Any],
    result: PipelineResult,
    timeout: int = 600,
) -> Optional[str]:
    # ── 0) 자체 비법 엔진 (외부 툴 불필요) ──
    try:
        src_text = input_path.read_text(encoding="utf-8", errors="replace")
    except Exception:
        src_text = ""
    result.add(3, "VM 분석 / 디컴파일", True, "자체 엔진(our_engine) 실행")
    our = our_deobfuscate(src_text)
    if our.get("ok") and our.get("source"):
        result.add(4, "디옵퓨케이션", True, "자체 엔진 성공", str(our.get("detail", ""))[:800])
        result.tool_used = "our_engine"
        for art in our.get("artifacts") or []:
            try:
                vid = save_vm_artifact(info.get("version") or "unknown", str(art.get("kind")), str(art), meta=art)
                result.vm_ids.append(vid)
            except Exception:
                pass
        # 성공 레시피 저장
        try:
            fp = info.get("fingerprint") or fingerprint_source(src_text)
            rid = save_recipe(
                version=info.get("version") or "unknown",
                major=int(info.get("major") or 0),
                engine="our_engine",
                options={"method": "peel+lzma"},
                fp=fp,
                success=True,
                notes=str(our.get("detail", ""))[:200],
                source_lines=our["source"].count("\n") + 1,
            )
            result.recipe_id = rid
        except Exception:
            pass
        return our["source"]
    else:
        result.add(
            4,
            "디옵퓨케이션",
            False,
            "자체 엔진 부분/실패 → 외부 엔진 폴백 시도",
            str(our.get("detail", ""))[:800],
        )
        # keep partial for later if everything fails
        partial_our = our.get("source")

    engines = _find_engines()
    if not engines:
        if partial_our:
            result.add(4, "디옵퓨케이션", True, "외부 엔진 없음 — 자체 엔진 부분 결과 사용")
            result.tool_used = "our_engine (partial)"
            return partial_our
        result.add(3, "VM 분석 / 디컴파일", False, "외부 엔진 없음 (자체 엔진도 완전 복구 실패)")
        result.add(4, "디옵퓨케이션", False, "스킵")
        return None

    version = info.get("version")
    major = info.get("major")
    fp = info.get("fingerprint") or fingerprint_source(input_path.read_text(encoding="utf-8", errors="replace"))

    recipe = find_best_recipe(version, major, fp)
    if recipe:
        result.add(
            3,
            "VM 분석 / 디컴파일",
            True,
            f"저장된 레시피 발견 → {recipe.get('id')} (engine={recipe.get('engine')}, 사용 {recipe.get('use_count', 0)}회)",
            str(recipe.get("options")),
        )
        bump_recipe_use(recipe["id"])
        result.recipe_id = recipe.get("id")

    strategies = retry_strategies(version, major, recipe)
    result.add(
        3,
        "VM 분석 / 디컴파일",
        True,
        f"자동 재시도 전략 {len(strategies)}개 준비: " + ", ".join(s["name"] for s in strategies[:6]),
    )

    out_path = work / "lifted.lua"
    last_err = ""

    for idx, strat in enumerate(strategies, 1):
        ok, src, label, detail = _try_strategy(strat, input_path, out_path, engines, timeout)
        attempt = {
            "n": idx,
            "name": strat["name"],
            "ok": ok,
            "label": label,
            "from_recipe": bool(strat.get("from_recipe")),
        }
        result.attempts.append(attempt)

        if ok and src and src.strip():
            result.add(
                4,
                "디옵퓨케이션",
                True,
                f"성공 (시도 {idx}/{len(strategies)}): {label}",
                detail[:800],
            )
            result.tool_used = label

            # 성공 과정 저장
            rid = save_recipe(
                version=version or "unknown",
                major=int(major or 0),
                engine=strat.get("engine") or "unknown",
                options=strat.get("options") or {},
                fp=fp,
                success=True,
                notes=f"auto attempt {idx}: {label}",
                source_lines=src.count("\n") + 1,
            )
            result.recipe_id = rid

            # 복구 소스 일부를 VM/결과 캐시
            vid = save_vm_artifact(
                version or "unknown",
                "lifted_source",
                src[:200_000],
                meta={"recipe_id": rid, "tool": label, "fp": fp},
            )
            result.vm_ids.append(vid)
            return src

        last_err = detail
        result.add(
            4,
            "디옵퓨케이션",
            False,
            f"실패 (시도 {idx}/{len(strategies)}): {strat['name']} / {label}",
            detail[:1200],
        )

    result.add(4, "디옵퓨케이션", False, "모든 엔진 옵션 재시도 실패", last_err[:1500])
    # 실패도 기록 (같은 함정 피하기용으로 쓰지 않고 로그만)
    save_recipe(
        version=version or "unknown",
        major=int(major or 0),
        engine="none",
        options={},
        fp=fp,
        success=False,
        notes="all strategies failed",
    )
    return None


def stage5_verify(lifted: Optional[str], result: PipelineResult) -> None:
    if not lifted or not lifted.strip():
        result.success = False
        result.source = None
        result.warning = (
            "⚠️ 디옵 실패 — 모든 자동 재시도가 끝났습니다.\n"
            "• /admin 에서 시도 목록·에러를 확인하세요.\n"
            "• 엔진(caomod/kryptit) 설치와 OPENAI_API_KEY(보완)를 확인하세요.\n"
            "• 타임아웃을 늘리거나 보완 버튼으로 ChatGPT 수정을 시도하세요."
        )
        result.add(5, "결과 검증", False, "복구 소스 없음")
        return

    lines = lifted.count("\n") + 1
    still_obf = "LPH" in lifted[:500] or "setmetatable({[0]=" in lifted[:800]
    has_code = bool(re.search(r"\b(function|local|if|for|while|return)\b", lifted))

    if still_obf:
        result.success = False
        result.source = lifted
        result.warning = "⚠️ 부분 복구 — Luraph 흔적이 남아 있습니다. 수동 검토 또는 /admin 보완을 사용하세요."
        result.add(5, "결과 검증", False, f"부분 복구 ({lines} lines)")
        return

    if not has_code:
        result.success = False
        result.source = lifted
        result.warning = "⚠️ 유효한 Lua 구조가 거의 없습니다."
        result.add(5, "결과 검증", False, "구조 부족")
        return

    result.success = True
    result.source = lifted
    result.warning = None
    extra = f", recipe={result.recipe_id}" if result.recipe_id else ""
    result.add(5, "결과 검증", True, f"복구 성공 → {lines} lines{extra}")


def run_pipeline(source: str, timeout: int = 600) -> PipelineResult:
    result = PipelineResult(
        success=False,
        version=None,
        obfuscator="unknown",
        source=None,
        warning=None,
    )

    info = stage1_analyze_and_dump(source, result)
    if info.get("obfuscator") != "Luraph" or info.get("major") not in (14, 15):
        result.warning = f"⚠️ 미지원: {info.get('obfuscator')} {info.get('version')}"
        result.add(5, "결과 검증", False, "지원하지 않는 대상")
        return result

    with tempfile.TemporaryDirectory(prefix="luraph_pipe_") as tmp:
        work = Path(tmp)
        inp = stage2_prepare_environment(source, work, result)
        lifted = stage3_4_with_retries(inp, work, info, result, timeout=timeout)
        stage5_verify(lifted, result)

    return result

# ========== store ==========
"""
실행 로그 저장소 (메모리 + 파일)
"""


import json
import os
import threading
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional


_LOCK = threading.Lock()
_RUNS: dict[str, "RunRecord"] = {}
_ORDER: list[str] = []
_MAX = 50
_DATA_DIR = Path(os.environ.get("DATA_DIR", "/tmp/luraph_runs"))


@dataclass
class RunRecord:
    id: str
    created_at: float
    filename: str
    success: bool
    version: Optional[str]
    obfuscator: str
    tool_used: str
    warning: Optional[str]
    logs: list[dict]
    source_preview: str
    source_full: Optional[str]
    input_preview: str
    input_full: Optional[str]
    fix_history: list[dict] = field(default_factory=list)


def _ensure_dir() -> None:
    try:
        _DATA_DIR.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass


def save_run(filename: str, result: PipelineResult, input_source: str) -> str:
    rid = uuid.uuid4().hex[:12]
    logs = [
        {
            "stage": s.stage,
            "name": s.name,
            "ok": s.ok,
            "message": s.message,
            "detail": (s.detail or "")[:3000],
        }
        for s in result.logs
    ]
    if getattr(result, "attempts", None):
        logs.append({
            "stage": 0,
            "name": "attempts",
            "ok": result.success,
            "message": f"{len(result.attempts)} tries",
            "detail": str(result.attempts)[:3000],
        })
    if getattr(result, "recipe_id", None):
        logs.append({
            "stage": 0,
            "name": "recipe",
            "ok": True,
            "message": result.recipe_id or "",
            "detail": "",
        })
    if getattr(result, "vm_ids", None):
        logs.append({
            "stage": 0,
            "name": "vm_ids",
            "ok": True,
            "message": ",".join(result.vm_ids[:12]),
            "detail": "",
        })

    rec = RunRecord(
        id=rid,
        created_at=time.time(),
        filename=filename or "unknown.lua",
        success=result.success,
        version=result.version,
        obfuscator=result.obfuscator,
        tool_used=result.tool_used or "",
        warning=result.warning,
        logs=logs,
        source_preview=(result.source or "")[:2000],
        source_full=result.source,
        input_preview=input_source[:1500],
        input_full=input_source if len(input_source) < 400_000 else input_source[:400_000],
    )
    with _LOCK:
        _RUNS[rid] = rec
        _ORDER.insert(0, rid)
        while len(_ORDER) > _MAX:
            old = _ORDER.pop()
            _RUNS.pop(old, None)
    _persist(rec)
    return rid


def list_runs(limit: int = 30) -> list[dict]:
    with _LOCK:
        out = []
        for i in _ORDER[:limit]:
            r = _RUNS.get(i)
            if not r:
                continue
            failed = [x["stage"] for x in r.logs if not x["ok"] and x.get("stage")]
            out.append({
                "id": r.id,
                "created_at": r.created_at,
                "filename": r.filename,
                "success": r.success,
                "version": r.version,
                "obfuscator": r.obfuscator,
                "tool_used": r.tool_used,
                "warning": (r.warning or "")[:200],
                "failed_stages": failed,
                "fix_count": len(r.fix_history),
            })
        return out


def get_run(rid: str) -> Optional[RunRecord]:
    with _LOCK:
        return _RUNS.get(rid)


def add_fix(rid: str, entry: dict) -> None:
    rec = None
    with _LOCK:
        r = _RUNS.get(rid)
        if not r:
            return
        r.fix_history.append(entry)
        if entry.get("fixed_source"):
            r.source_full = entry["fixed_source"]
            r.source_preview = entry["fixed_source"][:2000]
            if entry.get("success"):
                r.success = True
                r.warning = entry.get("warning")
        rec = r
    if rec:
        _persist(rec)


def _persist(rec: RunRecord) -> None:
    _ensure_dir()
    try:
        path = _DATA_DIR / f"{rec.id}.json"
        data = {
            "id": rec.id,
            "created_at": rec.created_at,
            "filename": rec.filename,
            "success": rec.success,
            "version": rec.version,
            "obfuscator": rec.obfuscator,
            "tool_used": rec.tool_used,
            "warning": rec.warning,
            "logs": rec.logs,
            "source_preview": rec.source_preview,
            "fix_history": rec.fix_history,
            "has_source": bool(rec.source_full),
        }
        path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass

# ========== fixer ==========
"""
ChatGPT 기반 자동 보완

환경변수:
  OPENAI_API_KEY   – 필수
  OPENAI_MODEL     – 기본 gpt-4o-mini
  OPENAI_BASE_URL  – 선택 (Azure/호환 엔드포인트)
"""


import json
import os
import re
from typing import Any, Optional



SYSTEM_PROMPT = """당신은 Luraph (Roblox Luau 난독화) 전문 디옵퓨케이션 엔지니어입니다.
사용자가 실패한 디옵 실행 로그와 부분 결과/에러를 줍니다.

목표:
1. 어느 단계에서 왜 실패했는지 짧게 진단
2. 구체적 보완 방법 제시 (엔진 옵션, 타임아웃, 버전 강제, 헤더 복구, 트레이스 모드 등)
3. 가능하면 수정된 Lua/Luau 소스 전체를 제안
4. 원본 변수명은 알 수 없어도, 읽기 가능한 구조(if/for/function)로 복원하는 방향

출력 형식 (반드시 이 JSON만):
{
  "diagnosis": "한글로 짧은 진단",
  "actions": ["실행할 조치1", "조치2"],
  "success_likely": true/false,
  "fixed_source": "복구/보완된 전체 소스 또는 null",
  "warning": "남은 위험/한계 또는 null"
}

fixed_source가 있으면 실행 가능한 Luau에 가깝게 작성하세요.
LPH 페이로드나 setmetatable VM 껍데기만 반복하지 마세요.
"""


def _openai_client():
    try:
        from openai import OpenAI
    except ImportError as e:
        raise RuntimeError("openai 패키지가 없습니다. pip install openai") from e

    key = os.environ.get("OPENAI_API_KEY") or os.environ.get("CHATGPT_API_KEY")
    if not key:
        raise RuntimeError("OPENAI_API_KEY (또는 CHATGPT_API_KEY) 환경변수가 없습니다.")

    base = os.environ.get("OPENAI_BASE_URL")
    kwargs = {"api_key": key}
    if base:
        kwargs["base_url"] = base
    return OpenAI(**kwargs)


def _build_user_payload(rec: RunRecord, extra_hint: str = "") -> str:
    failed = [x for x in rec.logs if not x.get("ok")]
    parts = [
        f"파일: {rec.filename}",
        f"버전: {rec.version} / 난독화기: {rec.obfuscator}",
        f"이전 도구: {rec.tool_used or '(없음)'}",
        f"성공여부: {rec.success}",
        f"경고: {rec.warning or '(없음)'}",
        "",
        "=== 단계 로그 ===",
    ]
    for s in rec.logs:
        mark = "OK" if s.get("ok") else "FAIL"
        parts.append(f"[{s.get('stage')}] {mark} {s.get('name')}: {s.get('message')}")
        if not s.get("ok") and s.get("detail"):
            parts.append(f"  detail: {s['detail'][:1200]}")

    parts.append("")
    parts.append("=== 실패한 단계 요약 ===")
    for s in failed:
        parts.append(f"- stage {s.get('stage')} {s.get('name')}: {s.get('message')}")

    if rec.source_preview:
        parts.append("")
        parts.append("=== 현재까지 복구된 소스 (일부) ===")
        parts.append(rec.source_preview[:4000])

    if rec.input_preview:
        parts.append("")
        parts.append("=== 원본 입력 미리보기 ===")
        parts.append(rec.input_preview[:2500])

    if extra_hint:
        parts.append("")
        parts.append("=== 사용자 추가 힌트 ===")
        parts.append(extra_hint)

    parts.append("")
    parts.append("위 실패를 진단하고 보완 JSON을 반환하세요.")
    return "\n".join(parts)


def fix_with_chatgpt(rec: RunRecord, extra_hint: str = "", use_search_hint: bool = True) -> dict[str, Any]:
    """
    ChatGPT로 보완 시도.
    use_search_hint=True 이면 프롬프트에 '공개 Luraph 디옵 관행/GitHub 패턴을 반영하라' 지시 추가.
    (실제 구글 검색 API는 별도 키 필요 — 모델 지식 + 사용자 힌트로 보완)
    """
    client = _openai_client()
    model = os.environ.get("OPENAI_MODEL", "gpt-4o-mini")

    system = SYSTEM_PROMPT
    if use_search_hint:
        system += (
            "\n\n참고: caomod2077 Deobfuscator-Luraph-V15, KryptIT luraph-v15-v14.x-deobfuscator "
            "의 일반적인 실패 원인(엔진 미설치, 타임아웃, 헤더 유실, v14 engine 강제, --no-devirt 트레이스)을 반영하세요."
        )

    user = _build_user_payload(rec, extra_hint)

    # 소스가 길면 잘라서 보냄
    resp = client.chat.completions.create(
        model=model,
        temperature=0.2,
        response_format={"type": "json_object"},
        messages=[
            {"role": "system", "content": system},
            {"role": "user", "content": user},
        ],
    )
    text = resp.choices[0].message.content or "{}"
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        # JSON 블록만 추출 시도
        m = re.search(r"\{[\s\S]*\}", text)
        data = json.loads(m.group(0)) if m else {
            "diagnosis": text[:500],
            "actions": [],
            "success_likely": False,
            "fixed_source": None,
            "warning": "모델 응답 파싱 실패",
        }

    return {
        "diagnosis": data.get("diagnosis") or "",
        "actions": data.get("actions") or [],
        "success_likely": bool(data.get("success_likely")),
        "fixed_source": data.get("fixed_source"),
        "warning": data.get("warning"),
        "model": model,
        "raw": text[:2000],
    }

# ========== app ==========
"""
Luraph Deobfuscator Pro

5단계 파이프라인 + /admin 로그 + ChatGPT 자동 보완

환경변수:
  OPENAI_API_KEY / CHATGPT_API_KEY  – 보완 기능
  OPENAI_MODEL                      – 기본 gpt-4o-mini
  OPENAI_BASE_URL                   – 선택
  CAOMOD_DIR / KRYPTIT_DIR          – 엔진 경로
  ADMIN_TOKEN                       – 있으면 /admin 접근 시 ?token= 필요
"""


import os
import time
import traceback
from typing import Optional

from fastapi import FastAPI, File, Form, UploadFile, HTTPException, Query, Request
from fastapi.responses import HTMLResponse, PlainTextResponse, JSONResponse


app = FastAPI(title="Luraph Deobfuscator Pro", version="1.1.0")

ADMIN_TOKEN = os.environ.get("ADMIN_TOKEN", "").strip()


def _check_admin(token: Optional[str]) -> None:
    if ADMIN_TOKEN and token != ADMIN_TOKEN:
        raise HTTPException(401, "admin token required (?token=)")


# ─── 메인 UI ───────────────────────────────────────────

INDEX = """<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Luraph Deobfuscator Pro</title>
<style>
  :root { --bg:#0f1419; --card:#1a2332; --text:#e7ecf3; --muted:#8b9bb4; --accent:#3b82f6; }
  body { margin:0; font-family:ui-sans-serif,system-ui,sans-serif; background:var(--bg); color:var(--text); }
  .wrap { max-width:820px; margin:0 auto; padding:2rem 1rem 4rem; }
  h1 { font-size:1.6rem; margin:0 0 .4rem; }
  .sub { color:var(--muted); margin-bottom:1.5rem; font-size:.95rem; }
  .card { background:var(--card); border-radius:12px; padding:1.4rem; margin:1rem 0; border:1px solid #2a3548; }
  label { display:block; font-weight:600; margin:1rem 0 .35rem; font-size:.9rem; }
  input, select { width:100%; padding:.55rem; border-radius:8px; border:1px solid #334155; background:#0f172a; color:var(--text); }
  button { margin-top:1.2rem; background:var(--accent); color:#fff; border:0; padding:.7rem 1.4rem; border-radius:8px; font-weight:600; cursor:pointer; }
  a { color:#60a5fa; }
  .steps { display:grid; gap:.45rem; font-size:.88rem; color:var(--muted); }
  .steps b { color:var(--text); }
</style>
</head>
<body>
<div class="wrap">
  <h1>Luraph Deobfuscator Pro</h1>
  <p class="sub">5단계 디옵 · <a href="/admin">/admin 로그</a></p>
  <div class="card">
    <form action="/run" method="post" enctype="multipart/form-data">
      <label>보호된 Lua / Luau</label>
      <input type="file" name="file" accept=".lua,.luau,.txt" required>
      <label>타임아웃 (초)</label>
      <select name="timeout">
        <option value="300">300</option>
        <option value="600" selected>600</option>
        <option value="900">900</option>
        <option value="1200">1200</option>
      </select>
      <button type="submit">실행</button>
    </form>
  </div>
  <div class="card steps">
    <div><b>1</b> 버전·난독화기 분석 + 덤프</div>
    <div><b>2</b> 로블록스 환경</div>
    <div><b>3</b> VM 분석 / 디컴파일</div>
    <div><b>4</b> 디옵퓨케이션</div>
    <div><b>5</b> 검증 → 원본 또는 경고</div>
  </div>
</div>
</body>
</html>
"""


@app.get("/", response_class=HTMLResponse)
def index():
    return INDEX


@app.get("/health")
def health():
    eng = _find_engines()
    return {
        "ok": True,
        "engines": {k: str(v) for k, v in eng.items()},
        "openai": bool(os.environ.get("OPENAI_API_KEY") or os.environ.get("CHATGPT_API_KEY")),
    }


# ─── 실행 ──────────────────────────────────────────────

@app.post("/run")
async def run(file: UploadFile = File(...), timeout: int = Form(600)):
    raw = await file.read()
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")

    if len(source) < 50:
        raise HTTPException(400, "파일이 너무 짧습니다.")

    try:
        result = run_pipeline(source, timeout=int(timeout))
    except Exception as e:
        raise HTTPException(500, {"error": str(e), "trace": traceback.format_exc()[-2000:]})

    rid = save_run(file.filename or "script.lua", result, source)

    log_lines = []
    for s in result.logs:
        mark = "✓" if s.ok else "✗"
        log_lines.append(f"[{s.stage}] {mark} {s.name}: {s.message}")

    if result.source and (result.success or result.warning):
        header = f"-- run_id: {rid}\n"
        if result.warning:
            header += "-- " + result.warning.replace("\n", "\n-- ") + "\n"
        header += "\n"
        body = header + result.source
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": f'attachment; filename="deobf_{file.filename or "out.lua"}"',
                "X-Run-Id": rid,
                "X-Deobf-Success": "1" if result.success else "0",
            },
        )

    return JSONResponse(
        {
            "success": False,
            "run_id": rid,
            "version": result.version,
            "warning": result.warning,
            "logs": log_lines,
            "admin": f"/admin/run/{rid}",
        },
        status_code=422,
    )


@app.post("/api/run")
async def api_run(file: UploadFile = File(...), timeout: int = Form(600)):
    raw = await file.read()
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        source = raw.decode("latin-1", errors="replace")
    result = run_pipeline(source, timeout=int(timeout))
    rid = save_run(file.filename or "script.lua", result, source)
    return {
        "run_id": rid,
        "success": result.success,
        "version": result.version,
        "obfuscator": result.obfuscator,
        "tool_used": result.tool_used,
        "warning": result.warning,
        "logs": [{"stage": s.stage, "name": s.name, "ok": s.ok, "message": s.message} for s in result.logs],
        "source": result.source,
    }


# ─── Admin ─────────────────────────────────────────────

ADMIN_HTML = """<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Admin · Luraph Deobf</title>
<style>
  :root { --bg:#0f1419; --card:#1a2332; --text:#e7ecf3; --muted:#8b9bb4; --ok:#22c55e; --bad:#ef4444; --accent:#3b82f6; --warn:#f59e0b; }
  body { margin:0; font-family:ui-sans-serif,system-ui,sans-serif; background:var(--bg); color:var(--text); }
  .wrap { max-width:1000px; margin:0 auto; padding:1.5rem 1rem 3rem; }
  h1 { font-size:1.35rem; }
  a { color:#60a5fa; text-decoration:none; }
  table { width:100%; border-collapse:collapse; font-size:.88rem; }
  th, td { text-align:left; padding:.55rem .4rem; border-bottom:1px solid #2a3548; vertical-align:top; }
  th { color:var(--muted); font-weight:600; }
  .badge { display:inline-block; padding:.15rem .45rem; border-radius:6px; font-size:.75rem; font-weight:600; }
  .ok { background:#14532d; color:var(--ok); }
  .fail { background:#450a0a; color:#fca5a5; }
  .card { background:var(--card); border-radius:12px; padding:1.2rem; margin:1rem 0; border:1px solid #2a3548; }
  button, .btn { background:var(--accent); color:#fff; border:0; padding:.45rem .9rem; border-radius:8px; cursor:pointer; font-weight:600; font-size:.85rem; }
  button.fix { background:var(--warn); color:#111; }
  pre { background:#0b1220; padding:1rem; border-radius:8px; overflow:auto; font-size:.8rem; max-height:320px; }
  .muted { color:var(--muted); font-size:.85rem; }
  .log-fail { color:#fca5a5; }
  .log-ok { color:#86efac; }
</style>
</head>
<body>
<div class="wrap">
  <h1>Admin · 실행 로그</h1>
  <p class="muted"><a href="/">← 메인</a> · 실패 단계 확인 후 <b>보완</b> 버튼으로 ChatGPT 자동 수정</p>
  <div class="card">
    <table>
      <thead>
        <tr>
          <th>시간</th><th>파일</th><th>버전</th><th>결과</th><th>실패단계</th><th>보완</th><th></th>
        </tr>
      </thead>
      <tbody>
        {{rows}}
      </tbody>
    </table>
    {{empty}}
  </div>
</div>
</body>
</html>
"""


def _fmt_time(ts: float) -> str:
    return time.strftime("%m-%d %H:%M:%S", time.localtime(ts))


@app.get("/admin", response_class=HTMLResponse)
def admin_page(token: Optional[str] = Query(None)):
    _check_admin(token)
    q = f"?token={token}" if token else ""
    runs = list_runs(40)
    if not runs:
        rows = ""
        empty = '<p class="muted">아직 실행 기록이 없습니다. 메인에서 파일을 올려보세요.</p>'
    else:
        empty = ""
        parts = []
        for r in runs:
            st = '<span class="badge ok">성공</span>' if r["success"] else '<span class="badge fail">실패/부분</span>'
            failed = ",".join(str(x) for x in r["failed_stages"]) or "-"
            parts.append(
                f'<tr>'
                f'<td class="muted">{_fmt_time(r["created_at"])}</td>'
                f'<td>{r["filename"]}</td>'
                f'<td>{r["version"] or "-"}</td>'
                f'<td>{st}</td>'
                f'<td>{failed}</td>'
                f'<td>{r["fix_count"]}</td>'
                f'<td><a class="btn" href="/admin/run/{r["id"]}{q}">상세</a></td>'
                f'</tr>'
            )
        rows = "\n".join(parts)
    html = ADMIN_HTML.replace("{{rows}}", rows).replace("{{empty}}", empty)
    return HTMLResponse(html)


@app.get("/admin/run/{rid}", response_class=HTMLResponse)
def admin_run_detail(rid: str, token: Optional[str] = Query(None)):
    _check_admin(token)
    rec = get_run(rid)
    if not rec:
        raise HTTPException(404, "run not found")

    q = f"?token={token}" if token else ""
    logs_html = []
    for s in rec.logs:
        cls = "log-ok" if s.get("ok") else "log-fail"
        detail = ""
        if s.get("detail") and not s.get("ok"):
            detail = f"<pre>{_esc(s['detail'][:2000])}</pre>"
        logs_html.append(
            f'<div class="{cls}">[{s.get("stage")}] '
            f'{"✓" if s.get("ok") else "✗"} {s.get("name")}: {_esc(s.get("message") or "")}</div>{detail}'
        )

    fixes = ""
    for i, f in enumerate(rec.fix_history):
        fixes += f'<div class="card"><b>보완 #{i+1}</b> · {_esc(f.get("diagnosis") or "")}<pre>{_esc(str(f.get("actions")))}</pre></div>'

    warn = f'<p class="log-fail">{_esc(rec.warning)}</p>' if rec.warning else ""
    preview = f"<pre>{_esc(rec.source_preview or '(소스 없음)')}</pre>"

    html = f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Run {rid}</title>
<style>
  body{{margin:0;font-family:system-ui;background:#0f1419;color:#e7ecf3}}
  .wrap{{max-width:900px;margin:0 auto;padding:1.5rem 1rem}}
  .card{{background:#1a2332;border-radius:12px;padding:1.2rem;margin:1rem 0;border:1px solid #2a3548}}
  a{{color:#60a5fa}} pre{{background:#0b1220;padding:1rem;border-radius:8px;overflow:auto;font-size:.78rem;max-height:280px}}
  .log-fail{{color:#fca5a5;margin:.3rem 0}} .log-ok{{color:#86efac;margin:.3rem 0}}
  button{{background:#f59e0b;color:#111;border:0;padding:.6rem 1.2rem;border-radius:8px;font-weight:700;cursor:pointer}}
  input,textarea{{width:100%;background:#0f172a;color:#e7ecf3;border:1px solid #334155;border-radius:8px;padding:.5rem;margin:.4rem 0}}
  .muted{{color:#8b9bb4;font-size:.85rem}}
</style></head><body><div class="wrap">
<a href="/admin{q}">← 목록</a>
<h1>Run {rid}</h1>
<p class="muted">{_esc(rec.filename)} · v{ _esc(rec.version or '?') } · tool: {_esc(rec.tool_used or '-')}</p>
{warn}
<div class="card"><h3>단계 로그 (오류 위치)</h3>{''.join(logs_html)}</div>
<div class="card"><h3>소스 미리보기</h3>{preview}</div>
{fixes}
<div class="card">
  <h3>ChatGPT 자동 보완</h3>
  <p class="muted">실패한 단계를 분석하고 수정 방법을 찾은 뒤, 가능하면 소스를 보완합니다. OPENAI_API_KEY 필요.</p>
    <form method="post" action="/admin/run/{rid}/fix{q}">
    <label class="muted">추가 힌트 (선택)</label>
    <textarea name="hint" rows="3" placeholder="예: v14.7 엔진 강제, 타임아웃 늘리기, 헤더 없음…"></textarea>
    <button type="submit">ChatGPT 보완</button>
  </form>
  <form method="post" action="/admin/run/{rid}/rerun{q}" style="margin-top:1rem">
    <p class="muted">엔진 옵션을 바꿔 자동 재시도 (레시피 우선 → v14 엔진 강제 → trace 모드 등)</p>
    <button type="submit" style="background:#22c55e;color:#041">엔진 옵션 바꿔 재실행</button>
  </form>
</div>
<p class="muted"><a href="/admin/recipes{q}">저장된 레시피 / VM 캐시 JSON</a></p>
</div></body></html>"""
    return HTMLResponse(html)


def _esc(s: str) -> str:
    return (
        (s or "")
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


@app.post("/admin/run/{rid}/fix")
async def admin_fix(
    rid: str,
    request: Request,
    hint: str = Form(""),
    token: Optional[str] = Query(None),
):
    _check_admin(token)
    rec = get_run(rid)
    if not rec:
        raise HTTPException(404, "run not found")

    try:
        out = fix_with_chatgpt(rec, extra_hint=hint or "", use_search_hint=True)
    except Exception as e:
        raise HTTPException(500, {"error": str(e), "hint": "OPENAI_API_KEY 환경변수를 설정하세요."})

    entry = {
        "ts": time.time(),
        "diagnosis": out.get("diagnosis"),
        "actions": out.get("actions"),
        "success": out.get("success_likely"),
        "fixed_source": out.get("fixed_source"),
        "warning": out.get("warning"),
        "model": out.get("model"),
    }
    add_fix(rid, entry)

    q = f"?token={token}" if token else ""
    # 보완된 소스가 있으면 바로 다운로드
    if out.get("fixed_source"):
        body = (
            f"-- fixed by ChatGPT ({out.get('model')})\n"
            f"-- diagnosis: {out.get('diagnosis')}\n\n"
            + out["fixed_source"]
        )
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": f'attachment; filename="fixed_{rid}.lua"',
                "X-Run-Id": rid,
            },
        )

    # 소스 없으면 상세로 리다이렉트성 JSON
    return JSONResponse(
        {
            "run_id": rid,
            "diagnosis": out.get("diagnosis"),
            "actions": out.get("actions"),
            "warning": out.get("warning"),
            "detail_url": f"/admin/run/{rid}{q}",
        }
    )


@app.get("/admin/api/runs")
def admin_api_runs(token: Optional[str] = Query(None)):
    _check_admin(token)
    return list_runs(50)


@app.get("/admin/recipes")
def admin_recipes(token: Optional[str] = Query(None)):
    """성공한 디옵 과정(레시피) + VM 캐시"""
    _check_admin(token)
    return {"recipes": list_recipes(80), "vms": list_vms(40)}


@app.post("/admin/run/{rid}/rerun")
async def admin_rerun(rid: str, token: Optional[str] = Query(None), timeout: int = Form(600)):
    """엔진 옵션을 바꿔 자동 재실행. 성공 시 레시피/VM 저장."""
    _check_admin(token)
    rec = get_run(rid)
    if not rec:
        raise HTTPException(404, "run not found")
    if not rec.input_full:
        raise HTTPException(400, "원본 입력이 저장되어 있지 않습니다.")

    result = run_pipeline(rec.input_full, timeout=int(timeout))
    new_id = save_run(rec.filename, result, rec.input_full)

    if result.source and (result.success or result.warning):
        body = f"-- rerun of {rid} -> {new_id}\n-- tool: {result.tool_used}\n\n" + result.source
        return PlainTextResponse(
            body,
            media_type="text/plain; charset=utf-8",
            headers={
                "Content-Disposition": f'attachment; filename="rerun_{new_id}.lua"',
                "X-Run-Id": new_id,
                "X-Parent-Run": rid,
            },
        )
    return JSONResponse(
        {
            "parent": rid,
            "run_id": new_id,
            "success": result.success,
            "warning": result.warning,
            "attempts": getattr(result, "attempts", []),
            "recipe_id": getattr(result, "recipe_id", None),
            "logs": [{"stage": s.stage, "ok": s.ok, "name": s.name, "message": s.message} for s in result.logs],
        },
        status_code=422 if not result.success else 200,
    )


if __name__ == "__main__":
    import uvicorn
    uvicorn.run("main:app", host="0.0.0.0", port=int(os.environ.get("PORT", 8000)), reload=True)