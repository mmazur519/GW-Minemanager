"""Save Editor backend and chunk-local water removal for Groundwork Simulator."""

from __future__ import annotations

import bisect
import collections
import copy
import datetime
import hashlib
import json
import math
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

import msgpack
import zstandard


def _gw():
    mod = sys.modules.get("groundwork_live_map")
    if mod is not None and hasattr(mod, "read_latest_commit"):
        return mod
    main_mod = sys.modules.get("__main__")
    if main_mod is not None and hasattr(main_mod, "read_latest_commit"):
        return main_mod
    import groundwork_live_map as gw
    return gw


EXT_CAMPAIGN = "groundwork-simulator-campaign-v1"
BIG_LIMIT = 8_000_000
DIFFICULTIES = ["Easy", "Normal", "Realistic", "Creative"]
CATEGORY_NAMES = {
    0: "Contract Income",
    2: "Gold Sold",
    3: "Sold Machines",
    4: "New Machines",
    5: "Machine Rental",
    6: "Fuel Cost",
    7: "Payroll",
    8: "Maintenance",
    9: "Tax",
    10: "Bank Proceeds",
    11: "Bank Repayments",
    12: "Machine Transport",
}

MACH_FIELDS = (
    ("Fuel (%)", ("fuel_fraction",), "float", 100.0),
    ("Payload (m3)", ("payload_m3",), "float", 1.0),
    ("Position X", ("translation", 0), "float", 1.0),
    ("Position Y (height)", ("translation", 1), "float", 1.0),
    ("Position Z", ("translation", 2), "float", 1.0),
    ("Heading (rad)", ("heading",), "float", 1.0),
    ("Light mode", ("vehicle_light_mode",), "int", 1.0),
    ("Retired", ("retired",), "bool", 1.0),
    ("Hired", ("hired",), "bool", 1.0),
    ("Parking brake", ("parking_brake",), "bool", 1.0),
    ("Off-road flag", ("off_road",), "bool", 1.0),
    ("Attachment attached", ("attachment_attached",), "bool", 1.0),
    ("Tree thumb fitted", ("tree_thumb_fitted",), "bool", 1.0),
    ("Grading bucket", ("grading_bucket",), "bool", 1.0),
    ("Stone bucket", ("stone_bucket",), "bool", 1.0),
    ("Hydraulic hammer", ("hydraulic_hammer",), "bool", 1.0),
    ("Paving enabled", ("paving_enabled",), "bool", 1.0),
    ("Roller compaction", ("roller_compaction_enabled",), "bool", 1.0),
)

_MACH_FIELD_BY_LABEL = {f[0]: f for f in MACH_FIELDS}
_MACH_FIELD_BY_PATH = {".".join(str(p) for p in f[1]): f for f in MACH_FIELDS}
_MACH_FIELD_BY_LEAF = {
    f[1][0]: f for f in MACH_FIELDS if len(f[1]) == 1
}

_SLOT_RE = re.compile(r"^slot-(\d+)\.groundwork-simulator$")
_BAK_SLOT_RE = re.compile(r"^(slot-\d+\.groundwork-simulator)\.")
_CHUNK_SIZE = 65536
_COMMIT_MAGIC = b"GWCOMMIT"


class F32(float):
    """Float subclass preserving MessagePack float32 (0xca) encoding."""

    __slots__ = ()


# ---------------------------------------------------------------------------
# Lossless MessagePack Codec & Value Helpers
# ---------------------------------------------------------------------------


def _mp_decode_seq(buf: bytes | bytearray | memoryview, pos: int, n: int) -> tuple[list, int]:
    out: list = []
    append = out.append
    for _ in range(n):
        v, pos = mp_decode(buf, pos)
        append(v)
    return out, pos


def _mp_decode_map(buf: bytes | bytearray | memoryview, pos: int, n: int) -> tuple[dict, int]:
    out: dict = {}
    for _ in range(n):
        k, pos = mp_decode(buf, pos)
        v, pos = mp_decode(buf, pos)
        out[k] = v
    return out, pos


def mp_decode(buf: bytes | bytearray | memoryview, pos: int = 0) -> tuple[object, int]:
    """Decode one MessagePack value from buf at pos, preserving F32 vs float64."""
    b = buf[pos]
    pos += 1
    if b <= 0x7F:
        return b, pos
    if b >= 0xE0:
        return b - 256, pos
    if 0x80 <= b <= 0x8F:
        return _mp_decode_map(buf, pos, b & 0x0F)
    if 0x90 <= b <= 0x9F:
        return _mp_decode_seq(buf, pos, b & 0x0F)
    if 0xA0 <= b <= 0xBF:
        n = b & 0x1F
        return bytes(buf[pos : pos + n]).decode("utf-8", errors="replace"), pos + n

    if b == 0xC0:
        return None, pos
    if b == 0xC2:
        return False, pos
    if b == 0xC3:
        return True, pos
    if b == 0xC4:
        n = buf[pos]
        pos += 1
        return bytes(buf[pos : pos + n]), pos + n
    if b == 0xC5:
        n = struct.unpack_from(">H", buf, pos)[0]
        pos += 2
        return bytes(buf[pos : pos + n]), pos + n
    if b == 0xC6:
        n = struct.unpack_from(">I", buf, pos)[0]
        pos += 4
        return bytes(buf[pos : pos + n]), pos + n
    if b == 0xC7:
        n = buf[pos]
        ext_type = struct.unpack_from("b", buf, pos + 1)[0]
        pos += 2
        return msgpack.ExtType(ext_type, bytes(buf[pos : pos + n])), pos + n
    if b == 0xC8:
        n = struct.unpack_from(">H", buf, pos)[0]
        ext_type = struct.unpack_from("b", buf, pos + 2)[0]
        pos += 3
        return msgpack.ExtType(ext_type, bytes(buf[pos : pos + n])), pos + n
    if b == 0xC9:
        n = struct.unpack_from(">I", buf, pos)[0]
        ext_type = struct.unpack_from("b", buf, pos + 4)[0]
        pos += 5
        return msgpack.ExtType(ext_type, bytes(buf[pos : pos + n])), pos + n
    if b == 0xCA:
        return F32(struct.unpack_from(">f", buf, pos)[0]), pos + 4
    if b == 0xCB:
        return float(struct.unpack_from(">d", buf, pos)[0]), pos + 8
    if b == 0xCC:
        return buf[pos], pos + 1
    if b == 0xCD:
        return struct.unpack_from(">H", buf, pos)[0], pos + 2
    if b == 0xCE:
        return struct.unpack_from(">I", buf, pos)[0], pos + 4
    if b == 0xCF:
        return struct.unpack_from(">Q", buf, pos)[0], pos + 8
    if b == 0xD0:
        return struct.unpack_from(">b", buf, pos)[0], pos + 1
    if b == 0xD1:
        return struct.unpack_from(">h", buf, pos)[0], pos + 2
    if b == 0xD2:
        return struct.unpack_from(">i", buf, pos)[0], pos + 4
    if b == 0xD3:
        return struct.unpack_from(">q", buf, pos)[0], pos + 8
    if 0xD4 <= b <= 0xD8:
        n = 1 << (b - 0xD4)
        ext_type = struct.unpack_from("b", buf, pos)[0]
        pos += 1
        return msgpack.ExtType(ext_type, bytes(buf[pos : pos + n])), pos + n
    if b == 0xD9:
        n = buf[pos]
        pos += 1
        return bytes(buf[pos : pos + n]).decode("utf-8", errors="replace"), pos + n
    if b == 0xDA:
        n = struct.unpack_from(">H", buf, pos)[0]
        pos += 2
        return bytes(buf[pos : pos + n]).decode("utf-8", errors="replace"), pos + n
    if b == 0xDB:
        n = struct.unpack_from(">I", buf, pos)[0]
        pos += 4
        return bytes(buf[pos : pos + n]).decode("utf-8", errors="replace"), pos + n
    if b == 0xDC:
        n = struct.unpack_from(">H", buf, pos)[0]
        return _mp_decode_seq(buf, pos + 2, n)
    if b == 0xDD:
        n = struct.unpack_from(">I", buf, pos)[0]
        return _mp_decode_seq(buf, pos + 4, n)
    if b == 0xDE:
        n = struct.unpack_from(">H", buf, pos)[0]
        return _mp_decode_map(buf, pos + 2, n)
    if b == 0xDF:
        n = struct.unpack_from(">I", buf, pos)[0]
        return _mp_decode_map(buf, pos + 4, n)
    raise ValueError(f"Unsupported MessagePack tag 0x{b:02x} at offset {pos - 1}")


def _mp_encode_into(val: object, out: list[bytes]) -> None:
    if val is None:
        out.append(b"\xc0")
    elif isinstance(val, bool):
        out.append(b"\xc3" if val else b"\xc2")
    elif isinstance(val, F32):
        out.append(b"\xca" + struct.pack(">f", val))
    elif isinstance(val, float):
        out.append(b"\xcb" + struct.pack(">d", val))
    elif isinstance(val, int):
        if 0 <= val <= 0x7F:
            out.append(bytes((val,)))
        elif -32 <= val < 0:
            out.append(bytes((val & 0xFF,)))
        elif 0 <= val <= 0xFF:
            out.append(bytes((0xCC, val)))
        elif 0 <= val <= 0xFFFF:
            out.append(b"\xcd" + struct.pack(">H", val))
        elif 0 <= val <= 0xFFFFFFFF:
            out.append(b"\xce" + struct.pack(">I", val))
        elif 0 <= val <= 0xFFFFFFFFFFFFFFFF:
            out.append(b"\xcf" + struct.pack(">Q", val))
        elif -128 <= val < 0:
            out.append(b"\xd0" + struct.pack(">b", val))
        elif -32768 <= val < 0:
            out.append(b"\xd1" + struct.pack(">h", val))
        elif -2147483648 <= val < 0:
            out.append(b"\xd2" + struct.pack(">i", val))
        else:
            out.append(b"\xd3" + struct.pack(">q", val))
    elif isinstance(val, str):
        raw = val.encode("utf-8")
        n = len(raw)
        if n <= 31:
            out.append(bytes((0xA0 | n,)))
        elif n <= 0xFF:
            out.append(bytes((0xD9, n)))
        elif n <= 0xFFFF:
            out.append(b"\xda" + struct.pack(">H", n))
        else:
            out.append(b"\xdb" + struct.pack(">I", n))
        out.append(raw)
    elif isinstance(val, (bytes, bytearray)):
        raw = bytes(val)
        n = len(raw)
        if n <= 0xFF:
            out.append(bytes((0xC4, n)))
        elif n <= 0xFFFF:
            out.append(b"\xc5" + struct.pack(">H", n))
        else:
            out.append(b"\xc6" + struct.pack(">I", n))
        out.append(raw)
    elif isinstance(val, msgpack.ExtType):
        data = val.data
        n = len(data)
        code = struct.pack("b", val.code)
        fix_map = {1: 0xD4, 2: 0xD5, 4: 0xD6, 8: 0xD7, 16: 0xD8}
        if n in fix_map:
            out.append(bytes((fix_map[n],)) + code + data)
        elif n <= 0xFF:
            out.append(bytes((0xC7, n)) + code + data)
        elif n <= 0xFFFF:
            out.append(b"\xc8" + struct.pack(">H", n) + code + data)
        else:
            out.append(b"\xc9" + struct.pack(">I", n) + code + data)
    elif isinstance(val, (list, tuple)):
        n = len(val)
        if n <= 15:
            out.append(bytes((0x90 | n,)))
        elif n <= 0xFFFF:
            out.append(b"\xdc" + struct.pack(">H", n))
        else:
            out.append(b"\xdd" + struct.pack(">I", n))
        for item in val:
            _mp_encode_into(item, out)
    elif isinstance(val, dict):
        n = len(val)
        if n <= 15:
            out.append(bytes((0x80 | n,)))
        elif n <= 0xFFFF:
            out.append(b"\xde" + struct.pack(">H", n))
        else:
            out.append(b"\xdf" + struct.pack(">I", n))
        for k, v in val.items():
            _mp_encode_into(k, out)
            _mp_encode_into(v, out)
    else:
        raise TypeError(f"Unsupported type for MessagePack encoding: {type(val).__name__}")


def mp_encode(val: object) -> bytes:
    """Encode val to MessagePack bytes, preserving F32 (0xca) vs float64 (0xcb)."""
    out: list[bytes] = []
    _mp_encode_into(val, out)
    return b"".join(out)


def mp_skip(buf: bytes | bytearray | memoryview, pos: int, n_cells: int = 0) -> int:
    """Advance pos past one MessagePack item without allocating Python objects."""
    stack = [1]
    buf_len = len(buf)
    while stack:
        stack[-1] -= 1
        if stack[-1] == 0:
            stack.pop()
        b = buf[pos]
        pos += 1
        if b <= 0x7F or b >= 0xE0 or b in (0xC0, 0xC2, 0xC3):
            continue
        if 0xA0 <= b <= 0xBF:
            pos += b & 0x1F
        elif 0x80 <= b <= 0x8F:
            n = b & 0x0F
            if n:
                stack.append(n * 2)
        elif 0x90 <= b <= 0x9F:
            n = b & 0x0F
            if n:
                stack.append(n)
        elif b == 0xCA or b == 0xCE or b == 0xD2:
            pos += 4
        elif b == 0xCB or b == 0xCF or b == 0xD3:
            pos += 8
        elif b == 0xCC or b == 0xD0:
            pos += 1
        elif b == 0xCD or b == 0xD1:
            pos += 2
        elif b == 0xC4 or b == 0xD9:
            pos += 1 + buf[pos]
        elif b == 0xC5 or b == 0xDA:
            pos += 2 + struct.unpack_from(">H", buf, pos)[0]
        elif b == 0xC6 or b == 0xDB:
            pos += 4 + struct.unpack_from(">I", buf, pos)[0]
        elif b == 0xC7:
            pos += 2 + buf[pos]
        elif b == 0xC8:
            pos += 3 + struct.unpack_from(">H", buf, pos)[0]
        elif b == 0xC9:
            pos += 5 + struct.unpack_from(">I", buf, pos)[0]
        elif 0xD4 <= b <= 0xD8:
            pos += 1 + (1 << (b - 0xD4))
        elif b == 0xDC:
            n = struct.unpack_from(">H", buf, pos)[0]
            pos += 2
            if n_cells and n == n_cells and pos + n * 5 <= buf_len and buf[pos] == 0xCA and buf[pos + (n - 1) * 5] == 0xCA:
                pos += n * 5
            elif n:
                stack.append(n)
        elif b == 0xDD:
            n = struct.unpack_from(">I", buf, pos)[0]
            pos += 4
            if n_cells and n == n_cells and pos + n * 5 <= buf_len and buf[pos] == 0xCA and buf[pos + (n - 1) * 5] == 0xCA:
                pos += n * 5
            elif n:
                stack.append(n)
        elif b == 0xDE:
            n = struct.unpack_from(">H", buf, pos)[0]
            pos += 2
            if n:
                stack.append(n * 2)
        elif b == 0xDF:
            n = struct.unpack_from(">I", buf, pos)[0]
            pos += 4
            if n:
                stack.append(n * 2)
        else:
            raise ValueError(f"Unsupported MessagePack tag 0x{b:02x} at offset {pos - 1}")
    return pos


def like(old: object, val: object) -> object:
    """Coerce val to match the exact scalar representation of old."""
    if isinstance(old, bool):
        if isinstance(val, str):
            return val.strip().lower() in ("true", "1", "yes", "on")
        return bool(val)
    if isinstance(old, F32):
        return F32(float(val))
    if isinstance(old, float):
        return float(val)
    if isinstance(old, int):
        return int(round(float(val)))
    return val


def type_name(v: object) -> str:
    """Return human-readable MessagePack/Python type tag."""
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "bool"
    if isinstance(v, F32):
        return "f32"
    if isinstance(v, float):
        return "f64"
    if isinstance(v, int):
        return "int"
    if isinstance(v, str):
        return "str"
    if isinstance(v, (bytes, bytearray)):
        return "bytes"
    if isinstance(v, list):
        return "array"
    if isinstance(v, dict):
        return "map"
    return type(v).__name__


def fmt_val(v: object) -> str:
    """Format a scalar value concisely for UI display."""
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, F32):
        return f"{v:.6g}" if math.isfinite(v) else str(v)
    if isinstance(v, float):
        return f"{v:.6g}" if math.isfinite(v) else str(v)
    if isinstance(v, int):
        return str(v)
    if isinstance(v, (bytes, bytearray)):
        return f"<{len(v)} bytes>"
    return str(v)


def summary_val(v: object) -> str:
    """Return a short summary string for any node in the raw tree browser."""
    if isinstance(v, dict):
        return f"{{map: {len(v)} keys}}"
    if isinstance(v, list):
        return f"[array: {len(v)} items]"
    if isinstance(v, (bytes, bytearray)):
        return f"<{len(v)} bytes>"
    if isinstance(v, str):
        return v[:80] + ("..." if len(v) > 80 else "")
    return fmt_val(v)


def _raw_edit_val(v: object) -> str | None:
    if isinstance(v, (dict, list)):
        return None
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, F32):
        return f"{v:.7g}" if math.isfinite(v) else str(v)
    if isinstance(v, float):
        return f"{v:.15g}" if math.isfinite(v) else str(v)
    if isinstance(v, int):
        return str(v)
    if isinstance(v, (bytes, bytearray)):
        return f"<{len(v)} bytes>"
    return str(v)


def _json_safe(v: object) -> object:
    if v is None or isinstance(v, (bool, str)):
        return v
    if isinstance(v, float):
        return float(v) if math.isfinite(v) else None
    if isinstance(v, int):
        return int(v)
    if isinstance(v, (bytes, bytearray)):
        return f"<{len(v)} bytes>"
    if isinstance(v, (list, tuple)):
        return [_json_safe(x) for x in v]
    if isinstance(v, dict):
        return {str(k): _json_safe(val) for k, val in v.items()}
    return str(v)


# ---------------------------------------------------------------------------
# Game Guard, slots.ron, & editor-backups/
# ---------------------------------------------------------------------------


def is_game_running() -> bool:
    """Return True if Groundwork Simulator (game.exe) is currently running."""
    try:
        kwargs: dict = {"capture_output": True, "text": True, "timeout": 5}
        if os.name == "nt":
            kwargs["creationflags"] = 0x08000000
        proc = subprocess.run(
            ["tasklist", "/FI", "IMAGENAME eq game.exe", "/NH"],
            **kwargs,
        )
        return "game.exe" in (proc.stdout or "").lower()
    except Exception:
        return False


def slot_number_from_name(slot_name: str) -> int | None:
    """Extract integer slot number from 'slot-XX.groundwork-simulator'."""
    m = _SLOT_RE.match(slot_name or "")
    return int(m.group(1)) if m else None


def _find_ron_slot_blocks(text: str) -> list[tuple[int, int, int]]:
    """Find (start, end, slot_no) spans of SaveSlotEntry blocks in slots.ron."""
    blocks: list[tuple[int, int, int]] = []
    n = len(text)
    i = 0
    stack: list[int] = []
    slot_pat = re.compile(r"(?<![A-Za-z0-9_])slot(?:_number|_index)?\s*:\s*(\d+)")

    while i < n:
        ch = text[i]
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            end = text.find("*/", i + 2)
            i = n if end == -1 else end + 2
            continue
        if ch == "(":
            stack.append(i)
        elif ch == ")" and stack:
            start = stack.pop()
            end = i + 1
            # Match blocks that directly represent a single slot entry (not the outer container).
            inner = text[start:end]
            if "slots:" not in inner and "slots :" not in inner:
                m = slot_pat.search(inner)
                if m:
                    blocks.append((start, end, int(m.group(1))))
        i += 1
    return blocks


def _unescape_ron_str(s: str) -> str:
    return (
        s.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\r", "\r")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def _escape_ron_str(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\r", "\\r")
        .replace("\n", "\\n")
        .replace("\t", "\\t")
    )


def read_slot_names(slots_dir: Path) -> dict[int, str]:
    """Read {slot_no: save_name} from slots.ron if present."""
    ron_path = Path(slots_dir) / "slots.ron"
    if not ron_path.is_file():
        return {}
    text = ron_path.read_text(encoding="utf-8", errors="replace")
    name_pat = re.compile(r'(?<![A-Za-z0-9_])(?:save_name|display_name)\s*:\s*"((?:[^"\\]|\\.)*)"')
    names: dict[int, str] = {}
    for s, e, slot_no in _find_ron_slot_blocks(text):
        m = name_pat.search(text[s:e])
        if m:
            names[slot_no] = _unescape_ron_str(m.group(1))
    return names


def update_slot_index(
    slots_dir: Path,
    slot_no: int,
    save_name: str | None = None,
    difficulty: str | None = None,
    play_time: float | None = None,
) -> None:
    """Update a SaveSlotEntry block in slots.ron cleanly if slots.ron exists."""
    ron_path = Path(slots_dir) / "slots.ron"
    if not ron_path.is_file():
        return
    text = ron_path.read_text(encoding="utf-8", errors="replace")
    target = None
    for s, e, sno in _find_ron_slot_blocks(text):
        if sno == int(slot_no):
            target = (s, e)
            break
    if target is None:
        return

    s, e = target
    block = text[s:e]
    if save_name is not None:
        escaped = _escape_ron_str(str(save_name))
        block = re.sub(
            r'((?<![A-Za-z0-9_])(?:save_name|display_name)\s*:\s*)"(?:[^"\\]|\\.)*"',
            lambda m: f'{m.group(1)}"{escaped}"',
            block,
            count=1,
        )
    if difficulty is not None:
        diff_str = str(difficulty)
        block = re.sub(
            r'((?<![A-Za-z0-9_])difficulty\s*:\s*)(?:"(?:[^"\\]|\\.)*"|[A-Za-z0-9_:]+)',
            lambda m: (
                f'{m.group(1)}"{_escape_ron_str(diff_str)}"'
                if m.group(0)[len(m.group(1)) :].startswith('"')
                else f"{m.group(1)}{diff_str}"
            ),
            block,
            count=1,
        )
    if play_time is not None:
        pt_val = f"{float(play_time):.2f}"
        block = re.sub(
            r"((?<![A-Za-z0-9_])play_time(?:_seconds)?\s*:\s*)[0-9eE.+_-]+",
            lambda m: f"{m.group(1)}{pt_val}",
            block,
            count=1,
        )

    new_text = text[:s] + block + text[e:]
    if new_text != text:
        tmp_path = ron_path.with_name(ron_path.name + ".tmp")
        tmp_path.write_text(new_text, encoding="utf-8")
        os.replace(tmp_path, ron_path)


def list_backups(slots_dir: Path) -> list[dict]:
    """List *.bak files in slots_dir/editor-backups sorted newest-first by name."""
    bdir = Path(slots_dir) / "editor-backups"
    if not bdir.is_dir():
        return []
    files = sorted((p for p in bdir.glob("*.bak") if p.is_file()), key=lambda p: p.name, reverse=True)
    return [{"name": p.name, "size_mb": round(p.stat().st_size / 1e6, 2)} for p in files]


def create_editor_backup(save_path: Path) -> str:
    """Create a timestamped backup in save_path.parent/editor-backups and return its filename."""
    save_path = Path(save_path)
    bdir = save_path.parent / "editor-backups"
    bdir.mkdir(parents=True, exist_ok=True)
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    bak_name = f"{save_path.name}.{stamp}.bak"
    bak_path = bdir / bak_name
    counter = 1
    while bak_path.exists():
        bak_name = f"{save_path.name}.{stamp}-{counter}.bak"
        bak_path = bdir / bak_name
        counter += 1
    shutil.copy2(save_path, bak_path)

    ron_path = save_path.parent / "slots.ron"
    if ron_path.is_file():
        shutil.copy2(ron_path, bdir / f"slots.ron.{stamp}.bak")
    return bak_name


def restore_backup(
    slots_dir: Path,
    backup_name: str,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Atomically restore an editor backup over its corresponding save slot."""
    slots_dir = Path(slots_dir)
    if (
        not isinstance(backup_name, str)
        or not backup_name
        or "/" in backup_name
        or "\\" in backup_name
        or ".." in backup_name
        or not backup_name.endswith(".bak")
        or "slots.ron" in backup_name
    ):
        raise ValueError("Invalid backup filename.")

    m = _BAK_SLOT_RE.match(backup_name)
    if not m:
        raise ValueError("Backup filename does not reference a valid save slot.")
    slot_name = m.group(1)

    bdir = (slots_dir / "editor-backups").resolve()
    bak_path = (bdir / backup_name).resolve()
    if bak_path.parent != bdir or not bak_path.is_file():
        raise ValueError(f"Backup not found: {backup_name}")

    root = slots_dir.resolve()
    target_path = (root / slot_name).resolve()
    if target_path.parent != root:
        raise ValueError("Invalid target slot path.")

    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before restoring a backup.")

    if run_backup_fn:
        run_backup_fn()

    if target_path.exists():
        stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
        bdir.mkdir(parents=True, exist_ok=True)
        pre_bak = bdir / f"{slot_name}.{stamp}.pre-restore.bak"
        shutil.copy2(target_path, pre_bak)

    tmp_path = target_path.with_name(target_path.name + ".tmp")
    try:
        shutil.copyfile(bak_path, tmp_path)
        with open(tmp_path, "r+b") as tf:
            tf.flush()
            os.fsync(tf.fileno())
        os.replace(tmp_path, target_path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    return {"ok": True, "restored_slot": slot_name, "backup_name": backup_name}


# ---------------------------------------------------------------------------
# SaveEditorState (6-Page Editor Backend)
# ---------------------------------------------------------------------------


def _write_commit_chunks(out_f, raw_bytes: bytes, cctx: zstandard.ZstdCompressor, cur_off: int) -> tuple[list[dict], int]:
    """Compress raw_bytes into CHUNK_SIZE chunks, append to out_f, and return manifest entries."""
    chunks: list[dict] = []
    for pos in range(0, len(raw_bytes), _CHUNK_SIZE):
        part = raw_bytes[pos : pos + _CHUNK_SIZE]
        comp = cctx.compress(part)
        out_f.write(comp)
        chunks.append({
            "offset": cur_off,
            "length": len(comp),
            "decoded": len(part),
            "encoded": len(part),
            "raw_hash": list(hashlib.sha256(part).digest()),
            "compressed_hash": list(hashlib.sha256(comp).digest()),
            "base": None,
        })
        cur_off += len(comp)
    return chunks, cur_off


def _write_manifest_and_footer(out_f, manifest: dict, manifest_off: int, new_seq: int) -> None:
    _gw().write_commit_manifest_and_footer(out_f, manifest, manifest_off, new_seq)


class SaveEditorState:
    """In-memory editing session for a Groundwork Simulator save file."""

    def __init__(self, save_path: Path) -> None:
        self.save_path = Path(save_path)
        self.manifest: dict = {}
        self.meta_idx: dict = {}
        self.seq: int = 0
        self.key_spans: dict[str, tuple[int, int]] = {}
        self.order: list[str] = []
        self.section_sizes: dict[str, int] = {}
        self.campaign: dict | None = None
        self.cache: dict[str, object] = {}
        self.dirty_world: set[str] = set()
        self.ext_dirty: bool = False
        self.meta_dirty: bool = False
        self.pending_slot: dict[str, object] = {}
        self.reload()

    def reload(self) -> None:
        """Load commit manifest, section spans/sizes, and campaign extension from disk."""
        gw = _gw()
        with open(self.save_path, "rb") as f:
            manifest, _, _, _, seq = gw.read_latest_commit(f)
            meta_idx = gw.load_metadata_index(f, manifest)

        self.manifest = manifest
        self.meta_idx = meta_idx
        self.seq = int(seq)
        self.key_spans = meta_idx["spans"]
        self.order = list(self.key_spans.keys())
        self.section_sizes = dict(meta_idx["sizes"])

        self.campaign = None
        exts = manifest.get("extensions", {})
        if isinstance(exts, dict) and EXT_CAMPAIGN in exts:
            raw_ext = exts[EXT_CAMPAIGN]
            if isinstance(raw_ext, (bytes, bytearray, list, tuple, memoryview)):
                self.campaign = json.loads(bytes(raw_ext).decode("utf-8"))
            elif isinstance(raw_ext, str):
                self.campaign = json.loads(raw_ext)

        self.cache = {}
        self.dirty_world = set()
        self.ext_dirty = False
        self.meta_dirty = False
        self.pending_slot = {}

    def section_editable(self, k: str) -> bool:
        return k in self.key_spans and self.section_sizes.get(k, 0) <= BIG_LIMIT

    def get_section(self, key: str):
        """Return lossless-decoded section value, caching on first access."""
        if key in self.cache:
            return self.cache[key]
        if key not in self.key_spans:
            raise ValueError(f"Save section not found: {key}")
        if not self.section_editable(key):
            raise ValueError(f"Section '{key}' ({self.section_sizes[key]:,} bytes) exceeds BIG_LIMIT.")
        gw = _gw()
        with open(self.save_path, "rb") as f:
            payload = gw.read_section_raw(f, self.manifest, self.meta_idx, key)
        _, pos = mp_decode(payload, 0)
        val, _ = mp_decode(payload, pos)
        self.cache[key] = val
        return val

    def _opt_section(self, key: str):
        if not self.section_editable(key):
            return None
        return self.get_section(key)

    def touch_world(self, key: str) -> None:
        self.dirty_world.add(key)

    def touch_ext(self) -> None:
        self.ext_dirty = True

    def is_dirty(self) -> bool:
        return bool(self.dirty_world or self.ext_dirty or self.meta_dirty or self.pending_slot)

    def _funds_dict(self) -> dict | None:
        if not isinstance(self.campaign, dict):
            return None
        if isinstance(self.campaign.get("funds"), dict):
            return self.campaign["funds"]
        if "opening_balance_eur" in self.campaign or "ledger_postings" in self.campaign:
            return self.campaign
        return None

    def balance(self) -> int | None:
        """Compute opening_balance_eur + sum of ledger_postings."""
        funds = self._funds_dict()
        if funds is None:
            return None
        opening = int(round(float(funds.get("opening_balance_eur", 0) or 0)))
        postings = funds.get("ledger_postings") or []
        total = opening
        for p in postings:
            if isinstance(p, dict):
                total += int(round(float(p.get("amount_eur", p.get("amount", 0)) or 0)))
        return total

    def _fleet_labels(self) -> dict[str, str]:
        labels: dict[str, str] = {}
        af = self._opt_section("authored_fleet")
        if isinstance(af, dict):
            recs = af.get("records", [])
            if isinstance(recs, dict):
                recs = list(recs.values())
            if isinstance(recs, list):
                for rec in recs:
                    if isinstance(rec, dict) and rec.get("id") and rec.get("label"):
                        labels[str(rec["id"])] = str(rec["label"])
        return labels

    def get_editor_overview(self) -> dict:
        """Build a JSON-safe overview dictionary covering all 6 editor pages."""
        # 1. Money
        funds = self._funds_dict()
        money: dict[str, object] = {
            "available": funds is not None,
            "balance": self.balance(),
            "category_names": CATEGORY_NAMES,
            "opening_balance_eur": None,
            "loans": [],
            "ledger_postings": [],
            "funds_stats": {},
        }
        if funds is not None:
            money["opening_balance_eur"] = _json_safe(funds.get("opening_balance_eur", 0))
            loans = funds.get("loans")
            if isinstance(loans, list):
                money["loans"] = _json_safe(loans)
            postings = []
            for i, p in enumerate(funds.get("ledger_postings") or []):
                if isinstance(p, dict):
                    row = _json_safe(p)
                    cat = p.get("category")
                    row["idx"] = i
                    if "day_number" not in row and "day" in row:
                        row["day_number"] = row["day"]
                    if isinstance(cat, int):
                        row["category_name"] = CATEGORY_NAMES.get(cat, f"Category {cat}")
                    postings.append(row)
            money["ledger_postings"] = postings
            fuel_d = funds.get("fuel") if isinstance(funds.get("fuel"), dict) else {}
            gold_d = funds.get("gold") if isinstance(funds.get("gold"), dict) else {}
            clk_d = funds.get("clock") if isinstance(funds.get("clock"), dict) else {}
            money["funds_stats"] = {
                "fuel_litres": _json_safe(fuel_d.get("litres")),
                "fuel_cost_eur": _json_safe(fuel_d.get("cost_eur")),
                "gold_grams": _json_safe(gold_d.get("grams")),
                "gold_revenue_eur": _json_safe(gold_d.get("revenue_eur")),
                "elapsed_real_seconds": _json_safe(clk_d.get("elapsed_real_seconds")),
                "wake_hour": _json_safe(clk_d.get("wake_hour")),
                "speed_index": _json_safe(clk_d.get("speed_index")),
            }

        # 2. Fleet
        fleet_labels = self._fleet_labels()
        machines_out = []
        raw_machines = self._opt_section("machines")
        if isinstance(raw_machines, list):
            for idx, m in enumerate(raw_machines):
                if not isinstance(m, dict):
                    continue
                mid = str(m.get("id") or "")
                label = m.get("display_name") or m.get("name") or fleet_labels.get(mid) or mid or f"Machine #{idx + 1}"
                field_vals: dict[str, object] = {}
                for fname, fpath, _, scale in MACH_FIELDS:
                    cur: object = m
                    ok = True
                    for step in fpath:
                        if isinstance(cur, dict) and step in cur:
                            cur = cur[step]
                        elif isinstance(cur, list) and isinstance(step, int) and 0 <= step < len(cur):
                            cur = cur[step]
                        else:
                            ok = False
                            break
                    if ok:
                        if scale != 1.0 and isinstance(cur, (int, float)) and not isinstance(cur, bool):
                            val = float(cur) * scale
                            field_vals[fname] = round(val, 4) if math.isfinite(val) else None
                        else:
                            field_vals[fname] = _json_safe(cur)
                machines_out.append({
                    "idx": idx,
                    "id": mid,
                    "name": str(label),
                    "fields": field_vals,
                    "retired": bool(m.get("retired", False)),
                    "hired": bool(m.get("hired", False)),
                    "fuel_pct": field_vals.get("Fuel (%)"),
                    "translation": _json_safe(m.get("translation")),
                    "heading": _json_safe(m.get("heading")),
                })

        trailers_out = []
        ll = self._opt_section("low_loaders")
        if isinstance(ll, dict):
            for idx, t in enumerate(ll.get("trailers") or []):
                if isinstance(t, dict):
                    trailers_out.append({
                        "idx": idx,
                        "id": _json_safe(t.get("id")),
                        "name": str(t.get("label") or t.get("name") or t.get("id") or f"Trailer #{idx + 1}"),
                        "fuel_litres": _json_safe(t.get("fuel_litres")),
                    })

        authored_out = []
        af = self._opt_section("authored_fleet")
        if isinstance(af, dict):
            recs = af.get("records", [])
            items = list(recs.items()) if isinstance(recs, dict) else list(enumerate(recs or []))
            for rk, rec in items:
                if isinstance(rec, dict):
                    authored_out.append({
                        "idx": _json_safe(rk),
                        "id": _json_safe(rec.get("id")),
                        "label": str(rec.get("label") or rec.get("id") or rk),
                        "owned": bool(rec.get("owned", False)),
                        "prototypeId": _json_safe(rec.get("prototypeId")),
                    })

        fleet = {
            "active_machine": _json_safe(self._opt_section("active_machine")),
            "machines": machines_out,
            "trailers": trailers_out,
            "authored_records": authored_out,
            "mach_fields": [
                {"label": lbl, "key": ".".join(str(p) for p in path), "path": list(path), "kind": kind, "scale": scale}
                for lbl, path, kind, scale in MACH_FIELDS
            ],
        }

        # 3. World & Player
        ops = self._opt_section("operators")
        ops_count = len(ops) if isinstance(ops, (dict, list)) else 0
        world = {
            "player": _json_safe(self._opt_section("player")),
            "operators_count": ops_count,
            "tick": _json_safe(self._opt_section("tick")),
            "elapsed_simulation_seconds": _json_safe(self._opt_section("elapsed_simulation_seconds")),
            "paused": _json_safe(self._opt_section("paused")),
            "difficulty": _json_safe(self._opt_section("session_difficulty")),
            "difficulties": DIFFICULTIES,
            "soil_settings": _json_safe(self._opt_section("soil_settings")),
            "site": _json_safe(self._opt_section("site")),
            "geology": _json_safe(self._opt_section("geology")),
            "seed": _json_safe(self._opt_section("seed")),
        }

        # 4. Gold
        gc = self._opt_section("gold_cleanup")
        mt = self._opt_section("mobile_trommels")
        wps = self._opt_section("wash_plants")
        gold = {
            "pallets": _json_safe(gc.get("pallets", []) if isinstance(gc, dict) else []),
            "ledger": _json_safe(gc.get("ledger", []) if isinstance(gc, dict) else []),
            "trommels": _json_safe(mt.get("trommels", []) if isinstance(mt, dict) else []),
            "wash_plants": _json_safe(wps if isinstance(wps, list) else []),
        }

        # 5. Save Info
        slot_no = slot_number_from_name(self.save_path.name)
        slot_names = read_slot_names(self.save_path.parent)
        meta = self.manifest.get("metadata") if isinstance(self.manifest.get("metadata"), dict) else {}
        display_name = meta.get("display_name")
        slot_save_name = self.pending_slot.get("save_name")
        if slot_save_name is None and slot_no is not None:
            slot_save_name = slot_names.get(slot_no, "")
        play_time = self.pending_slot.get("play_time")
        if play_time is None:
            play_time = meta.get("play_time_seconds", world["elapsed_simulation_seconds"])

        fmt_ver, fmt_label = _gw().describe_save_format(self.manifest)
        info = {
            "path": str(self.save_path),
            "slot_name": self.save_path.name,
            "slot_number": slot_no,
            "display_name": _json_safe(display_name),
            "slot_save_name": _json_safe(slot_save_name),
            "play_time_seconds": _json_safe(play_time),
            "save_format_version": fmt_ver,
            "save_format_label": fmt_label,
            "commit_seq": self.seq,
            "baseline": _json_safe(self.manifest.get("baseline", "")),
            "metadata": _json_safe(meta),
            "file_size_mb": round(self.save_path.stat().st_size / 1e6, 2) if self.save_path.is_file() else 0.0,
            "has_campaign": isinstance(self.campaign, dict),
            "sections": [
                {"name": k, "size_bytes": self.section_sizes[k], "editable": self.section_editable(k)}
                for k in self.order
            ],
            "backups": list_backups(self.save_path.parent),
        }

        # 6. Raw Roots
        raw_roots = []
        if isinstance(self.campaign, dict):
            raw_roots.append({
                "key": "__campaign__",
                "label": "Campaign JSON",
                "type": "map",
                "size_bytes": len(json.dumps(self.campaign, separators=(",", ":"))),
                "editable": True,
            })
        for k in self.order:
            raw_roots.append({
                "key": k,
                "label": k,
                "size_bytes": self.section_sizes[k],
                "editable": self.section_editable(k),
            })

        return {
            "ok": True,
            "game_running": is_game_running(),
            "dirty": self.is_dirty(),
            "slot_name": self.save_path.name,
            "commit_seq": self.seq,
            "money": money,
            "fleet": fleet,
            "world": world,
            "gold": gold,
            "info": info,
            "raw_roots": raw_roots,
        }

    # --- Action handlers ---------------------------------------------------

    def _require_funds(self) -> dict:
        funds = self._funds_dict()
        if funds is None:
            raise ValueError("Campaign funds data is not present in this save.")
        return funds

    def _postings_sum(self, funds: dict) -> int:
        total = 0
        for p in funds.get("ledger_postings") or []:
            if isinstance(p, dict):
                total += int(round(float(p.get("amount_eur", p.get("amount", 0)) or 0)))
        return total

    def _update_dict_fields(self, obj: dict, fields: dict, allowed: set[str] | None = None) -> None:
        for k, v in fields.items():
            if k in ("action", "idx"):
                continue
            if allowed is not None and k not in allowed:
                continue
            if k in obj:
                if isinstance(obj[k], list) and isinstance(v, list) and len(obj[k]) == len(v):
                    obj[k] = [like(old_el, new_el) for old_el, new_el in zip(obj[k], v)]
                else:
                    obj[k] = like(obj[k], v)
            elif allowed is not None:
                obj[k] = v

    def _apply_money(self, action: str, data: dict) -> None:
        funds = self._require_funds()
        if action == "money_set":
            target = int(round(float(data.get("amount", data.get("balance", data.get("value", 0))))))
            funds["opening_balance_eur"] = target - self._postings_sum(funds)
        elif action == "money_add":
            delta = int(round(float(data.get("amount", data.get("delta", 0)))))
            cur_open = int(round(float(funds.get("opening_balance_eur", 0) or 0)))
            funds["opening_balance_eur"] = cur_open + delta
        elif action == "clear_loans":
            if isinstance(funds.get("loans"), list):
                funds["loans"] = []
        elif action == "funds_update":
            fields = data.get("fields", data)
            nested_map = {
                "fuel_litres": ("fuel", "litres"),
                "fuel_cost_eur": ("fuel", "cost_eur"),
                "gold_grams": ("gold", "grams"),
                "gold_revenue_eur": ("gold", "revenue_eur"),
                "elapsed_real_seconds": ("clock", "elapsed_real_seconds"),
                "wake_hour": ("clock", "wake_hour"),
                "speed_index": ("clock", "speed_index"),
            }
            for k, v in fields.items():
                if v is None or v == "":
                    continue
                if k in nested_map:
                    sec_k, leaf_k = nested_map[k]
                    sub = funds.get(sec_k)
                    if isinstance(sub, dict) and leaf_k in sub:
                        sub[leaf_k] = like(sub[leaf_k], v)
        elif action == "ledger_update":
            postings = funds.get("ledger_postings") or []
            idx = int(data["idx"])
            entry = postings[idx]
            fields = data.get("fields", data)
            self._update_dict_fields(entry, fields)
        elif action == "ledger_add":
            postings = funds.setdefault("ledger_postings", [])
            amount = int(round(float(data.get("amount_eur", data.get("amount", 0)))))
            cat = int(data.get("category", 0))
            day_no = int(data.get("day_number", data.get("day", 1)))
            new_entry: dict[str, object] = {
                "day_number": day_no,
                "category": cat,
                "amount_eur": amount,
            }
            if postings and isinstance(postings[0], dict) and "factory_material_sale" in postings[0]:
                new_entry["factory_material_sale"] = False
            postings.append(new_entry)
        elif action == "ledger_delete":
            postings = funds.get("ledger_postings") or []
            idx = int(data["idx"])
            postings.pop(idx)
        self.touch_ext()

    def _apply_fleet(self, action: str, data: dict) -> None:
        if action == "refuel_all":
            if self.section_editable("machines"):
                machines = self.get_section("machines")
                if isinstance(machines, list):
                    for m in machines:
                        if isinstance(m, dict):
                            old = m.get("fuel_fraction", F32(1.0))
                            m["fuel_fraction"] = like(old, 1.0)
                    self.touch_world("machines")
            if self.section_editable("low_loaders"):
                ll = self.get_section("low_loaders")
                if isinstance(ll, dict):
                    for t in ll.get("trailers") or []:
                        if isinstance(t, dict) and "fuel_litres" in t:
                            old = t["fuel_litres"]
                            t["fuel_litres"] = like(old, max(float(old), 500.0))
                    self.touch_world("low_loaders")
        elif action == "refill_trailers":
            ll = self.get_section("low_loaders")
            if isinstance(ll, dict):
                for t in ll.get("trailers") or []:
                    if isinstance(t, dict):
                        old = t.get("fuel_litres", F32(500.0))
                        t["fuel_litres"] = like(old, 500.0)
                self.touch_world("low_loaders")
        elif action == "machine_update":
            machines = self.get_section("machines")
            idx = int(data["idx"])
            m = machines[idx]
            fields = data.get("fields", {})
            for fk, raw_val in fields.items():
                spec = (
                    _MACH_FIELD_BY_LABEL.get(fk)
                    or _MACH_FIELD_BY_PATH.get(fk)
                    or _MACH_FIELD_BY_LEAF.get(fk)
                )
                if spec is None:
                    raise ValueError(f"Unknown machine field: {fk!r}")
                _, path, kind, scale = spec
                val = raw_val
                if kind in ("float", "int") and scale != 1.0:
                    val = float(raw_val) / scale
                parent: object = m
                for step in path[:-1]:
                    parent = parent[step]
                leaf = path[-1]
                if isinstance(parent, dict):
                    old = parent.get(leaf)
                    if old is None:
                        default = F32(0.0) if kind == "float" else (False if kind == "bool" else 0)
                        parent[leaf] = like(default, val)
                    else:
                        parent[leaf] = like(old, val)
                elif isinstance(parent, list):
                    parent[leaf] = like(parent[leaf], val)
            self.touch_world("machines")
        elif action == "fleet_toggle_owned":
            af = self.get_section("authored_fleet")
            recs = af["records"]
            idx = data["idx"]
            rec = recs[int(idx)] if isinstance(recs, list) else (recs[idx] if idx in recs else recs[str(idx)])
            rec["owned"] = not bool(rec.get("owned", False))
            self.touch_world("authored_fleet")
        elif action == "fleet_own_all":
            af = self.get_section("authored_fleet")
            recs = af["records"]
            seq = recs.values() if isinstance(recs, dict) else recs
            for rec in seq:
                if isinstance(rec, dict):
                    rec["owned"] = True
            self.touch_world("authored_fleet")

    def _apply_world(self, action: str, data: dict) -> None:
        if action == "player_update":
            fields = data.get("fields", data)
            player = self.get_section("player")
            if isinstance(player, dict):
                self._update_dict_fields(player, fields)
                self.touch_world("player")
            if self.section_editable("operators"):
                ops = self.get_section("operators")
                seq = ops.values() if isinstance(ops, dict) else (ops if isinstance(ops, list) else [])
                changed_ops = False
                for op in seq:
                    if isinstance(op, dict) and isinstance(op.get("player"), dict):
                        self._update_dict_fields(op["player"], fields)
                        changed_ops = True
                if changed_ops:
                    self.touch_world("operators")
        elif action == "clock_update":
            for key in ("tick", "elapsed_simulation_seconds", "paused"):
                if key in data and data[key] is not None and self.section_editable(key):
                    old = self.get_section(key)
                    self.cache[key] = like(old, data[key])
                    self.touch_world(key)
        elif action == "difficulty_update":
            level = str(data.get("level", ""))
            if level not in DIFFICULTIES:
                raise ValueError(f"Invalid difficulty {level!r}; expected one of {DIFFICULTIES}")
            if self.section_editable("session_difficulty"):
                old = self.get_section("session_difficulty")
                if isinstance(old, str):
                    self.cache["session_difficulty"] = level
                elif isinstance(old, dict):
                    for dk in ("level", "difficulty", "name"):
                        if dk in old:
                            old[dk] = level
                self.touch_world("session_difficulty")
            if isinstance(self.campaign, dict) and "difficulty" in self.campaign:
                self.campaign["difficulty"] = level
                self.touch_ext()
            self.pending_slot["difficulty"] = level
        elif action == "soil_update":
            soil = self.get_section("soil_settings")
            if isinstance(soil, dict):
                self._update_dict_fields(soil, data.get("fields", data))
                self.touch_world("soil_settings")

    def _apply_gold(self, action: str, data: dict) -> None:
        if action == "gold_multiply":
            factor = float(data["factor"])
            if not math.isfinite(factor) or factor < 0:
                raise ValueError("Gold multiply factor must be a non-negative finite number.")
            if self.section_editable("gold_cleanup"):
                gc = self.get_section("gold_cleanup")
                if isinstance(gc, dict):
                    for p in gc.get("pallets") or []:
                        if isinstance(p, dict) and isinstance(p.get("concentrate"), dict):
                            conc = p["concentrate"]
                            for k, v in conc.items():
                                if "gold" in str(k).lower() and isinstance(v, (int, float)) and not isinstance(v, bool):
                                    conc[k] = like(v, float(v) * factor)
                    self.touch_world("gold_cleanup")
            if self.section_editable("wash_plants"):
                wps = self.get_section("wash_plants")
                if isinstance(wps, list):
                    for wp in wps:
                        if isinstance(wp, dict) and "recovered_gold_grams" in wp:
                            old = wp["recovered_gold_grams"]
                            wp["recovered_gold_grams"] = like(old, float(old) * factor)
                    self.touch_world("wash_plants")
            if self.section_editable("mobile_trommels"):
                mt = self.get_section("mobile_trommels")
                if isinstance(mt, dict):
                    for tr in mt.get("trommels") or []:
                        if isinstance(tr, dict):
                            for k in ("recovered_gold_grams", "gold_grams"):
                                if k in tr and isinstance(tr[k], (int, float)) and not isinstance(tr[k], bool):
                                    tr[k] = like(tr[k], float(tr[k]) * factor)
                    self.touch_world("mobile_trommels")
        elif action == "gold_pallet_update":
            gc = self.get_section("gold_cleanup")
            pallet = gc["pallets"][int(data["idx"])]
            fields = data.get("fields", data)
            if "washed_fraction" in fields:
                old = pallet.get("washed_fraction", F32(0.0))
                pallet["washed_fraction"] = like(old, fields["washed_fraction"])
            conc = pallet.get("concentrate")
            if isinstance(conc, dict):
                conc_fields = fields.get("concentrate") if isinstance(fields.get("concentrate"), dict) else fields
                self._update_dict_fields(conc, conc_fields, allowed=set(conc.keys()))
            self.touch_world("gold_cleanup")
        elif action == "gold_trommel_update":
            mt = self.get_section("mobile_trommels")
            tr = mt["trommels"][int(data["idx"])]
            self._update_dict_fields(tr, data.get("fields", data))
            self.touch_world("mobile_trommels")
        elif action == "gold_wash_plant_update":
            wps = self.get_section("wash_plants")
            wp = wps[int(data["idx"])]
            self._update_dict_fields(wp, data.get("fields", data))
            self.touch_world("wash_plants")
        elif action == "gold_ledger_update":
            gc = self.get_section("gold_cleanup")
            entry = gc["ledger"][int(data["idx"])]
            self._update_dict_fields(entry, data.get("fields", data))
            self.touch_world("gold_cleanup")

    def _apply_meta(self, data: dict) -> None:
        meta = self.manifest.setdefault("metadata", {})
        if "display_name" in data and data["display_name"] is not None:
            meta["display_name"] = str(data["display_name"])
            self.meta_dirty = True
        if "play_time_seconds" in data and data["play_time_seconds"] is not None:
            pt = int(round(float(data["play_time_seconds"])))
            meta["play_time_seconds"] = pt
            self.pending_slot["play_time"] = pt
            self.meta_dirty = True
        if "slot_save_name" in data and data["slot_save_name"] is not None:
            sn = str(data["slot_save_name"]).strip()
            if sn:
                self.pending_slot["save_name"] = sn
                self.meta_dirty = True

    def apply_action(self, action: str, data: dict | None = None) -> dict:
        """Apply a structured editor action and return the updated editor overview."""
        data = data or {}
        if action in ("money_set", "money_add", "clear_loans", "funds_update", "ledger_update", "ledger_add", "ledger_delete"):
            self._apply_money(action, data)
        elif action in ("refuel_all", "refill_trailers", "machine_update", "fleet_toggle_owned", "fleet_own_all"):
            self._apply_fleet(action, data)
        elif action in ("player_update", "clock_update", "difficulty_update", "soil_update"):
            self._apply_world(action, data)
        elif action in ("gold_multiply", "gold_pallet_update", "gold_trommel_update", "gold_wash_plant_update", "gold_ledger_update"):
            self._apply_gold(action, data)
        elif action == "meta_update":
            self._apply_meta(data)
        else:
            raise ValueError(f"Unknown editor action: {action!r}")
        return self.get_editor_overview()

    # --- Raw Tree Editor ---------------------------------------------------

    def _raw_root(self, section: str):
        if section == "__campaign__":
            if not isinstance(self.campaign, dict):
                raise ValueError("Campaign extension data is not present in this save.")
            return self.campaign
        return self.get_section(section)

    def _raw_step(self, node: object, key: object):
        if isinstance(node, dict):
            if key in node:
                return key
            if isinstance(key, str):
                try:
                    ik = int(key)
                    if ik in node:
                        return ik
                except ValueError:
                    pass
            elif isinstance(key, int) and not isinstance(key, bool):
                sk = str(key)
                if sk in node:
                    return sk
            raise KeyError(f"Map key not found: {key!r}")
        if isinstance(node, list):
            idx = int(key)
            if 0 <= idx < len(node):
                return idx
            raise IndexError(f"Array index out of range: {idx}")
        raise ValueError(f"Cannot traverse into {type_name(node)}")

    def _raw_navigate(self, section: str, path: list):
        node = self._raw_root(section)
        for step in path:
            node = node[self._raw_step(node, step)]
        return node

    def _touch_raw_section(self, section: str) -> None:
        if section == "__campaign__":
            self.touch_ext()
        else:
            self.touch_world(section)

    def _parse_raw_scalar(self, text: str, old: object, is_campaign: bool = False) -> object:
        s = text.strip()
        if s == "null":
            return None
        if s == "true":
            return True
        if s == "false":
            return False
        if isinstance(old, str):
            try:
                float(s)
            except ValueError:
                return text
            return text
        if isinstance(old, F32):
            val = float(s)
            return val if is_campaign else F32(val)
        if isinstance(old, float):
            return float(s)
        if isinstance(old, int) and not isinstance(old, bool):
            try:
                return int(s)
            except ValueError:
                return int(round(float(s)))
        try:
            return int(s)
        except ValueError:
            pass
        try:
            return float(s)
        except ValueError:
            return text

    def raw_children(self, section: str, path: list) -> dict:
        """List up to 1500 direct children of the node at (section, path)."""
        node = self._raw_navigate(section, path)
        if isinstance(node, dict):
            items = list(node.items())
        elif isinstance(node, list):
            items = list(enumerate(node))
        else:
            raise ValueError(f"Node of type {type_name(node)} has no children.")
        total = len(items)
        children = []
        for k, v in items[:1500]:
            key_out = k if isinstance(k, (str, int)) and not isinstance(k, bool) else str(k)
            children.append({
                "key": key_out,
                "key_is_int": isinstance(k, int) and not isinstance(k, bool),
                "summary": summary_val(v),
                "type": type_name(v),
                "expandable": isinstance(v, (dict, list)) and len(v) > 0,
                "editable": not isinstance(v, (dict, list)),
                "edit_val": _raw_edit_val(v),
            })
        return {"ok": True, "children": children, "total": total, "truncated": max(0, total - 1500)}

    def raw_search(self, query: str) -> list[dict]:
        """Case-insensitive substring search across campaign and editable sections (max 400 hits)."""
        q = (query or "").strip().lower()
        if not q:
            return []
        skip_secs = {"trees", "rocks", "parcels"}
        roots: list[tuple[str, object]] = []
        if isinstance(self.campaign, dict):
            roots.append(("__campaign__", self.campaign))
        for k in self.order:
            if k not in skip_secs and self.section_editable(k):
                roots.append((k, self.get_section(k)))

        results: list[dict] = []
        for sec, root in roots:
            stack: list[tuple[list, object]] = [([], root)]
            while stack:
                path, node = stack.pop()
                if isinstance(node, dict):
                    items = list(node.items())
                    for k, v in reversed(items):
                        cp = [*path, k]
                        if q in str(k).lower() or (not isinstance(v, (dict, list)) and q in fmt_val(v).lower()):
                            results.append({
                                "section": sec,
                                "path": [_json_safe(p) for p in cp],
                                "path_str": ".".join(str(p) for p in cp),
                                "summary": summary_val(v),
                                "type": type_name(v),
                            })
                            if len(results) >= 400:
                                return results
                        if isinstance(v, (dict, list)):
                            stack.append((cp, v))
                elif isinstance(node, list):
                    for idx in range(len(node) - 1, -1, -1):
                        v = node[idx]
                        cp = [*path, idx]
                        if not isinstance(v, (dict, list)) and q in fmt_val(v).lower():
                            results.append({
                                "section": sec,
                                "path": cp,
                                "path_str": ".".join(str(p) for p in cp),
                                "summary": summary_val(v),
                                "type": type_name(v),
                            })
                            if len(results) >= 400:
                                return results
                        if isinstance(v, (dict, list)):
                            stack.append((cp, v))
        return results

    def raw_set(self, section: str, path: list, text: str) -> None:
        """Set a scalar value at (section, path) preserving existing numeric/string types."""
        is_camp = section == "__campaign__"
        if not path:
            if is_camp:
                raise ValueError("Cannot replace root campaign map with a scalar.")
            old = self._raw_root(section)
            if isinstance(old, (dict, list)):
                raise ValueError("Cannot replace container section with a scalar.")
            self.cache[section] = self._parse_raw_scalar(text, old, is_campaign=False)
            self.touch_world(section)
            return

        parent = self._raw_navigate(section, path[:-1])
        k = self._raw_step(parent, path[-1])
        old = parent[k]
        if isinstance(old, (dict, list)):
            raise ValueError("Cannot overwrite map/array node via raw_set.")
        if isinstance(old, (bytes, bytearray)):
            raise ValueError("Cannot edit binary bytes node via raw_set.")
        parent[k] = self._parse_raw_scalar(text, old, is_campaign=is_camp)
        self._touch_raw_section(section)

    def raw_delete(self, section: str, path: list) -> None:
        """Delete a key or list index at (section, path)."""
        if not path:
            raise ValueError("Cannot delete a root section.")
        parent = self._raw_navigate(section, path[:-1])
        k = self._raw_step(parent, path[-1])
        del parent[k]
        self._touch_raw_section(section)

    def raw_add(self, section: str, path: list, key: str, value) -> None:
        """Add a key to a dict or append an item to a list at (section, path)."""
        target = self._raw_navigate(section, path)
        is_camp = section == "__campaign__"
        if isinstance(value, str):
            stripped = value.strip()
            if (stripped.startswith("{") and stripped.endswith("}")) or (stripped.startswith("[") and stripped.endswith("]")):
                parsed = json.loads(stripped)
            else:
                parsed = self._parse_raw_scalar(value, None, is_campaign=is_camp)
        else:
            parsed = value

        if isinstance(target, dict):
            add_key: object = key
            if isinstance(key, str) and target and all(isinstance(tk, int) and not isinstance(tk, bool) for tk in target):
                try:
                    add_key = int(key)
                except ValueError:
                    pass
            target[add_key] = parsed
        elif isinstance(target, list):
            target.append(parsed)
        else:
            raise ValueError(f"Cannot add child to {type_name(target)}.")
        self._touch_raw_section(section)

    # --- Atomic Commit -----------------------------------------------------

    def commit_edits(self, target_save: Path, run_backup_fn, check_game: bool = True) -> dict:
        """Persist dirty sections/extensions atomically with backups and readback verification."""
        target_save = Path(target_save)
        if check_game and is_game_running():
            raise RuntimeError("Groundwork Simulator is running. Quit the game before writing a save.")
        if not self.is_dirty():
            return {"ok": True, "changed": False, "commit_seq": self.seq, "target_name": target_save.name}

        backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
        bak_src = target_save if target_save.is_file() else self.save_path
        ed_bak = create_editor_backup(bak_src)

        gw = _gw()
        manifest = copy.deepcopy(self.manifest)
        encoded_dirty: dict[str, bytes] = {}
        for k in self.dirty_world:
            encoded_dirty[k] = mp_encode(k) + mp_encode(self.cache[k])

        ext_bytes: bytes | None = None
        if self.ext_dirty and self.campaign is not None:
            ext_bytes = json.dumps(self.campaign, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
            manifest.setdefault("extensions", {})[EXT_CAMPAIGN] = list(ext_bytes)

        target_save.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = target_save.with_name(target_save.name + ".tmp")
        cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
        new_seq = self.seq + 1

        try:
            shutil.copyfile(self.save_path, tmp_path)
            with open(self.save_path, "rb") as src_f, open(tmp_path, "r+b") as out_f:
                out_f.seek(0, os.SEEK_END)
                cur_off = out_f.tell()
                cur_off = gw.apply_section_replacements(
                    out_f, src_f, manifest, self.meta_idx, encoded_dirty, cctx, cur_off
                )
                _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

            with open(tmp_path, "rb") as vf:
                v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
                if v_seq != new_seq:
                    raise ValueError(f"Commit sequence mismatch: {v_seq} != {new_seq}")
                v_meta_idx = gw.load_metadata_index(vf, v_man)
                v_spans = v_meta_idx["spans"]
                for k, expected in encoded_dirty.items():
                    v_raw = gw.read_section_raw(vf, v_man, v_meta_idx, k, verify_hash=True)
                    if v_raw != expected:
                        raise ValueError(f"Readback verification failed for section '{k}'.")
                if ext_bytes is not None:
                    v_ext = v_man.get("extensions", {}).get(EXT_CAMPAIGN)
                    if bytes(v_ext) != ext_bytes:
                        raise ValueError("Readback verification failed for campaign extension.")

            os.replace(tmp_path, target_save)
        except Exception:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
            raise

        if self.pending_slot:
            sno = slot_number_from_name(target_save.name)
            if sno is not None:
                update_slot_index(
                    target_save.parent,
                    sno,
                    save_name=self.pending_slot.get("save_name"),
                    difficulty=self.pending_slot.get("difficulty"),
                    play_time=self.pending_slot.get("play_time"),
                )

        self.save_path = target_save
        self.manifest = manifest
        self.meta_idx = v_meta_idx
        self.seq = new_seq
        self.key_spans = v_spans
        self.order = list(v_spans.keys())
        self.section_sizes = dict(v_meta_idx["sizes"])
        self.dirty_world.clear()
        self.ext_dirty = False
        self.meta_dirty = False
        self.pending_slot.clear()

        return {
            "ok": True,
            "changed": True,
            "commit_seq": new_seq,
            "target_name": target_save.name,
            "backup": backup_info,
            "editor_backup": ed_bak,
        }


# ---------------------------------------------------------------------------
# Fast Chunk-Local Area Water Removal & Soil Inspection / Editing
# ---------------------------------------------------------------------------


SOIL_F32_SPECS: dict[str, tuple[float, float]] = {
    "loose_depth": (0.0, 20.0),
    "moisture": (0.0, 1.0),
    "compaction": (0.0, 1.0),
    "mud_plus_depth_remaining": (0.0, 2.0),
    "disturbance": (0.0, 1.0),
    "fracture": (0.0, 1.0),
    "cut_face_strength": (0.2, 1.0),
    "rut_depth": (0.0, 2.0),
}

SOIL_MATERIAL_NAMES: dict[int, str] = {
    0: "Sand",
    1: "Loam",
    2: "Clay",
    3: "Mud",
    4: "Gravel",
    5: "Rocks",
    6: "Coarse Rocks",
}

SOIL_MATERIAL_SURFACE_RGB: dict[int, int] = {
    0: 0xB79B68,  # Sand
    1: 0x76543A,  # Loam
    2: 0x8B6751,  # Clay
    3: 0x554A3D,  # Mud
    4: 0x85827A,  # Gravel
    5: 0x767D85,  # Rocks
    6: 0x767D85,  # Coarse Rocks
}

_GWTILE_SPECS: tuple[tuple[int, str], ...] = (
    ((1, "B"),) + ((4, "f"),) * 12 + ((1, "B"),) * 7 + ((4, "I"),)
)


def _parse_gwtile(buf: bytes, ref_tile: dict | None = None) -> dict:
    """Decode a GWTILE02, GWTILE03, or GWTILE05 binary fine-tile buffer."""
    magic = buf[:8]
    if magic not in (b"GWTILE02", b"GWTILE03", b"GWTILE05"):
        raise ValueError(f"Unsupported fine tile magic: {magic!r}")
    tx, tz, rev = struct.unpack_from("<III", buf, 8)
    pos = 20
    arrs: list[list] = []
    n = 0
    if magic == b"GWTILE05":
        if ref_tile is None:
            raise ValueError("GWTILE05 decoding requires a coarse reference tile.")
        gw = _gw()
        ref_arrs = ref_tile["arrays"]
        for ai, (sz, fmt) in enumerate(_GWTILE_SPECS):
            n, mode = struct.unpack_from("<IB", buf, pos)
            pos += 5
            ufmt = "I" if sz == 4 else "B"
            if mode == 0:
                d_u: list[int] | tuple[int, ...] = [0] * n
            elif mode == 1:
                raw_u = gw.decode_shuffled_xor(buf[pos : pos + n * sz], sz)
                pos += n * sz
                d_u = struct.unpack(f"<{n}{ufmt}", raw_u)
            elif mode == 2:
                bm_len = (n + 7) // 8
                bm = buf[pos : pos + bm_len]
                pos += bm_len
                idxs = [i for i in range(n) if (bm[i >> 3] >> (i & 7)) & 1]
                cnt = len(idxs)
                raw_u = gw.decode_shuffled_xor(buf[pos : pos + cnt * sz], sz)
                pos += cnt * sz
                vs = struct.unpack(f"<{cnt}{ufmt}", raw_u)
                d_list = [0] * n
                for idx_i, dv in zip(idxs, vs):
                    d_list[idx_i] = dv
                d_u = d_list
            else:
                raise ValueError(f"Unsupported GWTILE05 array mode {mode} at offset {pos - 1}")

            ref_arr = ref_arrs[ai]
            if sz == 4 and fmt == "f":
                ref_bytes = struct.pack(f"<{n}f", *ref_arr)
                d_bytes = struct.pack(f"<{n}I", *d_u)
                res_bytes = (
                    int.from_bytes(ref_bytes, "little") ^ int.from_bytes(d_bytes, "little")
                ).to_bytes(n * 4, "little")
                vals = list(struct.unpack(f"<{n}f", res_bytes))
            else:
                vals = [int(r) ^ int(d) for r, d in zip(ref_arr, d_u)]
            arrs.append(vals)
    else:
        for sz, fmt in _GWTILE_SPECS:
            n, mode = struct.unpack_from("<IB", buf, pos)
            pos += 5
            if mode == 0:
                vals = list(struct.unpack_from(f"<{n}{fmt}", buf, pos))
                pos += n * sz
            elif mode == 1:
                dv = struct.unpack_from(f"<{fmt}", buf, pos)[0]
                pos += sz
                cnt = struct.unpack_from("<I", buf, pos)[0]
                pos += 4
                vals = [dv] * n
                entry_fmt = f"<I{fmt}"
                entry_sz = 4 + sz
                for _ in range(cnt):
                    idx, v = struct.unpack_from(entry_fmt, buf, pos)
                    pos += entry_sz
                    vals[idx] = v
            else:
                raise ValueError(f"Unsupported GWTILE array mode {mode} at offset {pos - 1}")
            arrs.append(vals)
    tail, end_pos = mp_decode(buf, pos)
    if end_pos != len(buf):
        raise ValueError(f"Trailing bytes in GWTILE buffer: {end_pos} != {len(buf)}")
    return {"magic": magic, "tx": tx, "tz": tz, "rev": rev, "n": n, "arrays": arrs, "tail": tail}


def _encode_gwtile(tile: dict, ref_tile: dict | None = None) -> bytes:
    """Encode a parsed GWTILE02/GWTILE03/GWTILE05 dict back to binary format."""
    magic = tile["magic"]
    out = bytearray(magic + struct.pack("<III", tile["tx"], tile["tz"], tile["rev"]))
    n = int(tile["n"])
    if magic == b"GWTILE05":
        if ref_tile is None:
            raise ValueError("GWTILE05 encoding requires a coarse reference tile.")
        gw = _gw()
        ref_arrs = ref_tile["arrays"]
        for ai, ((sz, fmt), vals) in enumerate(zip(_GWTILE_SPECS, tile["arrays"])):
            if not vals:
                out.extend(struct.pack("<IB", 0, 0))
                continue
            ufmt = "I" if sz == 4 else "B"
            vals_bytes = struct.pack(f"<{n}{fmt}", *vals)
            ref_bytes = struct.pack(f"<{n}{fmt}", *ref_arrs[ai])
            delta_bytes = (
                int.from_bytes(vals_bytes, "little") ^ int.from_bytes(ref_bytes, "little")
            ).to_bytes(n * sz, "little")
            d_u = struct.unpack(f"<{n}{ufmt}", delta_bytes)
            nz = [(i, d) for i, d in enumerate(d_u) if d != 0]
            if not nz:
                out.extend(struct.pack("<IB", n, 0))
            elif ((n + 7) // 8) + len(nz) * sz < n * sz:
                bm = bytearray((n + 7) // 8)
                for i, _ in nz:
                    bm[i >> 3] |= 1 << (i & 7)
                nz_bytes = struct.pack(f"<{len(nz)}{ufmt}", *(d for _, d in nz))
                out.extend(struct.pack("<IB", n, 2))
                out.extend(bm)
                out.extend(gw.encode_shuffled_xor(nz_bytes, sz))
            else:
                out.extend(struct.pack("<IB", n, 1))
                out.extend(gw.encode_shuffled_xor(delta_bytes, sz))
    else:
        for (sz, fmt), vals in zip(_GWTILE_SPECS, tile["arrays"]):
            if not vals:
                out.extend(struct.pack("<IB", 0, 0))
                continue
            dv = collections.Counter(vals).most_common(1)[0][0]
            overrides = [(i, v) for i, v in enumerate(vals) if v != dv]
            if sz + 4 + len(overrides) * (4 + sz) < n * sz:
                out.extend(struct.pack("<IB", n, 1))
                out.extend(struct.pack(f"<{fmt}", dv))
                out.extend(struct.pack("<I", len(overrides)))
                entry_fmt = f"<I{fmt}"
                for idx, v in overrides:
                    out.extend(struct.pack(entry_fmt, idx, v))
            else:
                out.extend(struct.pack("<IB", n, 0))
                out.extend(struct.pack(f"<{n}{fmt}", *vals))
    out.extend(mp_encode(tile["tail"]))
    return bytes(out)


def _overlapping_fine_tile_coords(
    box: dict,
    width: int,
    cell_m: float,
    tile_size: float,
    extra_margin_grid: float = 0.0,
) -> list[tuple[int, int]]:
    """Return [(tx, tz), ...] for fine tiles whose bounds overlap the rotated box or polygon."""
    poly = box.get("polygon")
    if poly is not None:
        norm_poly = _normalize_polygon(poly)
        xs = [p[0] for p in norm_poly]
        zs = [p[1] for p in norm_poly]
        gx_min = max(0.0, min(xs) - extra_margin_grid)
        gx_max = min(float(width - 1), max(xs) + extra_margin_grid)
        gz_min = max(0.0, min(zs) - extra_margin_grid)
        gz_max = min(float(width - 1), max(zs) + extra_margin_grid)
    else:
        cx = float(box["cx"])
        cz = float(box["cz"])
        hw = float(box["hw"]) + extra_margin_grid
        hh = float(box["hh"]) + extra_margin_grid
        angle = float(box.get("angle", 0.0))
        ca = math.cos(angle)
        sa = math.sin(angle)
        extent_x = abs(hw * ca) + abs(hh * sa)
        extent_z = abs(hw * sa) + abs(hh * ca)
        gx_min = max(0.0, cx - extent_x)
        gx_max = min(float(width - 1), cx + extent_x)
        gz_min = max(0.0, cz - extent_z)
        gz_max = min(float(width - 1), cz + extent_z)
    if gx_min > gx_max or gz_min > gz_max:
        return []
    max_t = math.floor(((width - 1) * cell_m) / tile_size)
    tx0 = max(0, math.floor((gx_min * cell_m - 1e-4) / tile_size))
    tx1 = min(max_t, math.floor((gx_max * cell_m + 1e-4) / tile_size))
    tz0 = max(0, math.floor((gz_min * cell_m - 1e-4) / tile_size))
    tz1 = min(max_t, math.floor((gz_max * cell_m + 1e-4) / tile_size))
    return [(tx, tz) for tz in range(tz0, tz1 + 1) for tx in range(tx0, tx1 + 1)]


def _collect_tile_box_vertices(
    tx: int,
    tz: int,
    tile_cells: int,
    fine_cell_size: float,
    tile_size: float,
    cell_m: float,
    box: dict,
) -> list[int]:
    """Return fine-tile vertex indices inside a rotated box."""
    cx = float(box["cx"])
    cz = float(box["cz"])
    hw = float(box["hw"])
    hh = float(box["hh"])
    angle = float(box.get("angle", 0.0))
    ca = math.cos(angle)
    sa = math.sin(angle)
    stride = tile_cells + 1
    ox = tx * tile_size
    oz = tz * tile_size
    vidxs: list[int] = []
    for lz in range(stride):
        gz_f = (oz + lz * fine_cell_size) / cell_m
        dz = gz_f - cz
        base = lz * stride
        for lx in range(stride):
            gx_f = (ox + lx * fine_cell_size) / cell_m
            dx = gx_f - cx
            rx = dx * ca + dz * sa
            rz = -dx * sa + dz * ca
            if abs(rx) <= hw + 1e-6 and abs(rz) <= hh + 1e-6:
                vidxs.append(base + lx)
    return vidxs


def _bilinear_sample(arr, gx_f: float, gz_f: float, width: int, row_major_z: bool) -> float:
    """Bilinearly sample a coarse terrain array at continuous grid coordinates."""
    if width <= 1:
        return float(arr[0])
    gx = max(0.0, min(float(width - 1), gx_f))
    gz = max(0.0, min(float(width - 1), gz_f))
    x0 = min(width - 2, int(math.floor(gx)))
    z0 = min(width - 2, int(math.floor(gz)))
    x1 = x0 + 1
    z1 = z0 + 1
    fx = gx - x0
    fz = gz - z0
    if row_major_z:
        v00 = float(arr[z0 * width + x0])
        v10 = float(arr[z0 * width + x1])
        v01 = float(arr[z1 * width + x0])
        v11 = float(arr[z1 * width + x1])
    else:
        v00 = float(arr[x0 * width + z0])
        v10 = float(arr[x1 * width + z0])
        v01 = float(arr[x0 * width + z1])
        v11 = float(arr[x1 * width + z1])
    return (v00 * (1.0 - fx) + v10 * fx) * (1.0 - fz) + (v01 * (1.0 - fx) + v11 * fx) * fz


def _nearest_sample(arr, gx_f: float, gz_f: float, width: int, row_major_z: bool) -> int:
    """Nearest-neighbor sample an integer coarse terrain array at continuous grid coordinates."""
    gx = min(width - 1, max(0, int(round(gx_f))))
    gz = min(width - 1, max(0, int(round(gz_f))))
    idx = gz * width + gx if row_major_z else gx * width + gz
    return int(arr[idx])


def _synthesize_gwtile03(
    tx: int,
    tz: int,
    rev: int,
    tile_cells: int,
    fine_cell_size: float,
    tile_size: float,
    coarse_f: dict,
    coarse_i: dict,
    width: int,
    cell_m: float,
    row_major_z: bool,
    mobilized_zero: bool = False,
) -> dict:
    """Synthesize a missing GWTILE03/GWTILE05 reference tile by resampling coarse terrain arrays."""
    stride = tile_cells + 1
    n = stride * stride
    ox = tx * tile_size
    oz = tz * tile_size
    coords = [
        ((ox + lx * fine_cell_size) / cell_m, (oz + lz * fine_cell_size) / cell_m)
        for lz in range(stride)
        for lx in range(stride)
    ]

    def _sample_f(name: str) -> list[float]:
        src = coarse_f.get(name)
        if src is None:
            return [0.0] * n
        return [_bilinear_sample(src, gx_f, gz_f, width, row_major_z) for gx_f, gz_f in coords]

    def _sample_i(name: str) -> list[int]:
        src = coarse_i.get(name)
        if src is None:
            return [0] * n
        return [_nearest_sample(src, gx_f, gz_f, width, row_major_z) for gx_f, gz_f in coords]

    turf_vals = _sample_i("turf")
    loose_vals = _sample_f("loose_depth")
    arrs: list[list] = [
        list(turf_vals),                        # 0: turf_cover
        _sample_f("heights"),                   # 1: heights
        loose_vals,                             # 2: loose_depth
        _sample_f("compaction"),                # 3: compaction
        _sample_f("disturbance"),               # 4: disturbance
        _sample_f("fracture"),                  # 5: fracture
        _sample_f("moisture"),                  # 6: moisture
        _sample_f("cut_face_strength"),         # 7: cut_face_strength
        _sample_f("rut_depth"),                 # 8: rut_depth
        [0.0] * n if mobilized_zero else list(loose_vals),  # 9: mobilized_loose_depth_m
        _sample_f("mud_plus_depth_remaining"),  # 10: mud_plus_depth_remaining
        _sample_f("placed_surface_depth_m"),    # 11: placed_surface_depth_m
        _sample_f("placed_surface_coverage"),   # 12: placed_surface_coverage
        _sample_i("material_ids"),              # 13: material_ids
        turf_vals,                              # 14: turf
        _sample_i("direct_tool_contact"),       # 15: direct_tool_contact
        [0] * n,                                # 16: locally_modified
        [0] * n,                                # 17: modified_mask
        [0] * n,                                # 18: detail_a
        [0] * n,                                # 19: detail_b
        _sample_i("placed_surface_color_rgb"),  # 20: placed_surface_color_rgb
    ]
    return {"magic": b"GWTILE03", "tx": tx, "tz": tz, "rev": rev, "n": n, "arrays": arrs, "tail": [{}, {}, True, {}]}


def _write_fine_tile_chunk(
    out_f,
    raw_tile: bytes,
    cctx: zstandard.ZstdCompressor,
    cur_off: int,
) -> tuple[dict, int]:
    """Compress raw_tile as one manifest chunk entry and append it to out_f."""
    comp = cctx.compress(raw_tile)
    out_f.write(comp)
    entry = {
        "offset": cur_off,
        "length": len(comp),
        "decoded": len(raw_tile),
        "encoded": len(raw_tile),
        "raw_hash": list(hashlib.sha256(raw_tile).digest()),
        "compressed_hash": list(hashlib.sha256(comp).digest()),
        "base": None,
    }
    return entry, cur_off + len(comp)


def _decode_fine_tile_raw(
    raw: bytes,
    tx: int,
    tz: int,
    tile_cells: int,
    fine_cell_size: float,
    tile_size: float,
    width: int,
    cell_m: float,
    ref_coarse_f: dict | None,
    ref_coarse_i: dict | None,
    row_major_z: bool,
) -> dict:
    ref_tile = None
    if raw[:8] == b"GWTILE05":
        ref_tile = _synthesize_gwtile03(
            tx, tz, 0, tile_cells, fine_cell_size, tile_size,
            ref_coarse_f or {}, ref_coarse_i or {}, width, cell_m, row_major_z,
            mobilized_zero=True,
        )
    return _parse_gwtile(raw, ref_tile=ref_tile)


def _extract_fine_ctx(
    f,
    manifest: dict,
    box: dict,
    width: int,
    cell_m: float,
    gw,
    existing_only: bool = False,
    eff_blend: float = 0.0,
    pre_coarse_f: dict | None = None,
    pre_coarse_i: dict | None = None,
    row_major_z: bool = True,
) -> dict | None:
    """Decode overlapping fine tiles from manifest['fine'] while the save file is open."""
    fine = manifest.get("fine")
    if not isinstance(fine, dict) or not isinstance(fine.get("tiles"), list):
        return None
    tile_size = float(fine.get("tile_size", 12.0))
    tile_cells = int(fine.get("tile_cells", 80))
    fine_cell_size = float(fine.get("cell_size", 0.15))
    fine_index = {(int(t[0]), int(t[1])): i for i, t in enumerate(fine["tiles"]) if len(t) >= 4}
    max_rev = max((int(t[2]) for t in fine["tiles"] if len(t) >= 3), default=0)

    raw_poly = box.get("polygon")
    extra_margin_grid = (eff_blend / cell_m) if (raw_poly is not None and eff_blend > 0.0) else 0.0
    overlap_coords = _overlapping_fine_tile_coords(box, width, cell_m, tile_size, extra_margin_grid=extra_margin_grid)

    tile_vidxs: dict[tuple[int, int], list[int]] = {}
    tile_entries: dict[tuple[int, int], list[tuple[int, float, tuple[float, float]]]] = {}
    decoded_tiles: dict[tuple[int, int], dict] = {}

    if raw_poly is not None:
        poly = _normalize_polygon(raw_poly)
        edges = _polygon_edges(poly)
        cx = float(box["cx"])
        cz = float(box["cz"])
        stride = tile_cells + 1
        for coord in overlap_coords:
            if existing_only and coord not in fine_index:
                continue
            tx, tz = coord
            ox, oz = tx * tile_size, tz * tile_size
            vidxs: list[int] = []
            entries: list[tuple[int, float, tuple[float, float]]] = []
            for lz_i in range(stride):
                gz_f = (oz + lz_i * fine_cell_size) / cell_m
                base = lz_i * stride
                for lx_i in range(stride):
                    gx_f = (ox + lx_i * fine_cell_size) / cell_m
                    s = _polygon_smoothstep_weight(gx_f, gz_f, poly, edges, cell_m, eff_blend)
                    if s > 0.0:
                        vidx = base + lx_i
                        vidxs.append(vidx)
                        entries.append((vidx, s, (gx_f - cx, gz_f - cz)))
            if not vidxs:
                continue
            tile_vidxs[coord] = vidxs
            tile_entries[coord] = entries
            if coord in fine_index:
                raw = gw.decode_chunk_entry(f, fine["tiles"][fine_index[coord]][3], verify_hash=True)
                decoded_tiles[coord] = _decode_fine_tile_raw(
                    raw, coord[0], coord[1], tile_cells, fine_cell_size, tile_size,
                    width, cell_m, pre_coarse_f, pre_coarse_i, row_major_z,
                )
    else:
        for coord in overlap_coords:
            if existing_only and coord not in fine_index:
                continue
            vidxs = _collect_tile_box_vertices(
                coord[0], coord[1], tile_cells, fine_cell_size, tile_size, cell_m, box
            )
            if not vidxs:
                continue
            tile_vidxs[coord] = vidxs
            if coord in fine_index:
                raw = gw.decode_chunk_entry(f, fine["tiles"][fine_index[coord]][3], verify_hash=True)
                decoded_tiles[coord] = _decode_fine_tile_raw(
                    raw, coord[0], coord[1], tile_cells, fine_cell_size, tile_size,
                    width, cell_m, pre_coarse_f, pre_coarse_i, row_major_z,
                )

    out = {
        "fine": fine,
        "tile_size": tile_size,
        "tile_cells": tile_cells,
        "fine_cell_size": fine_cell_size,
        "fine_index": fine_index,
        "max_rev": max_rev,
        "tile_vidxs": tile_vidxs,
        "decoded_tiles": decoded_tiles,
    }
    if raw_poly is not None:
        out["tile_entries"] = tile_entries
    return out


def _write_fine_tiles(
    out_f,
    manifest: dict,
    fine_ctx: dict | None,
    encoded_fine_tiles: list[tuple[int, int, int, bytes]],
    cctx: zstandard.ZstdCompressor,
    cur_off: int,
) -> int:
    """Append encoded fine tiles to out_f and update manifest['fine']['tiles'] (and source_hashes)."""
    if not encoded_fine_tiles or fine_ctx is None:
        return cur_off
    fine_dict = manifest["fine"]
    tiles_list = fine_dict["tiles"]
    source_hashes = fine_dict.get("source_hashes")
    has_src_hashes = isinstance(source_hashes, list)
    fine_index = fine_ctx["fine_index"]
    for tx, tz, rev, raw_tile in encoded_fine_tiles:
        chunk_entry, cur_off = _write_fine_tile_chunk(out_f, raw_tile, cctx, cur_off)
        idx = fine_index.get((tx, tz))
        if idx is not None:
            tiles_list[idx] = [tx, tz, rev, chunk_entry]
            if has_src_hashes and idx < len(source_hashes):
                source_hashes[idx] = list(hashlib.sha256(raw_tile).digest())
        else:
            fine_index[(tx, tz)] = len(tiles_list)
            tiles_list.append([tx, tz, rev, chunk_entry])
            if has_src_hashes:
                source_hashes.append(list(hashlib.sha256(raw_tile).digest()))
    return cur_off


def _verify_fine_tiles_readback(
    vf,
    v_man: dict,
    encoded_fine_tiles: list[tuple[int, int, int, bytes]],
    gw,
) -> None:
    """Verify hash and exact byte readback for every modified fine tile."""
    if not encoded_fine_tiles:
        return
    v_fine = v_man.get("fine")
    if not isinstance(v_fine, dict) or not isinstance(v_fine.get("tiles"), list):
        raise ValueError("Readback manifest missing 'fine.tiles'.")
    v_map = {(int(t[0]), int(t[1])): t for t in v_fine["tiles"] if len(t) >= 4}
    for tx, tz, rev, expected in encoded_fine_tiles:
        entry = v_map.get((tx, tz))
        if entry is None or int(entry[2]) != rev:
            raise ValueError(f"Fine tile ({tx}, {tz}) revision mismatch on readback.")
        actual = gw.decode_chunk_entry(vf, entry[3], verify_hash=True)
        if actual != expected:
            raise ValueError(f"Fine tile ({tx}, {tz}) readback mismatch.")


def _normalize_polygon(raw_poly) -> list[tuple[float, float]]:
    """Validate and normalize a polygon sequence of at least 3 finite (gx, gz) pairs."""
    if isinstance(raw_poly, (str, bytes)) or not hasattr(raw_poly, "__iter__"):
        raise ValueError("polygon must be a sequence of [gx, gz] pairs.")
    pts: list[tuple[float, float]] = []
    for pt in raw_poly:
        if not isinstance(pt, (list, tuple)) or len(pt) < 2:
            raise ValueError(f"Invalid polygon vertex: {pt!r}")
        gx, gz = float(pt[0]), float(pt[1])
        if not (math.isfinite(gx) and math.isfinite(gz)):
            raise ValueError(f"Non-finite polygon vertex: {pt!r}")
        pts.append((gx, gz))
    if len(pts) < 3:
        raise ValueError("Polygon requires at least 3 vertices.")
    return pts


def _polygon_edges(
    poly: list[tuple[float, float]],
) -> list[tuple[float, float, float, float, float, float, float, float]]:
    """Precompute closed polygon edges as (x0, z0, dx, dz, len_sq, min_x, max_x, min_z, max_z) tuples."""
    n = len(poly)
    edges: list[tuple[float, float, float, float, float, float, float, float]] = []
    for i in range(n):
        x0, z0 = poly[i]
        x1, z1 = poly[(i + 1) % n]
        dx = x1 - x0
        dz = z1 - z0
        len_sq = dx * dx + dz * dz
        edges.append((x0, z0, dx, dz, len_sq, min(x0, x1), max(x0, x1), min(z0, z1), max(z0, z1)))
    return edges


def _point_dist_to_edges_sq(px: float, pz: float, edges) -> float:
    """Return minimum squared distance in grid units from (px, pz) to closed polygon edges."""
    best = float("inf")
    for x0, z0, dx, dz, len_sq, *_ in edges:
        if len_sq <= 1e-12:
            ex, ez = px - x0, pz - z0
        else:
            t = ((px - x0) * dx + (pz - z0) * dz) / len_sq
            if t < 0.0:
                t = 0.0
            elif t > 1.0:
                t = 1.0
            ex = px - (x0 + t * dx)
            ez = pz - (z0 + t * dz)
        d2 = ex * ex + ez * ez
        if d2 < best:
            best = d2
    return best


def _point_in_polygon(px: float, pz: float, poly: list[tuple[float, float]]) -> bool:
    """Ray-casting point-in-polygon test in grid space."""
    inside = False
    n = len(poly)
    j = n - 1
    for i in range(n):
        xi, zi = poly[i]
        xj, zj = poly[j]
        if ((zi > pz) != (zj > pz)) and (px < (xj - xi) * (pz - zi) / ((zj - zi) or 1e-12) + xi):
            inside = not inside
        j = i
    return inside


def _polygon_smoothstep_weight(
    px: float,
    pz: float,
    poly: list[tuple[float, float]],
    edges,
    cell_m: float,
    eff_blend: float,
) -> float:
    """Return 1.0 inside polygon, cubic smoothstep in [0, 1] across outer blend skirt, else 0.0."""
    if _point_in_polygon(px, pz, poly):
        return 1.0
    d2 = _point_dist_to_edges_sq(px, pz, edges)
    if d2 <= 1e-10:
        return 1.0
    if eff_blend <= 1e-6:
        return 0.0
    d_m = math.sqrt(d2) * cell_m
    if d_m >= eff_blend:
        return 0.0
    t = d_m / eff_blend
    return 1.0 - t * t * (3.0 - 2.0 * t)


def _collect_polygon_cells(
    raw_poly,
    terrain_ctx: dict,
    eff_blend: float = 0.0,
) -> tuple[list[tuple[int, int, int]], list[tuple[int, int, int, float]]]:
    """Return (core_cells, effect_entries) for grid cells inside/blended around a polygon."""
    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])
    poly = _normalize_polygon(raw_poly)
    edges = _polygon_edges(poly)

    xs = [p[0] for p in poly]
    zs = [p[1] for p in poly]
    pad_g = (eff_blend / cell_m) if eff_blend > 0.0 else 0.0
    gx_min = max(0, math.floor(min(xs) - pad_g - 1e-6))
    gx_max = min(width - 1, math.ceil(max(xs) + pad_g + 1e-6))
    gz_min = max(0, math.floor(min(zs) - pad_g - 1e-6))
    gz_max = min(width - 1, math.ceil(max(zs) + pad_g + 1e-6))

    core_cells: list[tuple[int, int, int]] = []
    effect_entries: list[tuple[int, int, int, float]] = []
    for gz in range(gz_min, gz_max + 1):
        for gx in range(gx_min, gx_max + 1):
            w = _polygon_smoothstep_weight(float(gx), float(gz), poly, edges, cell_m, eff_blend)
            if w > 0.0:
                src = gz * width + gx if row_major_z else gx * width + gz
                effect_entries.append((src, gx, gz, w))
                if w >= 1.0 - 1e-6:
                    core_cells.append((src, gx, gz))
    return core_cells, effect_entries


def _collect_box_cells(box: dict, terrain_ctx: dict) -> list[tuple[int, int, int]]:
    """Return [(src, gx, gz), ...] for grid cells inside a rotated box or polygon."""
    if box.get("polygon") is not None:
        return _collect_polygon_cells(box["polygon"], terrain_ctx, 0.0)[0]

    width = int(terrain_ctx["width"])
    row_major_z = bool(terrain_ctx["row_major_z"])

    cx = float(box["cx"])
    cz = float(box["cz"])
    hw = float(box["hw"])
    hh = float(box["hh"])
    angle = float(box.get("angle", 0.0))

    ca = math.cos(angle)
    sa = math.sin(angle)
    extent_x = abs(hw * ca) + abs(hh * sa)
    extent_z = abs(hw * sa) + abs(hh * ca)
    gx_min = max(0, math.floor(cx - extent_x - 1e-6))
    gx_max = min(width - 1, math.ceil(cx + extent_x + 1e-6))
    gz_min = max(0, math.floor(cz - extent_z - 1e-6))
    gz_max = min(width - 1, math.ceil(cz + extent_z + 1e-6))

    box_cells: list[tuple[int, int, int]] = []
    for gz in range(gz_min, gz_max + 1):
        dz = gz - cz
        for gx in range(gx_min, gx_max + 1):
            dx = gx - cx
            lx = dx * ca + dz * sa
            lz = -dx * sa + dz * ca
            if abs(lx) <= hw + 1e-6 and abs(lz) <= hh + 1e-6:
                src = gz * width + gx if row_major_z else gx * width + gz
                box_cells.append((src, gx, gz))
    return box_cells


def _lerp_pt_t(
    pa: tuple[float, float],
    pb: tuple[float, float],
    ta: float,
    tb: float,
    t: float,
) -> tuple[float, float]:
    """Interpolate 2D point between parameter knots ta and tb."""
    denom = tb - ta
    if abs(denom) <= 1e-12:
        return pa
    w1 = (tb - t) / denom
    w2 = (t - ta) / denom
    return (w1 * pa[0] + w2 * pb[0], w1 * pa[1] + w2 * pb[1])


def _sample_road_centerline(
    waypoints_grid,
    cell_m: float,
    curve_mode: str = "smooth",
    sample_step_m: float = 0.75,
) -> dict:
    """Sample a multi-waypoint centerline into precomputed segments in meter space."""
    eff_curve = str(curve_mode)
    if eff_curve not in ("smooth", "segmented"):
        raise ValueError(f"Invalid curve_mode: {curve_mode!r}")

    if isinstance(waypoints_grid, (str, bytes)) or not hasattr(waypoints_grid, "__iter__"):
        raise ValueError("waypoints must be a sequence of (x, z) pairs.")

    raw_pts_grid: list[tuple[float, float]] = []
    for pt in waypoints_grid:
        if not isinstance(pt, (list, tuple)) or len(pt) != 2:
            raise ValueError(f"Invalid waypoint entry: {pt!r}")
        gx, gz = float(pt[0]), float(pt[1])
        if not (math.isfinite(gx) and math.isfinite(gz)):
            raise ValueError(f"Non-finite waypoint coordinates: {pt!r}")
        raw_pts_grid.append((gx, gz))

    if len(raw_pts_grid) < 2:
        raise ValueError("At least 2 waypoints are required.")

    pts_in_m: list[tuple[float, float]] = []
    pts_in_grid: list[tuple[float, float]] = []
    for gx, gz in raw_pts_grid:
        xm, zm = gx * cell_m, gz * cell_m
        if not pts_in_m or math.hypot(xm - pts_in_m[-1][0], zm - pts_in_m[-1][1]) >= 0.5:
            pts_in_m.append((xm, zm))
            pts_in_grid.append((gx, gz))

    if len(pts_in_m) < 2:
        raise ValueError("At least 2 distinct waypoints (>= 0.5m apart) are required.")

    step_m = max(0.1, float(sample_step_m))
    pts_m: list[tuple[float, float]] = [pts_in_m[0]]
    waypoint_idx: list[int] = [0]

    if len(pts_in_m) == 2 or eff_curve == "segmented":
        for i in range(len(pts_in_m) - 1):
            x0, z0 = pts_in_m[i]
            x1, z1 = pts_in_m[i + 1]
            seg_len = math.hypot(x1 - x0, z1 - z0)
            steps = max(2, math.ceil(seg_len / step_m))
            for k in range(1, steps + 1):
                if k == steps:
                    pts_m.append((x1, z1))
                else:
                    u = k / steps
                    pts_m.append((x0 + u * (x1 - x0), z0 + u * (z1 - z0)))
            waypoint_idx.append(len(pts_m) - 1)
    else:
        p_pad = [
            (2.0 * pts_in_m[0][0] - pts_in_m[1][0], 2.0 * pts_in_m[0][1] - pts_in_m[1][1]),
            *pts_in_m,
            (2.0 * pts_in_m[-1][0] - pts_in_m[-2][0], 2.0 * pts_in_m[-1][1] - pts_in_m[-2][1]),
        ]
        for i in range(len(pts_in_m) - 1):
            p0, p1, p2, p3 = p_pad[i], p_pad[i + 1], p_pad[i + 2], p_pad[i + 3]
            t0 = 0.0
            t1 = t0 + max(1e-4, math.hypot(p1[0] - p0[0], p1[1] - p0[1]) ** 0.5)
            t2 = t1 + max(1e-4, math.hypot(p2[0] - p1[0], p2[1] - p1[1]) ** 0.5)
            t3 = t2 + max(1e-4, math.hypot(p3[0] - p2[0], p3[1] - p2[1]) ** 0.5)
            chord = math.hypot(p2[0] - p1[0], p2[1] - p1[1])
            steps = max(4, math.ceil(chord / step_m))
            for k in range(1, steps + 1):
                if k == steps:
                    pts_m.append(p2)
                else:
                    t = t1 + (k / steps) * (t2 - t1)
                    a1 = _lerp_pt_t(p0, p1, t0, t1, t)
                    a2 = _lerp_pt_t(p1, p2, t1, t2, t)
                    a3 = _lerp_pt_t(p2, p3, t2, t3, t)
                    b1 = _lerp_pt_t(a1, a2, t0, t2, t)
                    b2 = _lerp_pt_t(a2, a3, t1, t3, t)
                    pts_m.append(_lerp_pt_t(b1, b2, t1, t2, t))
            waypoint_idx.append(len(pts_m) - 1)

    cum_s: list[float] = [0.0]
    for j in range(1, len(pts_m)):
        cum_s.append(cum_s[-1] + math.hypot(pts_m[j][0] - pts_m[j - 1][0], pts_m[j][1] - pts_m[j - 1][1]))

    total_length_m = cum_s[-1]
    if total_length_m < 4.0:
        raise ValueError(f"Road centerline is too short ({total_length_m:.2f}m < 4.0m).")

    waypoint_s = [cum_s[idx] for idx in waypoint_idx]
    segs: list[tuple[float, float, float, float, float, float, float, float, float, float, float, float]] = []
    for k in range(len(pts_m) - 1):
        x0, z0 = pts_m[k]
        x1, z1 = pts_m[k + 1]
        dx = x1 - x0
        dz = z1 - z0
        seg_len = math.hypot(dx, dz)
        if seg_len > 1e-6:
            segs.append((
                x0,
                z0,
                x1,
                z1,
                dx / seg_len,
                dz / seg_len,
                seg_len,
                cum_s[k],
                min(x0, x1),
                max(x0, x1),
                min(z0, z1),
                max(z0, z1),
            ))

    if not segs:
        raise ValueError("Road centerline produced no valid segments.")

    min_turn_radius_m: float | None = None
    if len(pts_in_m) >= 3 and eff_curve == "smooth":
        spaced: list[tuple[float, float]] = [pts_m[0]]
        last_s = cum_s[0]
        for j in range(1, len(pts_m) - 1):
            if cum_s[j] - last_s >= 2.0:
                spaced.append(pts_m[j])
                last_s = cum_s[j]
        if (cum_s[-1] - last_s >= 1.0 or len(spaced) < 3) and pts_m[-1] != spaced[-1]:
            spaced.append(pts_m[-1])

        min_r: float | None = None
        for j in range(len(spaced) - 2):
            (ax_m, az_m), (bx_m, bz_m), (cx_m, cz_m) = spaced[j], spaced[j + 1], spaced[j + 2]
            area = 0.5 * abs((bx_m - ax_m) * (cz_m - az_m) - (bz_m - az_m) * (cx_m - ax_m))
            if area > 1e-4:
                la = math.hypot(bx_m - ax_m, bz_m - az_m)
                lb = math.hypot(cx_m - bx_m, cz_m - bz_m)
                lc = math.hypot(cx_m - ax_m, cz_m - az_m)
                r_val = (la * lb * lc) / (4.0 * area)
                if min_r is None or r_val < min_r:
                    min_r = r_val
        if min_r is not None and min_r <= 1000.0:
            min_turn_radius_m = round(min_r, 1)

    return {
        "pts_m": pts_m,
        "cum_s": cum_s,
        "waypoint_s": waypoint_s,
        "segs": segs,
        "total_length_m": total_length_m,
        "min_turn_radius_m": min_turn_radius_m,
        "waypoints_m": pts_in_m,
        "waypoints_grid": pts_in_grid,
    }


def _project_point_to_segments(
    px_m: float,
    pz_m: float,
    segs: list[tuple[float, float, float, float, float, float, float, float, float, float, float, float]],
    candidate_idxs: list[int],
    n_segs: int,
    total_length_m: float,
    half_width_m: float,
    eff_blend_m: float,
) -> tuple[float, float]:
    """Project (px_m, pz_m) onto candidate centerline segments and return (blend_weight, arc_s_m)."""
    best_d2 = float("inf")
    best_k = -1
    best_u = 0.0
    best_u_c = 0.0
    for k in candidate_idxs:
        x0, z0, _, _, tx, tz, seg_len, _, _, _, _, _ = segs[k]
        u = (px_m - x0) * tx + (pz_m - z0) * tz
        u_c = 0.0 if u < 0.0 else (seg_len if u > seg_len else u)
        cx = x0 + tx * u_c
        cz = z0 + tz * u_c
        dx = px_m - cx
        dz = pz_m - cz
        d2 = dx * dx + dz * dz
        if d2 < best_d2:
            best_d2 = d2
            best_k = k
            best_u = u
            best_u_c = u_c

    if best_k < 0:
        return 0.0, 0.0

    if best_k == 0 and best_u < 0.0:
        d_end = -best_u
        x0, z0, _, _, tx, tz, *_ = segs[0]
        d_lat = abs((px_m - x0) * (-tz) + (pz_m - z0) * tx)
        s_m = 0.0
    elif best_k == n_segs - 1 and best_u > segs[best_k][6]:
        x0, z0, _, _, tx, tz, sl, *_ = segs[-1]
        d_end = best_u - sl
        d_lat = abs((px_m - x0) * (-tz) + (pz_m - z0) * tx)
        s_m = total_length_m
    else:
        d_end = 0.0
        d_lat = math.sqrt(best_d2)
        s_m = segs[best_k][7] + best_u_c

    dist_m = math.hypot(max(0.0, d_lat - half_width_m), d_end)
    if dist_m <= 1e-6:
        weight = 1.0
    elif eff_blend_m <= 1e-6 or dist_m >= eff_blend_m:
        weight = 0.0
    else:
        t = dist_m / eff_blend_m
        weight = 1.0 - t * t * (3.0 - 2.0 * t)
    return weight, s_m


def _build_path_buckets(
    segs: list[tuple[float, float, float, float, float, float, float, float, float, float, float, float]],
    reach_m: float,
) -> tuple[dict[tuple[int, int], list[int]], float, float, float, float, float]:
    """Build spatial segment buckets and return (buckets, bucket_m, min_x, max_x, min_z, max_z)."""
    bucket_m = max(4.0, reach_m)
    inv_bucket = 1.0 / bucket_m
    buckets: dict[tuple[int, int], list[int]] = {}
    g_min_x = float("inf")
    g_max_x = float("-inf")
    g_min_z = float("inf")
    g_max_z = float("-inf")
    for k, seg in enumerate(segs):
        min_x, max_x, min_z, max_z = seg[8], seg[9], seg[10], seg[11]
        if min_x < g_min_x:
            g_min_x = min_x
        if max_x > g_max_x:
            g_max_x = max_x
        if min_z < g_min_z:
            g_min_z = min_z
        if max_z > g_max_z:
            g_max_z = max_z
        bx0 = math.floor((min_x - reach_m) * inv_bucket)
        bx1 = math.floor((max_x + reach_m) * inv_bucket)
        bz0 = math.floor((min_z - reach_m) * inv_bucket)
        bz1 = math.floor((max_z + reach_m) * inv_bucket)
        for bz in range(bz0, bz1 + 1):
            for bx in range(bx0, bx1 + 1):
                buckets.setdefault((bx, bz), []).append(k)
    return buckets, bucket_m, g_min_x, g_max_x, g_min_z, g_max_z


def _project_point_onto_centerline(
    px_m: float,
    pz_m: float,
    segs: list[tuple[float, float, float, float, float, float, float, float, float, float, float, float]],
) -> tuple[float, float, float, float, float, float]:
    """Project (px_m, pz_m) onto a centerline and return (proj_x_m, proj_z_m, s_m, tx, tz, dist_m)."""
    best_d2 = float("inf")
    best_res = (px_m, pz_m, 0.0, 1.0, 0.0, 0.0)
    for x0, z0, _, _, tx, tz, seg_len, cum_s, _, _, _, _ in segs:
        u = (px_m - x0) * tx + (pz_m - z0) * tz
        u_c = 0.0 if u < 0.0 else (seg_len if u > seg_len else u)
        cx = x0 + tx * u_c
        cz = z0 + tz * u_c
        dx = px_m - cx
        dz = pz_m - cz
        d2 = dx * dx + dz * dz
        if d2 < best_d2:
            best_d2 = d2
            best_res = (cx, cz, cum_s + u_c, tx, tz, math.sqrt(d2))
    return best_res


def _project_point_to_road_hits(
    px_m: float,
    pz_m: float,
    segs: list[tuple[float, float, float, float, float, float, float, float, float, float, float, float]],
    candidate_idxs: list[int],
    n_segs: int,
    total_length_m: float,
    half_width_m: float,
    eff_blend_m: float,
    start_cap_fade_m: float | None = None,
    end_cap_fade_m: float | None = None,
) -> list[tuple[float, float, float]]:
    """Find all local-minimum projections on candidate segments and return [(weight, d_center, s_m), ...]."""
    if not candidate_idxs:
        return []
    m = len(candidate_idxs)
    evals: list[tuple[int, float, float, float]] = []
    for k in candidate_idxs:
        x0, z0, _, _, tx, tz, seg_len, _, _, _, _, _ = segs[k]
        u = (px_m - x0) * tx + (pz_m - z0) * tz
        u_c = 0.0 if u < 0.0 else (seg_len if u > seg_len else u)
        cx = x0 + tx * u_c
        cz = z0 + tz * u_c
        dx = px_m - cx
        dz = pz_m - cz
        d2 = dx * dx + dz * dz
        evals.append((k, d2, u, u_c))

    hits: list[tuple[float, float, float, float]] = []  # (d2, weight, d_center, s_m)
    for j in range(m):
        k, d2, u, u_c = evals[j]
        is_left_min = j == 0 or (candidate_idxs[j] - candidate_idxs[j - 1] > 1) or d2 <= evals[j - 1][1]
        is_right_min = j == m - 1 or (candidate_idxs[j + 1] - candidate_idxs[j] > 1) or d2 <= evals[j + 1][1]
        if not (is_left_min and is_right_min):
            continue

        if k == 0 and u < 0.0:
            d_end = -u
            x0, z0, _, _, tx, tz, *_ = segs[0]
            d_lat = abs((px_m - x0) * (-tz) + (pz_m - z0) * tx)
            s_m = 0.0
            if start_cap_fade_m is not None:
                if d_end >= start_cap_fade_m:
                    continue
                d_end_eff = d_end * (eff_blend_m / start_cap_fade_m) if eff_blend_m > 1e-6 else d_end
            else:
                d_end_eff = d_end
        elif k == n_segs - 1 and u > segs[k][6]:
            x0, z0, _, _, tx, tz, sl, *_ = segs[-1]
            d_end = u - sl
            d_lat = abs((px_m - x0) * (-tz) + (pz_m - z0) * tx)
            s_m = total_length_m
            if end_cap_fade_m is not None:
                if d_end >= end_cap_fade_m:
                    continue
                d_end_eff = d_end * (eff_blend_m / end_cap_fade_m) if eff_blend_m > 1e-6 else d_end
            else:
                d_end_eff = d_end
        else:
            d_end = 0.0
            d_end_eff = 0.0
            d_lat = math.sqrt(d2)
            s_m = segs[k][7] + u_c

        dist_m = math.hypot(max(0.0, d_lat - half_width_m), d_end_eff)
        if dist_m <= 1e-6:
            weight = 1.0
        elif eff_blend_m <= 1e-6 or dist_m >= eff_blend_m:
            weight = 0.0
        else:
            t = dist_m / eff_blend_m
            weight = 1.0 - t * t * (3.0 - 2.0 * t)
        if weight > 0.0:
            hits.append((d2, weight, math.hypot(d_lat, d_end), s_m))

    if len(hits) <= 1:
        return [(w, dc, sm) for _, w, dc, sm in hits]

    # Merge hits within 2.0 m along arc length, keeping the closest segment.
    hits.sort(key=lambda h: h[0])
    kept: list[tuple[float, float, float, float]] = []
    for h in hits:
        if all(abs(h[3] - kh[3]) > 2.0 for kh in kept):
            kept.append(h)
    return [(w, dc, sm) for _, w, dc, sm in kept]


def _combine_road_hits(
    road_hits: list[tuple[int, float, float, float]],
    px_m: float,
    pz_m: float,
) -> tuple[float, tuple]:
    """Combine per-road hits into (total_weight, (hits, px_m, pz_m))."""
    if any(w >= 1.0 - 1e-6 for _, w, _, _ in road_hits):
        w_total = 1.0
    else:
        rem = 1.0
        for _, w, _, _ in road_hits:
            rem *= 1.0 - w
        w_total = 1.0 - rem
    return w_total, (road_hits, px_m, pz_m)


def _normalize_road_specs(
    road_specs: list[dict] | None,
    path_geom: dict | None,
    half_width_m: float,
    eff_blend_m: float,
) -> list[dict]:
    """Normalize a single road or multi-branch road network into bucketed spec dicts."""
    if road_specs is None:
        assert path_geom is not None
        raw_list = [{"geom": path_geom, "half_width_m": half_width_m}]
    else:
        raw_list = road_specs
    out: list[dict] = []
    for sp in raw_list:
        geom = sp["geom"]
        hw = float(sp["half_width_m"])
        reach_m = hw + eff_blend_m
        segs = geom["segs"]
        if "buckets" in sp and "bucket_m" in sp:
            buckets = sp["buckets"]
            bucket_m = float(sp["bucket_m"])
            g_min_x = float(sp.get("g_min_x", min(s[8] for s in segs)))
            g_max_x = float(sp.get("g_max_x", max(s[9] for s in segs)))
            g_min_z = float(sp.get("g_min_z", min(s[10] for s in segs)))
            g_max_z = float(sp.get("g_max_z", max(s[11] for s in segs)))
        else:
            buckets, bucket_m, g_min_x, g_max_x, g_min_z, g_max_z = _build_path_buckets(segs, reach_m)
        out.append({
            "geom": geom,
            "segs": segs,
            "n_segs": len(segs),
            "total_length_m": float(geom["total_length_m"]),
            "half_width_m": hw,
            "reach_m": reach_m,
            "start_cap_fade_m": sp.get("start_cap_fade_m"),
            "end_cap_fade_m": sp.get("end_cap_fade_m"),
            "buckets": buckets,
            "bucket_m": bucket_m,
            "inv_bucket": 1.0 / bucket_m,
            "g_min_x": g_min_x,
            "g_max_x": g_max_x,
            "g_min_z": g_min_z,
            "g_max_z": g_max_z,
        })
    return out


def _extract_path_fine_ctx(
    f,
    manifest: dict,
    path_geom: dict | None,
    half_width_m: float,
    eff_blend_m: float,
    width: int,
    cell_m: float,
    gw,
    buckets: dict[tuple[int, int], list[int]] | None = None,
    existing_only: bool = False,
    pre_coarse_f: dict | None = None,
    pre_coarse_i: dict | None = None,
    row_major_z: bool = True,
    road_specs: list[dict] | None = None,
) -> dict | None:
    """Extract and project fine-tile vertices overlapping a single road or multi-branch road network."""
    fine = manifest.get("fine")
    if not isinstance(fine, dict) or not isinstance(fine.get("tiles"), list):
        return None
    tile_size = float(fine.get("tile_size", 12.0))
    tile_cells = int(fine.get("tile_cells", 80))
    fine_cell_size = float(fine.get("cell_size", 0.15))
    fine_index = {(int(t[0]), int(t[1])): i for i, t in enumerate(fine["tiles"]) if len(t) >= 4}
    max_rev = max((int(t[2]) for t in fine["tiles"] if len(t) >= 3), default=0)

    if road_specs is None:
        assert path_geom is not None
        sp0: dict = {"geom": path_geom, "half_width_m": half_width_m}
        if buckets is not None:
            sp0["buckets"] = buckets
            sp0["bucket_m"] = max(4.0, half_width_m + eff_blend_m)
        specs = _normalize_road_specs([sp0], None, half_width_m, eff_blend_m)
    else:
        specs = _normalize_road_specs(road_specs, None, half_width_m, eff_blend_m)

    max_t = math.floor(((width - 1) * cell_m) / tile_size)
    overlap_set: set[tuple[int, int]] = set()
    for sp in specs:
        reach_m = sp["reach_m"]
        for seg in sp["segs"]:
            tx0 = max(0, math.floor((seg[8] - reach_m - 1e-4) / tile_size))
            tx1 = min(max_t, math.floor((seg[9] + reach_m + 1e-4) / tile_size))
            tz0 = max(0, math.floor((seg[10] - reach_m - 1e-4) / tile_size))
            tz1 = min(max_t, math.floor((seg[11] + reach_m + 1e-4) / tile_size))
            for tz in range(tz0, tz1 + 1):
                for tx in range(tx0, tx1 + 1):
                    overlap_set.add((tx, tz))

    stride = tile_cells + 1
    tile_span_m = tile_cells * fine_cell_size
    tile_vidxs: dict[tuple[int, int], list[int]] = {}
    tile_entries: dict[tuple[int, int], list[tuple[int, float, tuple]]] = {}
    decoded_tiles: dict[tuple[int, int], dict] = {}

    for coord in sorted(overlap_set, key=lambda c: (c[1], c[0])):
        if existing_only and coord not in fine_index:
            continue
        tx, tz = coord
        ox, oz = tx * tile_size, tz * tile_size
        tx_max_m = ox + tile_span_m
        tz_max_m = oz + tile_span_m

        active_roads: list[tuple[int, dict, list[int], bool]] = []
        t_min_x = float("inf")
        t_max_x = float("-inf")
        t_min_z = float("inf")
        t_max_z = float("-inf")
        for r_idx, sp in enumerate(specs):
            reach_m = sp["reach_m"]
            segs = sp["segs"]
            tile_segs = [
                k
                for k, seg in enumerate(segs)
                if seg[9] + reach_m >= ox - 1e-6
                and seg[8] - reach_m <= tx_max_m + 1e-6
                and seg[11] + reach_m >= oz - 1e-6
                and seg[10] - reach_m <= tz_max_m + 1e-6
            ]
            if not tile_segs:
                continue
            r_min_x = min(segs[k][8] for k in tile_segs) - reach_m
            r_max_x = max(segs[k][9] for k in tile_segs) + reach_m
            r_min_z = min(segs[k][10] for k in tile_segs) - reach_m
            r_max_z = max(segs[k][11] for k in tile_segs) + reach_m
            if r_min_x < t_min_x:
                t_min_x = r_min_x
            if r_max_x > t_max_x:
                t_max_x = r_max_x
            if r_min_z < t_min_z:
                t_min_z = r_min_z
            if r_max_z > t_max_z:
                t_max_z = r_max_z
            active_roads.append((r_idx, sp, tile_segs, len(tile_segs) > 20))

        if not active_roads:
            continue

        lx0 = max(0, math.floor((t_min_x - ox) / fine_cell_size - 1e-6))
        lx1 = min(tile_cells, math.ceil((t_max_x - ox) / fine_cell_size + 1e-6))
        lz0 = max(0, math.floor((t_min_z - oz) / fine_cell_size - 1e-6))
        lz1 = min(tile_cells, math.ceil((t_max_z - oz) / fine_cell_size + 1e-6))
        if lx0 > lx1 or lz0 > lz1:
            continue

        vidxs: list[int] = []
        entries: list[tuple[int, float, tuple]] = []
        for lz_i in range(lz0, lz1 + 1):
            fz_m = oz + lz_i * fine_cell_size
            base = lz_i * stride
            for lx_i in range(lx0, lx1 + 1):
                fx_m = ox + lx_i * fine_cell_size
                road_hits: list[tuple[int, float, float, float]] = []
                for r_idx, sp, tile_segs, use_buckets in active_roads:
                    if use_buckets:
                        inv_b = sp["inv_bucket"]
                        cand = sp["buckets"].get((math.floor(fx_m * inv_b), math.floor(fz_m * inv_b)))
                        if not cand:
                            continue
                    else:
                        cand = tile_segs
                    hits = _project_point_to_road_hits(
                        fx_m,
                        fz_m,
                        sp["segs"],
                        cand,
                        sp["n_segs"],
                        sp["total_length_m"],
                        sp["half_width_m"],
                        eff_blend_m,
                        sp["start_cap_fade_m"],
                        sp["end_cap_fade_m"],
                    )
                    for w_i, d_c_i, s_i in hits:
                        road_hits.append((r_idx, w_i, d_c_i, s_i))
                if road_hits:
                    w_total, domain_arg = _combine_road_hits(road_hits, fx_m, fz_m)
                    vidx = base + lx_i
                    vidxs.append(vidx)
                    entries.append((vidx, w_total, domain_arg))

        if not vidxs:
            continue
        tile_vidxs[coord] = vidxs
        tile_entries[coord] = entries
        if coord in fine_index:
            raw = gw.decode_chunk_entry(f, fine["tiles"][fine_index[coord]][3], verify_hash=True)
            decoded_tiles[coord] = _decode_fine_tile_raw(
                raw, coord[0], coord[1], tile_cells, fine_cell_size, tile_size,
                width, cell_m, pre_coarse_f, pre_coarse_i, row_major_z,
            )

    return {
        "fine": fine,
        "tile_size": tile_size,
        "tile_cells": tile_cells,
        "fine_cell_size": fine_cell_size,
        "fine_index": fine_index,
        "max_rev": max_rev,
        "tile_vidxs": tile_vidxs,
        "tile_entries": tile_entries,
        "decoded_tiles": decoded_tiles,
    }


def _collect_path_coarse_and_fine_spec(
    path_geom: dict | None,
    half_width_m: float,
    eff_blend_m: float,
    terrain_ctx: dict,
    f=None,
    manifest: dict | None = None,
    gw=None,
    road_specs: list[dict] | None = None,
) -> dict:
    """Collect coarse core/effect cells and optional fine-tile projections for a road or road network."""
    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])
    specs = _normalize_road_specs(road_specs, path_geom, half_width_m, eff_blend_m)

    # Gather unique candidate coarse grid coordinates across all road buckets.
    cand_coords: set[tuple[int, int]] = set()
    for sp in specs:
        reach_m = sp["reach_m"]
        bucket_m = sp["bucket_m"]
        inv_bucket = sp["inv_bucket"]
        gx_min = max(0, math.floor((sp["g_min_x"] - reach_m) / cell_m - 1e-6))
        gx_max = min(width - 1, math.ceil((sp["g_max_x"] + reach_m) / cell_m + 1e-6))
        gz_min = max(0, math.floor((sp["g_min_z"] - reach_m) / cell_m - 1e-6))
        gz_max = min(width - 1, math.ceil((sp["g_max_z"] + reach_m) / cell_m + 1e-6))
        if gx_min > gx_max or gz_min > gz_max:
            continue
        for bx, bz in sp["buckets"]:
            x_lo = max(gx_min, math.floor(bx * bucket_m / cell_m) - 1)
            x_hi = min(gx_max, math.ceil((bx + 1) * bucket_m / cell_m) + 1)
            z_lo = max(gz_min, math.floor(bz * bucket_m / cell_m) - 1)
            z_hi = min(gz_max, math.ceil((bz + 1) * bucket_m / cell_m) + 1)
            if x_lo > x_hi or z_lo > z_hi:
                continue
            for gz in range(z_lo, z_hi + 1):
                if math.floor(gz * cell_m * inv_bucket) != bz:
                    continue
                for gx in range(x_lo, x_hi + 1):
                    if math.floor(gx * cell_m * inv_bucket) != bx:
                        continue
                    cand_coords.add((gx, gz))

    core_cells: list[tuple[int, int, int]] = []
    effect_entries: list[tuple[int, int, int, float, tuple]] = []

    for gx, gz in sorted(cand_coords, key=lambda c: (c[1], c[0])):
        px_m = gx * cell_m
        pz_m = gz * cell_m
        road_hits: list[tuple[int, float, float, float]] = []
        for r_idx, sp in enumerate(specs):
            inv_b = sp["inv_bucket"]
            cand = sp["buckets"].get((math.floor(px_m * inv_b), math.floor(pz_m * inv_b)))
            if not cand:
                continue
            hits = _project_point_to_road_hits(
                px_m,
                pz_m,
                sp["segs"],
                cand,
                sp["n_segs"],
                sp["total_length_m"],
                sp["half_width_m"],
                eff_blend_m,
                sp["start_cap_fade_m"],
                sp["end_cap_fade_m"],
            )
            for w_i, d_c_i, s_i in hits:
                road_hits.append((r_idx, w_i, d_c_i, s_i))
        if road_hits:
            w_total, domain_arg = _combine_road_hits(road_hits, px_m, pz_m)
            src = gz * width + gx if row_major_z else gx * width + gz
            effect_entries.append((src, gx, gz, w_total, domain_arg))
            if w_total >= 1.0 - 1e-6:
                core_cells.append((src, gx, gz))

    fine_ctx = (
        _extract_path_fine_ctx(
            f, manifest, None, half_width_m, eff_blend_m, width, cell_m, gw, existing_only=False, road_specs=specs
        )
        if (f is not None and manifest is not None and gw is not None)
        else None
    )

    return {
        "core_cells": core_cells,
        "effect_entries": effect_entries,
        "road_specs": specs,
        "buckets": specs[0]["buckets"] if specs else {},
        "fine_ctx": fine_ctx,
    }


def _iter_box_fine_items(
    tx: int,
    tz: int,
    vidxs: list[int],
    tile_size: float,
    fine_cell_size: float,
    stride: int,
    cell_m: float,
    cx: float,
    cz: float,
    ca: float,
    sa: float,
    hw: float,
    hh: float,
    eff_blend: float,
):
    """Yield (vidx, weight, (lx, lz)) for fine-tile vertices inside a rotated box."""
    ox, oz = tx * tile_size, tz * tile_size
    for vidx in vidxs:
        lz_i, lx_i = divmod(vidx, stride)
        gx_f = (ox + lx_i * fine_cell_size) / cell_m
        gz_f = (oz + lz_i * fine_cell_size) / cell_m
        dx, dz = gx_f - cx, gz_f - cz
        lx = dx * ca + dz * sa
        lz = -dx * sa + dz * ca
        s = 1.0 if eff_blend <= 0.0 else _smoothstep_weight(lx, lz, hw, hh, cell_m, eff_blend)
        if s > 0.0:
            yield vidx, s, (lx, lz)


def _chunk_starts(chunks: list[bytearray]) -> list[int]:
    """Compute cumulative byte start offsets for decoded chunk slices."""
    starts: list[int] = []
    acc = 0
    for sl in chunks:
        starts.append(acc)
        acc += len(sl)
    return starts


def _locate_map_fields(raw: bytes, expected_key: str, target_fields: set[str], n_cells: int) -> dict[str, int]:
    """Scan top-level section map and return {field_name: value_start_offset}."""
    top_k, pos = mp_decode(raw, 0)
    if top_k != expected_key:
        raise ValueError(f"Expected top-level key {expected_key!r}, got {top_k!r}")
    b = raw[pos]
    pos += 1
    if 0x80 <= b <= 0x8F:
        n_fields = b & 0x0F
    elif b == 0xDE:
        n_fields = struct.unpack_from(">H", raw, pos)[0]
        pos += 2
    elif b == 0xDF:
        n_fields = struct.unpack_from(">I", raw, pos)[0]
        pos += 4
    else:
        raise ValueError(f"Expected map header for {expected_key!r}, got 0x{b:02x}")

    found: dict[str, int] = {}
    for _ in range(n_fields):
        fk, pos = mp_decode(raw, pos)
        vs = pos
        if fk in target_fields:
            found[str(fk)] = vs
            if len(found) == len(target_fields):
                break
        pos = mp_skip(raw, vs, n_cells=n_cells)
    return found


def _f32_array_data_offset(raw: bytes, arr_start: int, n_cells: int) -> int | None:
    """Return byte offset of first element if raw[arr_start:] is an n_cells f32 array, else None."""
    if arr_start >= len(raw):
        return None
    b = raw[arr_start]
    if 0x90 <= b <= 0x9F:
        n, hdr = b & 0x0F, 1
    elif b == 0xDC and arr_start + 3 <= len(raw):
        n, hdr = struct.unpack_from(">H", raw, arr_start + 1)[0], 3
    elif b == 0xDD and arr_start + 5 <= len(raw):
        n, hdr = struct.unpack_from(">I", raw, arr_start + 1)[0], 5
    else:
        return None
    if n != n_cells:
        return None
    data_off = arr_start + hdr
    if data_off + n_cells * 5 > len(raw):
        return None
    if n_cells > 0 and (raw[data_off] != 0xCA or raw[data_off + (n_cells - 1) * 5] != 0xCA):
        return None
    return data_off


def _patch_f32_cells_in_chunks(
    chunk_slices: list[bytearray],
    chunk_starts: list[int],
    c0: int,
    data_start: int,
    cell_indices: list[int],
    dirty_chunks: dict[int, bytearray],
    value: float = 0.0,
) -> None:
    """Patch f32 cells at cell_indices in chunk_slices and record modified chunks."""
    raw_f32 = b"\xca" + struct.pack(">f", float(value))
    for src in cell_indices:
        elem_off = data_start + src * 5
        for bi in range(5):
            pos = elem_off + bi
            rel_ci = bisect.bisect_right(chunk_starts, pos) - 1
            local_off = pos - chunk_starts[rel_ci]
            chunk_slices[rel_ci][local_off] = raw_f32[bi]
            dirty_chunks[c0 + rel_ci] = chunk_slices[rel_ci]


def _write_dirty_chunks(
    out_f,
    manifest: dict,
    dirty_chunks: dict[int, bytearray],
    cctx: zstandard.ZstdCompressor,
    cur_off: int,
) -> int:
    """Compress and append dirty chunks to out_f, updating manifest['body'] entries."""
    for ci in sorted(dirty_chunks):
        part = bytes(dirty_chunks[ci])
        comp = cctx.compress(part)
        out_f.write(comp)
        manifest["body"][ci] = {
            "offset": cur_off,
            "length": len(comp),
            "decoded": len(part),
            "encoded": len(part),
            "raw_hash": list(hashlib.sha256(part).digest()),
            "compressed_hash": list(hashlib.sha256(comp).digest()),
            "base": None,
        }
        cur_off += len(comp)
    return cur_off


def drain_water_in_box(
    source_save: Path,
    target_save: Path,
    box: dict,
    terrain_ctx: dict,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Zero water_depth and companion water fields inside a rotated box using chunk-local writes."""
    source_save = Path(source_save)
    target_save = Path(target_save)

    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx["cell_m"])
    n_cells = width * width
    box_cells = _collect_box_cells(box, terrain_ctx)

    gw = _gw()
    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        if manifest.get("_is_v6"):
            if not box_cells:
                return {
                    "ok": True,
                    "drained_cells": 0,
                    "drained_m3": 0.0,
                    "drained_grid_cells": [],
                    "commit_seq": prev_seq,
                    "target_name": target_save.name,
                }
            base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
            with gw.V6BaselineStore(source_save, base_id) as bstore:
                wd_vals = gw.read_v6_plane(f, manifest, bstore, "terrain.water_depth")
        else:
            wd_vals = None
            body = manifest["body"]
            key_spans = gw.index_manifest_keys(f, body)

            if "terrain" not in key_spans or not box_cells:
                return {
                    "ok": True,
                    "drained_cells": 0,
                    "drained_m3": 0.0,
                    "drained_grid_cells": [],
                    "commit_seq": prev_seq,
                    "target_name": target_save.name,
                }

            tc0, tc1 = key_spans["terrain"]
            t_chunks = [bytearray(gw.decode_chunk_entry(f, body[i])) for i in range(tc0, tc1 + 1)]
            t_raw = b"".join(t_chunks)
            t_fields = _locate_map_fields(t_raw, "terrain", {"water_depth"}, n_cells)
            wd_start = t_fields.get("water_depth")
            wd_data = _f32_array_data_offset(t_raw, wd_start, n_cells) if wd_start is not None else None
            if wd_data is None:
                return {
                    "ok": True,
                    "drained_cells": 0,
                    "drained_m3": 0.0,
                    "drained_grid_cells": [],
                    "commit_seq": prev_seq,
                    "target_name": target_save.name,
                }

            wet_cells: list[tuple[int, int, int, float]] = []
            for src, gx, gz in box_cells:
                elem_off = wd_data + src * 5
                if t_raw[elem_off] != 0xCA:
                    continue
                depth = struct.unpack_from(">f", t_raw, elem_off + 1)[0]
                if math.isfinite(depth) and depth > 0.001:
                    wet_cells.append((src, gx, gz, depth))

            if not wet_cells:
                return {
                    "ok": True,
                    "drained_cells": 0,
                    "drained_m3": 0.0,
                    "drained_grid_cells": [],
                    "commit_seq": prev_seq,
                    "target_name": target_save.name,
                }

            if check_game and is_game_running():
                raise RuntimeError("Groundwork Simulator is running. Quit the game before draining water.")

            wet_indices = [src for src, _, _, _ in wet_cells]
            all_dirty_chunks: dict[int, bytearray] = {}

            t_starts = _chunk_starts(t_chunks)
            _patch_f32_cells_in_chunks(t_chunks, t_starts, tc0, wd_data, wet_indices, all_dirty_chunks)

            companion_specs = (
                ("water_v2", {"dischargeX", "dischargeZ", "foam", "wetness", "displacementM"}),
                ("water", {"velocity_x", "velocity_z"}),
            )
            for sec_name, target_names in companion_specs:
                if sec_name not in key_spans:
                    continue
                sc0, sc1 = key_spans[sec_name]
                s_chunks = [bytearray(gw.decode_chunk_entry(f, body[i])) for i in range(sc0, sc1 + 1)]
                s_raw = b"".join(s_chunks)
                s_fields = _locate_map_fields(s_raw, sec_name, target_names, n_cells)
                s_starts = _chunk_starts(s_chunks)
                for fname in target_names:
                    arr_off = s_fields.get(fname)
                    data_off = _f32_array_data_offset(s_raw, arr_off, n_cells) if arr_off is not None else None
                    if data_off is not None:
                        _patch_f32_cells_in_chunks(s_chunks, s_starts, sc0, data_off, wet_indices, all_dirty_chunks)

    if wd_vals is not None:
        wet_cells = []
        for src, gx, gz in box_cells:
            depth = float(wd_vals[src])
            if math.isfinite(depth) and depth > 0.001:
                wet_cells.append((src, gx, gz, depth))
        if not wet_cells:
            return {
                "ok": True,
                "drained_cells": 0,
                "drained_m3": 0.0,
                "drained_grid_cells": [],
                "commit_seq": prev_seq,
                "target_name": target_save.name,
            }
        if check_game and is_game_running():
            raise RuntimeError("Groundwork Simulator is running. Quit the game before draining water.")

        wet_zero = {src: 0.0 for src, _, _, _ in wet_cells}
        plane_ids = {p.get("id") for p in (manifest.get("binary") or {}).get("planes", [])}
        plane_updates = {
            pid: wet_zero
            for pid in (
                "terrain.water_depth",
                "water_v2.discharge_x",
                "water_v2.discharge_z",
                "water_v2.foam",
                "water_v2.wetness",
                "water_v2.displacement_m",
                "water.velocity_x",
                "water.velocity_z",
            )
            if pid in plane_ids
        }

        backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
        target_save.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = target_save.with_name(target_save.name + ".tmp")
        cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
        new_seq = prev_seq + 1
        try:
            shutil.copyfile(source_save, tmp_path)
            with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f, gw.V6BaselineStore(source_save, base_id) as bstore:
                out_f.seek(0, os.SEEK_END)
                cur_off, written_pages = gw.write_v6_plane_updates(
                    out_f, src_f, manifest, bstore, plane_updates, cctx, out_f.tell()
                )
                if isinstance(manifest.get("binary"), dict):
                    manifest["binary"]["water_epoch"] = 0
                    manifest["binary"]["water_revisions"] = [0, 0]
                _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

            with open(tmp_path, "rb") as vf:
                v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
                if v_seq != new_seq:
                    raise ValueError(f"Commit sequence mismatch after water drain: {v_seq} != {new_seq}")
                for _, _, p_cidx, expected_page in written_pages:
                    v_part = gw.decode_chunk_entry(vf, v_man["body"][p_cidx], verify_hash=True)
                    if v_part != expected_page:
                        raise ValueError(f"Binary page {p_cidx} readback mismatch after water drain.")
            os.replace(tmp_path, target_save)
        except Exception:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
            raise

        cell_area = cell_m * cell_m
        drained_m3 = sum(depth * cell_area for _, _, _, depth in wet_cells)
        return {
            "ok": True,
            "drained_cells": len(wet_cells),
            "drained_m3": round(drained_m3, 1),
            "drained_grid_cells": [[gx, gz] for _, gx, gz, _ in wet_cells],
            "chunks_updated": len(written_pages),
            "commit_seq": new_seq,
            "target_name": target_save.name,
            "backup": backup_info,
        }

    backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}

    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    new_seq = prev_seq + 1

    try:
        shutil.copyfile(source_save, tmp_path)
        with open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = _write_dirty_chunks(out_f, manifest, all_dirty_chunks, cctx, out_f.tell())
            _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after water drain: {v_seq} != {new_seq}")
            for ci, expected_buf in all_dirty_chunks.items():
                v_part = gw.decode_chunk_entry(vf, v_man["body"][ci], verify_hash=True)
                if v_part != bytes(expected_buf):
                    raise ValueError(f"Chunk {ci} readback mismatch after water drain.")

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    cell_area = cell_m * cell_m
    drained_m3 = sum(depth * cell_area for _, _, _, depth in wet_cells)
    return {
        "ok": True,
        "drained_cells": len(wet_cells),
        "drained_m3": round(drained_m3, 1),
        "drained_grid_cells": [[gx, gz] for _, gx, gz, _ in wet_cells],
        "chunks_updated": len(all_dirty_chunks),
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }


def _get_buried_cell_layers(bsl_map: dict, src: int) -> list:
    """Look up buried_surface_layers entry for cell index src (int or string key)."""
    if src in bsl_map:
        return bsl_map[src]
    return bsl_map.get(str(src), [])


def get_point_soil_state(terrain_ctx: dict, gx: int, gz: int) -> dict:
    """Return soil properties and buried surface layers for a single terrain grid cell."""
    width = int(terrain_ctx["width"])
    row_major_z = bool(terrain_ctx["row_major_z"])
    gx = int(gx)
    gz = int(gz)
    if gx < 0 or gx >= width or gz < 0 or gz >= width:
        raise ValueError(f"Grid coordinates ({gx}, {gz}) out of bounds for width {width}.")

    src = gz * width + gx if row_major_z else gx * width + gz
    soil_state = terrain_ctx.get("soil_state") or {}

    mat_arr = soil_state.get("material_ids")
    material_id = int(mat_arr[src]) if mat_arr is not None and src < len(mat_arr) else None

    result: dict[str, object] = {
        "ok": True,
        "gx": gx,
        "gz": gz,
        "src": src,
        "material_id": material_id,
        "material_name": SOIL_MATERIAL_NAMES.get(material_id) if material_id is not None else None,
    }

    for key in SOIL_F32_SPECS:
        arr = soil_state.get(key)
        result[key] = round(float(arr[src]), 4) if arr is not None and src < len(arr) else None

    turf_arr = soil_state.get("turf")
    result["turf"] = int(turf_arr[src]) if turf_arr is not None and src < len(turf_arr) else None

    bsl_map = soil_state.get("buried_surface_layers") or {}
    raw_layers = _get_buried_cell_layers(bsl_map, src) if isinstance(bsl_map, dict) else []
    layers: list[dict] = []
    for layer in raw_layers:
        if isinstance(layer, dict):
            item = dict(layer)
            if "depth_m" in item:
                item["depth_m"] = round(float(item["depth_m"]), 4)
            item["material_name"] = SOIL_MATERIAL_NAMES.get(item.get("material_id"))
            layers.append(item)

    result["buried_layers"] = layers
    result["buried_total_depth_m"] = round(sum(float(l.get("depth_m", 0.0)) for l in layers), 4)

    tailings_map = soil_state.get("tailings_layers") or {}
    t_info = _get_buried_cell_layers(tailings_map, src) if isinstance(tailings_map, dict) else None
    result["tailings_layers"] = int(t_info.get("layers", 0)) if isinstance(t_info, dict) else 0
    result["tailings_thickness_m"] = round(float(t_info.get("thickness_m", 0.0)), 4) if isinstance(t_info, dict) else 0.0
    return result


def get_box_soil_stats(terrain_ctx: dict, box: dict) -> dict:
    """Summarize soil fields, materials, and buried surface layers inside a rotated box."""
    box_cells = _collect_box_cells(box, terrain_ctx)
    indices = [src for src, _, _ in box_cells]
    soil_state = terrain_ctx.get("soil_state") or {}

    fields_stats: dict[str, dict | None] = {}
    for field in list(SOIL_F32_SPECS.keys()) + ["turf"]:
        arr = soil_state.get(field)
        if arr is None or not indices:
            fields_stats[field] = None
            continue
        arr_len = len(arr)
        vals = [float(arr[src]) for src in indices if src < arr_len]
        if not vals:
            fields_stats[field] = None
            continue
        digits = 1 if field == "turf" else 4
        fields_stats[field] = {
            "min": round(min(vals), digits),
            "avg": round(sum(vals) / len(vals), digits),
            "max": round(max(vals), digits),
        }

    mat_counts_raw: dict[int, int] = {}
    mat_arr = soil_state.get("material_ids")
    if mat_arr is not None and indices:
        mat_len = len(mat_arr)
        for src in indices:
            if src < mat_len:
                mid = int(mat_arr[src])
                mat_counts_raw[mid] = mat_counts_raw.get(mid, 0) + 1
    material_counts = {
        str(mid): count
        for mid, count in sorted(mat_counts_raw.items(), key=lambda kv: (-kv[1], kv[0]))
    }

    bsl_map = soil_state.get("buried_surface_layers") or {}
    buried_cells = 0
    total_layers = 0
    max_stack = 0
    total_depth_m = 0.0
    max_cell_depth = 0.0
    if isinstance(bsl_map, dict) and indices:
        for src in indices:
            cell_layers = _get_buried_cell_layers(bsl_map, src)
            if not cell_layers:
                continue
            buried_cells += 1
            n_layers = len(cell_layers)
            total_layers += n_layers
            if n_layers > max_stack:
                max_stack = n_layers
            cell_depth = sum(float(l.get("depth_m", 0.0)) for l in cell_layers if isinstance(l, dict))
            total_depth_m += cell_depth
            if cell_depth > max_cell_depth:
                max_cell_depth = cell_depth

    buried_summary = {
        "cells": buried_cells,
        "total_layers": total_layers,
        "max_stack": max_stack,
        "total_depth_m": round(total_depth_m, 4),
        "max_cell_depth_m": round(max_cell_depth, 4),
    }

    tailings_map = soil_state.get("tailings_layers") or {}
    cell_area = float(terrain_ctx.get("cell_m", 1.0)) ** 2
    tail_cells = 0
    tail_layers = 0
    tail_vol_m3 = 0.0
    tail_max_thk = 0.0
    if isinstance(tailings_map, dict) and indices:
        for src in indices:
            t_info = _get_buried_cell_layers(tailings_map, src)
            if not isinstance(t_info, dict):
                continue
            layers_cnt = int(t_info.get("layers", 0))
            thk = float(t_info.get("thickness_m", 0.0))
            if thk > 0.0 or layers_cnt > 0:
                tail_cells += 1
                tail_layers += layers_cnt
                tail_vol_m3 += thk * cell_area
                if thk > tail_max_thk:
                    tail_max_thk = thk

    return {
        "ok": True,
        "cells": len(box_cells),
        "fields": fields_stats,
        "material_counts": material_counts,
        "material_names": {str(k): v for k, v in SOIL_MATERIAL_NAMES.items()},
        "buried": buried_summary,
        "tailings": {
            "cells": tail_cells,
            "total_layers": tail_layers,
            "total_volume_m3": round(tail_vol_m3, 2),
            "max_thickness_m": round(tail_max_thk, 3),
        },
    }


_FINE_F32_ARRAY_MAP: dict[str, int] = {
    "loose_depth": 2,
    "compaction": 3,
    "disturbance": 4,
    "fracture": 5,
    "moisture": 6,
    "cut_face_strength": 7,
    "rut_depth": 8,
    "mud_plus_depth_remaining": 10,
}

_SYNTH_F32_FIELDS: tuple[str, ...] = (
    "heights",
    "loose_depth",
    "compaction",
    "disturbance",
    "fracture",
    "moisture",
    "cut_face_strength",
    "rut_depth",
    "mud_plus_depth_remaining",
    "placed_surface_depth_m",
    "placed_surface_coverage",
)

_SYNTH_INT_FIELDS: tuple[str, ...] = (
    "material_ids",
    "turf",
    "direct_tool_contact",
    "placed_surface_color_rgb",
)


def _unpack_coarse_f32(t_raw: bytes, data_off: int, n_cells: int) -> list[float]:
    """Unpack an n_cells MsgPack f32 array (0xCA + BE f32) from t_raw."""
    view = memoryview(t_raw)[data_off : data_off + n_cells * 5]
    return [v[0] for v in struct.iter_unpack(">xf", view)]


def _unpack_coarse_int(t_raw: bytes, start_off: int, n_cells: int) -> tuple[int, list[int]] | None:
    """Decode an n_cells MsgPack integer list from t_raw, returning (end_off, list) or None."""
    end_off = mp_skip(t_raw, start_off, n_cells=n_cells)
    arr = msgpack.unpackb(t_raw[start_off:end_off], raw=False)
    if not isinstance(arr, list) or len(arr) != n_cells:
        return None
    return end_off, arr


def _solve_plane_least_squares(pts: list[tuple[float, float, float]]) -> tuple[float, float, float, float, float]:
    """Fit least-squares plane h(lx, lz) = a + b*lx + c*lz from (lx, lz, h) samples."""
    min_h = min(h for _, _, h in pts)
    max_h = max(h for _, _, h in pts)
    n = float(len(pts))
    sx = sum(p[0] for p in pts)
    sz = sum(p[1] for p in pts)
    sxx = sum(p[0] * p[0] for p in pts)
    sxz = sum(p[0] * p[1] for p in pts)
    szz = sum(p[1] * p[1] for p in pts)
    sh = sum(p[2] for p in pts)
    sxh = sum(p[0] * p[2] for p in pts)
    szh = sum(p[1] * p[2] for p in pts)

    mat = [
        [n, sx, sz, sh],
        [sx, sxx + 1e-4, sxz, sxh],
        [sz, sxz, szz + 1e-4, szh],
    ]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(mat[r][col]))
        if abs(mat[piv][col]) < 1e-10:
            return (sh / n, 0.0, 0.0, min_h, max_h)
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        diag = mat[col][col]
        for r in range(col + 1, 3):
            factor = mat[r][col] / diag
            for c_idx in range(col, 4):
                mat[r][c_idx] -= factor * mat[col][c_idx]

    c_coef = mat[2][3] / mat[2][2]
    b_coef = (mat[1][3] - mat[1][2] * c_coef) / mat[1][1]
    a_coef = (mat[0][3] - mat[0][1] * b_coef - mat[0][2] * c_coef) / mat[0][0]
    if not (math.isfinite(a_coef) and math.isfinite(b_coef) and math.isfinite(c_coef)):
        return (sh / n, 0.0, 0.0, min_h, max_h)
    return (a_coef, b_coef, c_coef, min_h, max_h)


def _fit_box_perimeter_plane(
    box: dict,
    coarse_pts: list[tuple[float, float, float]],
) -> tuple[float, float, float, float, float]:
    """Fit least-squares plane h(lx, lz) = a + b*lx + c*lz from box perimeter heights."""
    hw = float(box["hw"])
    hh = float(box["hh"])
    perim = [p for p in coarse_pts if abs(p[0]) >= hw - 1.5 or abs(p[1]) >= hh - 1.5]
    return _solve_plane_least_squares(perim if len(perim) >= 6 else coarse_pts)


def _fit_polygon_perimeter_plane(
    box_cells: list[tuple[int, int, int]],
    t_raw: bytes,
    h_off: int,
    cx: float,
    cz: float,
) -> tuple[float, float, float, float, float]:
    """Fit least-squares plane h(dx, dz) = a + b*dx + c*dz from polygon boundary cells."""
    cell_set = {(gx, gz) for _, gx, gz in box_cells}
    all_pts: list[tuple[float, float, float]] = []
    perim_pts: list[tuple[float, float, float]] = []
    for src, gx, gz in box_cells:
        h_val = struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0]
        if not math.isfinite(h_val):
            continue
        pt = (float(gx) - cx, float(gz) - cz, h_val)
        all_pts.append(pt)
        if (
            (gx - 1, gz) not in cell_set
            or (gx + 1, gz) not in cell_set
            or (gx, gz - 1) not in cell_set
            or (gx, gz + 1) not in cell_set
        ):
            perim_pts.append(pt)
    if not all_pts:
        raise ValueError("No finite height values found inside polygon for slope_fit.")
    return _solve_plane_least_squares(perim_pts if len(perim_pts) >= 6 else all_pts)


_SLOPE_DIR_SPECS: dict[str, tuple[str, int]] = {
    "north_south": ("z", -1),  # North (-hh) High -> South (+hh) Low: c = -g
    "south_north": ("z", 1),   # South (+hh) High -> North (-hh) Low: c = +g
    "west_east": ("x", -1),    # West (-hw) High -> East (+hw) Low: b = -g
    "east_west": ("x", 1),     # East (+hw) High -> West (-hw) Low: b = +g
}


def _validate_material_id(raw_v) -> int:
    """Validate and return an integer material ID in 0..6."""
    if isinstance(raw_v, bool):
        raise ValueError(f"Invalid value for soil field 'material_id': {raw_v!r}")
    val = float(raw_v)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite value for soil field 'material_id': {raw_v!r}")
    iv = int(round(val))
    if abs(val - iv) >= 1e-6 or not (0 <= iv <= 6):
        raise ValueError(f"Out-of-range or non-integer 'material_id' (expected 0..6): {raw_v!r}")
    return iv


def _collect_box_coarse_pts(
    box_cells: list[tuple[int, int, int]],
    t_raw: bytes,
    h_off: int,
    cx: float,
    cz: float,
    ca: float,
    sa: float,
) -> list[tuple[float, float, float]]:
    """Collect finite (lx, lz, h) coarse height samples in box-local coordinates."""
    pts: list[tuple[float, float, float]] = []
    for src, gx, gz in box_cells:
        h_val = struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0]
        if math.isfinite(h_val):
            dx, dz = gx - cx, gz - cz
            pts.append((dx * ca + dz * sa, -dx * sa + dz * ca, h_val))
    return pts


def _build_slope_ramp_plane(
    box: dict,
    coarse_pts: list[tuple[float, float, float]],
    cell_m: float,
    slope_dir: str,
    slope_angle_deg: float,
    slope_anchor: str,
) -> tuple[tuple[float, float, float, float, float], float]:
    """Build a directional 1D ramp plane h(lx, lz) = a + b*lx + c*lz and its slope angle."""
    hw = float(box["hw"])
    hh = float(box["hh"])
    axis, down_sign = _SLOPE_DIR_SPECS[slope_dir]
    half_span = max(1e-6, hh if axis == "z" else hw)
    u_high = down_sign * half_span
    u_low = -down_sign * half_span
    band = max(1.5 / cell_m, 0.15 * (2.0 * half_span))

    pts_u = [(lz if axis == "z" else lx, h) for lx, lz, h in coarse_pts]
    h_center = sum(h for _, h in pts_u) / len(pts_u)
    high_vals = [h for u, h in pts_u if abs(u - u_high) <= band]
    low_vals = [h for u, h in pts_u if abs(u - u_low) <= band]
    h_high_edge = (
        sum(high_vals) / len(high_vals)
        if high_vals
        else min(pts_u, key=lambda item: abs(item[0] - u_high))[1]
    )
    h_low_edge = (
        sum(low_vals) / len(low_vals)
        if low_vals
        else min(pts_u, key=lambda item: abs(item[0] - u_low))[1]
    )

    if slope_anchor == "match_ends":
        k = (h_low_edge - h_high_edge) / (u_low - u_high)
        a = 0.5 * (h_high_edge + h_low_edge)
        slope_deg = round(math.degrees(math.atan(abs(k) / cell_m)), 1)
    else:
        clamped_angle = max(0.0, min(30.0, float(slope_angle_deg)))
        g = math.tan(math.radians(clamped_angle)) * cell_m
        k = down_sign * g
        if slope_anchor == "high":
            a = h_high_edge - k * u_high
        elif slope_anchor == "low":
            a = h_low_edge - k * u_low
        else:
            a = h_center
        slope_deg = round(clamped_angle, 1)

    b = k if axis == "x" else 0.0
    c = k if axis == "z" else 0.0
    h_at_minus = a + b * (-hw if axis == "x" else 0.0) + c * (-hh if axis == "z" else 0.0)
    h_at_plus = a + b * (hw if axis == "x" else 0.0) + c * (hh if axis == "z" else 0.0)
    ramp_min_h = min(h_at_minus, h_at_plus)
    ramp_max_h = max(h_at_minus, h_at_plus)
    return (a, b, c, ramp_min_h, ramp_max_h), slope_deg


def _eval_grade_height(
    grade_mode: str,
    lx: float,
    lz: float,
    hw: float,
    hh: float,
    target_height: float,
    plane: tuple[float, float, float, float, float] | None,
) -> float:
    """Evaluate target grade height at local box coordinates (clamped to box bounds for slope_fit/slope_ramp)."""
    if grade_mode == "level_high" or plane is None:
        return target_height
    a, b, c, min_h, max_h = plane
    clx = max(-hw, min(hw, lx))
    clz = max(-hh, min(hh, lz))
    return max(min_h - 0.5, min(max_h + 0.5, a + b * clx + c * clz))


def _smoothstep_weight(
    lx: float,
    lz: float,
    hw: float,
    hh: float,
    cell_m: float,
    edge_blend_m: float,
) -> float:
    """Return C1 smoothstep blend weight in [0, 1] (1 inside core box, 0 beyond edge_blend_m)."""
    ox = max(0.0, abs(lx) - hw)
    oz = max(0.0, abs(lz) - hh)
    dist_m = math.hypot(ox, oz) * cell_m
    if dist_m <= 1e-6:
        return 1.0
    if edge_blend_m <= 1e-6 or dist_m >= edge_blend_m:
        return 0.0
    t = dist_m / edge_blend_m
    return 1.0 - t * t * (3.0 - 2.0 * t)


def _sync_tail1_depth(tail1: dict | None, vidx: int, new_pdep: float, old_pdep: float) -> bool:
    """Synchronize fine-tile tail[1] placed-surface record depth when placed_surface_depth_m changes."""
    if tail1 is None or vidx not in tail1:
        return False
    entry = tail1[vidx]
    if not isinstance(entry, list) or len(entry) < 2:
        return False
    if new_pdep <= 1e-4:
        tail1.pop(vidx, None)
        return True
    cur_tot = float(entry[0])
    if new_pdep >= old_pdep:
        if new_pdep > cur_tot:
            entry[0] = new_pdep
            return True
        return False
    denom = max(old_pdep, cur_tot, 1e-6)
    ratio = max(0.0, min(1.0, new_pdep / denom))
    entry[0] = cur_tot * ratio
    if isinstance(entry[1], list):
        entry[1] = [float(v) * ratio for v in entry[1]]
    return True


def _compute_surface_sync(
    is_core: bool,
    s: float,
    delta_h: float,
    cur_pdep: float,
    cur_pcov: float,
    cur_pcol: int,
    cur_mat: int,
    cur_turf: int,
    mat_val: int | None,
    mat_rgb: int | None,
    turf_val: int | None,
    do_grade: bool,
    has_dist_edit: bool,
) -> tuple[float | None, float | None, int | None, int | None, bool, bool, bool]:
    """Compute unified surface-layer updates shared by coarse cells and fine vertices."""
    new_pdep: float | None = None
    new_pcov: float | None = None
    new_pcol: int | None = None
    new_turf: int | None = None
    set_dtc = False
    set_dist_one = False
    set_mat = False

    if is_core:
        if mat_val is not None:
            set_mat = True
            new_pdep = max(max(0.0, delta_h), 0.15) if do_grade else max(cur_pdep, 0.15)
            new_pcov = 1.0
            new_pcol = mat_rgb
            set_dtc = True
            if turf_val is None:
                new_turf = 0
            if not has_dist_edit:
                set_dist_one = True
        elif delta_h > 0.005:
            new_pdep = cur_pdep + delta_h
            new_pcov = 1.0
            if cur_pcol == 0:
                new_pcol = SOIL_MATERIAL_SURFACE_RGB.get(cur_mat, 0x76543A)
            if turf_val is None and delta_h > 0.02:
                new_turf = 0
            set_dtc = True
        elif delta_h < -0.005:
            new_pdep = max(0.0, cur_pdep + delta_h)
            new_pcov = 0.0 if new_pdep <= 1e-4 else cur_pcov
            set_dtc = True
    else:
        if mat_val is not None and s >= 0.35:
            set_mat = True
            new_pcol = mat_rgb
        if delta_h > 0.005:
            new_pdep = cur_pdep + delta_h
            new_pcov = max(cur_pcov, min(1.0, s * 1.35))
            set_dtc = True
            if (mat_val is None or s < 0.35) and cur_pcol == 0:
                new_pcol = SOIL_MATERIAL_SURFACE_RGB.get(cur_mat, 0x76543A)
            if turf_val is None and s >= 0.4 and delta_h > 0.02:
                new_turf = int(round(cur_turf * max(0.0, 1.0 - s * 1.5)))
        elif delta_h < -0.005:
            new_pdep = max(0.0, cur_pdep + delta_h)
            new_pcov = 0.0 if new_pdep <= 1e-4 else cur_pcov
            if mat_val is not None and s >= 0.35:
                new_pdep = max(new_pdep, 0.15 * s)
                new_pcov = max(new_pcov, s)
            set_dtc = True
        elif mat_val is not None and s >= 0.35:
            new_pdep = max(cur_pdep, 0.15 * s)
            new_pcov = max(cur_pcov, s)
            set_dtc = True

    return new_pdep, new_pcov, new_pcol, new_turf, set_dtc, set_dist_one, set_mat


def _skirt_firm_value(field: str, cur_v: float, target_v: float, s: float) -> float:
    """Monotonically firm or blend a soil property on a road/grade skirt cell."""
    if field in ("compaction", "cut_face_strength"):
        return max(cur_v, target_v)
    if field in ("loose_depth", "moisture", "mud_plus_depth_remaining", "rut_depth", "fracture"):
        return min(cur_v, target_v)
    return cur_v + s * (target_v - cur_v)


def _pack_heights_msgpack_buf(heights: list[float]) -> bytes:
    """Pack a flat float array as consecutive MsgPack float32 tokens (0xCA + BE f32) for grade helpers."""
    buf = bytearray(len(heights) * 5)
    for i, h in enumerate(heights):
        off = i * 5
        buf[off] = 0xCA
        struct.pack_into(">f", buf, off + 1, float(h))
    return bytes(buf)


def _apply_graded_soil_edit(
    source_save: Path,
    target_save: Path,
    box: dict | None,
    terrain_ctx: dict,
    f32_edits: dict[str, float],
    turf_val: int | None,
    mat_val: int | None,
    clear_buried_layers: bool,
    do_grade: bool,
    eff_blend: float,
    height_fn=None,
    prepare_grade_fn=None,
    run_backup_fn=None,
    check_game: bool = True,
    firm_skirt: bool = False,
    path_geom: dict | None = None,
    half_width_m: float = 0.0,
    road_specs: list[dict] | None = None,
) -> dict:
    """Apply coarse + fine-tile soil edits, grading, surface sync, backup, atomic write, and readback verification."""
    source_save = Path(source_save)
    target_save = Path(target_save)

    is_road_edit = path_geom is not None or road_specs is not None
    if (box is None) == (not is_road_edit):
        raise ValueError("Specify exactly one of 'box' or 'path_geom'/'road_specs'.")

    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])
    n_cells = width * width

    path_spec: dict | None = None
    poly_effect_entries: list[tuple[int, int, int, float]] | None = None
    effect_box: dict | None = None
    effect_cells: list[tuple[int, int, int]] = []
    cx = cz = hw = hh = ca = sa = 0.0
    is_poly_box = box is not None and box.get("polygon") is not None
    if is_road_edit:
        path_spec = _collect_path_coarse_and_fine_spec(
            path_geom, half_width_m, eff_blend, terrain_ctx, road_specs=road_specs
        )
        box_cells = path_spec["core_cells"]
    elif is_poly_box:
        assert box is not None
        cx, cz = float(box["cx"]), float(box["cz"])
        hw, hh = float(box["hw"]), float(box["hh"])
        box_cells, poly_effect_entries = _collect_polygon_cells(
            box["polygon"], terrain_ctx, eff_blend if do_grade or (firm_skirt and eff_blend > 0.0 and bool(f32_edits)) else 0.0
        )
        effect_box = box
    else:
        assert box is not None
        box_cells = _collect_box_cells(box, terrain_ctx)
        cx, cz = float(box["cx"]), float(box["cz"])
        hw, hh = float(box["hw"]), float(box["hh"])
        angle = float(box.get("angle", 0.0))
        ca, sa = math.cos(angle), math.sin(angle)
        if eff_blend > 0.0:
            blend_grid = eff_blend / cell_m
            effect_box = {**box, "hw": hw + blend_grid, "hh": hh + blend_grid}
            effect_cells = _collect_box_cells(effect_box, terrain_ctx)
        else:
            effect_box = box
            effect_cells = box_cells

    box_indices = [src for src, _, _ in box_cells]
    if not box_indices:
        return {
            "ok": True,
            "edited_cells": 0,
            "box_cells": [],
            "fields_updated": [],
            "cleared_buried_cells": 0,
            "fine_tiles_updated": 0,
            "blended_cells": 0,
            "commit_seq": None,
            "target_name": target_save.name,
            "mode": "noop",
            "backup": {"ok": True, "skipped": True},
            "grade_meta": {},
        }

    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before editing soil.")

    need_surface_sync = (mat_val is not None) or do_grade
    need_splice = (
        (turf_val is not None)
        or (mat_val is not None)
        or bool(clear_buried_layers)
        or do_grade
        or (firm_skirt and eff_blend > 0.0 and bool(f32_edits))
    )

    gw = _gw()
    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)

    if manifest.get("_is_v6"):
        base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
        plane_ids = {p.get("id") for p in (manifest.get("binary") or {}).get("planes", [])}
        f32_to_load = set(f32_edits.keys())
        int_to_load: set[str] = set()
        if turf_val is not None:
            int_to_load.add("turf")
        if mat_val is not None:
            int_to_load.add("material_ids")
        if need_surface_sync:
            f32_to_load.update({"heights", "loose_depth", "placed_surface_depth_m", "placed_surface_coverage", "disturbance"})
            int_to_load.update({"placed_surface_color_rgb", "material_ids", "turf", "direct_tool_contact"})
        if do_grade:
            f32_to_load.add("heights")
        has_fine = isinstance(manifest.get("fine"), dict) and isinstance((manifest.get("fine") or {}).get("tiles"), list)
        if has_fine or need_surface_sync:
            f32_to_load.update(_SYNTH_F32_FIELDS)
            int_to_load.update(_SYNTH_INT_FIELDS)

        coarse_f: dict[str, list[float]] = {}
        coarse_i: dict[str, list[int]] = {}
        gwb_f: dict[str, list[float]] = {}
        gwb_i: dict[str, list[int]] = {}
        new_t_raw: bytes | None = None
        cleared_buried_cells = 0
        blended_cells = 0
        mem_height_updates: list[tuple[int, float]] = []
        mem_loose_updates: list[tuple[int, float]] = []
        mem_turf_updates: list[tuple[int, int]] = []
        mem_dist_one: list[int] = []
        mem_skirt_mats: list[int] = []
        mem_skirt_f32_updates: dict[str, list[tuple[int, float]]] = (
            {k: [] for k in f32_edits} if firm_skirt else {}
        )
        dirty_f32_cells: dict[str, dict[int, float]] = {}
        dirty_int_cells: dict[str, dict[int, int]] = {}

        with open(source_save, "rb") as f:
            meta_idx = gw.load_metadata_index(f, manifest)
            with gw.V6BaselineStore(source_save, base_id) as bstore:
                for name in f32_to_load:
                    pid = f"terrain.{name}"
                    if pid in plane_ids:
                        coarse_f[name] = gw.read_v6_plane(f, manifest, bstore, pid)
                for name in int_to_load:
                    pid = f"terrain.{name}"
                    if pid in plane_ids:
                        coarse_i[name] = gw.read_v6_plane(f, manifest, bstore, pid)
                if has_fine:
                    for name in _SYNTH_F32_FIELDS:
                        pid = f"terrain.{name}"
                        if pid in plane_ids and pid in bstore.planes:
                            gwb_f[name] = gw.read_v6_baseline_plane(manifest, bstore, pid)
                    for name in _SYNTH_INT_FIELDS:
                        pid = f"terrain.{name}"
                        if pid in plane_ids and pid in bstore.planes:
                            gwb_i[name] = gw.read_v6_baseline_plane(manifest, bstore, pid)

            pre_coarse_f = {k: list(v) for k, v in coarse_f.items()} if has_fine else {}
            pre_coarse_i = {k: list(v) for k, v in coarse_i.items()} if has_fine else {}

            if is_road_edit:
                assert path_spec is not None
                fine_ctx = _extract_path_fine_ctx(
                    f, manifest, None, half_width_m, eff_blend, width, cell_m, gw,
                    existing_only=False, pre_coarse_f=gwb_f, pre_coarse_i=gwb_i,
                    row_major_z=row_major_z, road_specs=path_spec["road_specs"],
                )
            else:
                assert effect_box is not None
                fine_ctx = _extract_fine_ctx(
                    f, manifest, effect_box, width, cell_m, gw,
                    existing_only=False, eff_blend=eff_blend if is_poly_box else 0.0,
                    pre_coarse_f=gwb_f, pre_coarse_i=gwb_i, row_major_z=row_major_z,
                )

            if clear_buried_layers and "terrain" in meta_idx["spans"]:
                t_raw = gw.read_section_raw(f, manifest, meta_idx, "terrain")
                t_fields = _locate_map_fields(t_raw, "terrain", {"buried_surface_layers"}, n_cells)
                if "buried_surface_layers" in t_fields:
                    b_start = t_fields["buried_surface_layers"]
                    bsl_val, b_end = mp_decode(t_raw, b_start)
                    if isinstance(bsl_val, dict):
                        box_idx_set = set(box_indices)
                        keys_to_del = []
                        for bk in bsl_val:
                            try:
                                if int(bk) in box_idx_set:
                                    keys_to_del.append(bk)
                            except (TypeError, ValueError):
                                continue
                        for bk in keys_to_del:
                            del bsl_val[bk]
                        cleared_buried_cells = len(keys_to_del)
                        if cleared_buried_cells > 0:
                            t_buf = bytearray(t_raw)
                            t_buf[b_start:b_end] = mp_encode(bsl_val)
                            new_t_raw = bytes(t_buf)

        grade_meta: dict = {}
        if do_grade:
            if "heights" not in coarse_f:
                raise ValueError("v6 save missing 'terrain.heights' binary plane.")
            h_buf = _pack_heights_msgpack_buf(coarse_f["heights"])
            if prepare_grade_fn is not None:
                height_fn, grade_meta = prepare_grade_fn(h_buf, 0, fine_ctx, box_cells)
            elif height_fn is None:
                raise ValueError("Grading requires height_fn or prepare_grade_fn.")

        for k, val in f32_edits.items():
            if k not in coarse_f:
                raise ValueError(f"v6 terrain missing requested binary plane 'terrain.{k}'.")
            arr = coarse_f[k]
            umap = dirty_f32_cells.setdefault(k, {})
            for src in box_indices:
                arr[src] = val
                umap[src] = val

        if turf_val is not None:
            if "turf" not in coarse_i:
                raise ValueError("v6 terrain missing requested binary plane 'terrain.turf'.")
            turf_arr = coarse_i["turf"]
            umap = dirty_int_cells.setdefault("turf", {})
            for src in box_indices:
                turf_arr[src] = turf_val
                umap[src] = turf_val

        if mat_val is not None:
            if "material_ids" not in coarse_i:
                raise ValueError("v6 terrain missing requested binary plane 'terrain.material_ids'.")
            mat_arr = coarse_i["material_ids"]
            umap = dirty_int_cells.setdefault("material_ids", {})
            for src in box_indices:
                mat_arr[src] = mat_val
                umap[src] = mat_val

        if do_grade or mat_val is not None or (firm_skirt and eff_blend > 0.0 and bool(f32_edits)):
            mat_rgb = SOIL_MATERIAL_SURFACE_RGB[mat_val] if mat_val is not None else None
            has_dist_edit = "disturbance" in f32_edits
            if path_spec is not None:
                effect_items: list[tuple[int, float, tuple]] = [
                    (src, s, domain_arg) for src, _, _, s, domain_arg in path_spec["effect_entries"]
                ]
            elif poly_effect_entries is not None:
                effect_items = [
                    (src, s, (float(gx) - cx, float(gz) - cz))
                    for src, gx, gz, s in poly_effect_entries
                ]
            else:
                effect_items = []
                for src, gx, gz in effect_cells:
                    dx, dz = gx - cx, gz - cz
                    lx = dx * ca + dz * sa
                    lz = -dx * sa + dz * ca
                    s = 1.0 if eff_blend <= 0.0 else _smoothstep_weight(lx, lz, hw, hh, cell_m, eff_blend)
                    if s > 0.0:
                        effect_items.append((src, s, (lx, lz)))

            h_arr = coarse_f.get("heights")
            loose_arr = coarse_f.get("loose_depth")
            pdep_arr = coarse_f.get("placed_surface_depth_m")
            pcov_arr = coarse_f.get("placed_surface_coverage")
            dist_arr = coarse_f.get("disturbance")
            pcol_arr = coarse_i.get("placed_surface_color_rgb")
            mat_arr = coarse_i.get("material_ids")
            turf_arr = coarse_i.get("turf")
            dtc_arr = coarse_i.get("direct_tool_contact")

            for src, s, domain_arg in effect_items:
                is_core = s >= 1.0 - 1e-6
                if not is_core:
                    blended_cells += 1

                cur_h = float(pre_coarse_f["heights"][src]) if "heights" in pre_coarse_f else (float(h_arr[src]) if h_arr is not None else 0.0)
                cur_loose = float(pre_coarse_f["loose_depth"][src]) if "loose_depth" in pre_coarse_f else (float(loose_arr[src]) if loose_arr is not None else 0.0)
                cur_pdep = float(pre_coarse_f["placed_surface_depth_m"][src]) if "placed_surface_depth_m" in pre_coarse_f else (float(pdep_arr[src]) if pdep_arr is not None else 0.0)
                cur_pcov = float(pre_coarse_f["placed_surface_coverage"][src]) if "placed_surface_coverage" in pre_coarse_f else (float(pcov_arr[src]) if pcov_arr is not None else 0.0)
                cur_turf = int(pre_coarse_i["turf"][src]) if "turf" in pre_coarse_i else (int(turf_arr[src]) if turf_arr is not None else 0)
                cur_pcol = int(pre_coarse_i["placed_surface_color_rgb"][src]) if "placed_surface_color_rgb" in pre_coarse_i else (int(pcol_arr[src]) if pcol_arr is not None else 0)
                cur_mat = int(pre_coarse_i["material_ids"][src]) if "material_ids" in pre_coarse_i else (int(mat_arr[src]) if mat_arr is not None else 1)

                delta_h = 0.0
                if do_grade and h_arr is not None:
                    h_edge = height_fn(*domain_arg)
                    new_h = cur_h + s * (h_edge - cur_h)
                    delta_h = new_h - cur_h
                    h_arr[src] = new_h
                    dirty_f32_cells.setdefault("heights", {})[src] = new_h
                    mem_height_updates.append((src, new_h))
                    if loose_arr is not None and not (is_core and "loose_depth" in f32_edits) and not (not is_core and firm_skirt):
                        new_loose = (cur_loose + delta_h) if delta_h >= 0.0 else max(0.0, cur_loose + delta_h)
                        loose_arr[src] = new_loose
                        dirty_f32_cells.setdefault("loose_depth", {})[src] = new_loose
                        mem_loose_updates.append((src, new_loose))

                if firm_skirt and not is_core:
                    for fk, fval in f32_edits.items():
                        cur_fv = float(pre_coarse_f[fk][src]) if fk in pre_coarse_f else float(coarse_f[fk][src])
                        new_fv = _skirt_firm_value(fk, cur_fv, fval, s)
                        coarse_f[fk][src] = new_fv
                        dirty_f32_cells.setdefault(fk, {})[src] = new_fv
                        mem_skirt_f32_updates[fk].append((src, new_fv))

                if do_grade or mat_val is not None:
                    new_pdep, new_pcov, new_pcol, new_turf, set_dtc, set_dist_one, set_mat = _compute_surface_sync(
                        is_core, s, delta_h, cur_pdep, cur_pcov, cur_pcol, cur_mat, cur_turf,
                        mat_val, mat_rgb, turf_val, do_grade, has_dist_edit,
                    )
                    if set_mat and not is_core and mat_val is not None and mat_arr is not None:
                        mat_arr[src] = mat_val
                        dirty_int_cells.setdefault("material_ids", {})[src] = mat_val
                        mem_skirt_mats.append(src)
                    if new_pdep is not None and pdep_arr is not None:
                        pdep_arr[src] = new_pdep
                        dirty_f32_cells.setdefault("placed_surface_depth_m", {})[src] = new_pdep
                    if new_pcov is not None and pcov_arr is not None:
                        pcov_arr[src] = new_pcov
                        dirty_f32_cells.setdefault("placed_surface_coverage", {})[src] = new_pcov
                    if new_pcol is not None and pcol_arr is not None:
                        pcol_arr[src] = new_pcol
                        dirty_int_cells.setdefault("placed_surface_color_rgb", {})[src] = new_pcol
                    if new_turf is not None and turf_arr is not None:
                        turf_arr[src] = new_turf
                        dirty_int_cells.setdefault("turf", {})[src] = new_turf
                        mem_turf_updates.append((src, new_turf))
                    if set_dtc and dtc_arr is not None:
                        dtc_arr[src] = 255
                        dirty_int_cells.setdefault("direct_tool_contact", {})[src] = 255
                    if set_dist_one and dist_arr is not None:
                        dist_arr[src] = 1.0
                        dirty_f32_cells.setdefault("disturbance", {})[src] = 1.0
                        mem_dist_one.append(src)

        encoded_fine_tiles: list[tuple[int, int, int, bytes]] = []
        if fine_ctx is not None:
            next_rev = int(fine_ctx["max_rev"])
            has_array_edits = bool(f32_edits) or (turf_val is not None) or (mat_val is not None) or do_grade
            tile_cells = int(fine_ctx["tile_cells"])
            stride = tile_cells + 1
            fine_cell_size = float(fine_ctx["fine_cell_size"])
            tile_size = float(fine_ctx["tile_size"])
            mat_rgb = SOIL_MATERIAL_SURFACE_RGB[mat_val] if mat_val is not None else None
            has_dist_edit = "disturbance" in f32_edits

            for coord, vidxs in fine_ctx["tile_vidxs"].items():
                tx, tz = coord
                tile = fine_ctx["decoded_tiles"].get(coord)
                synthesized = False
                if tile is None:
                    if not need_surface_sync:
                        continue
                    tile = _synthesize_gwtile03(
                        tx, tz, next_rev + 1, tile_cells, fine_cell_size, tile_size,
                        pre_coarse_f, pre_coarse_i, width, cell_m, row_major_z,
                        mobilized_zero=True,
                    )
                    tile["magic"] = b"GWTILE05"
                    synthesized = True

                arr = tile["arrays"]
                tail = tile.get("tail")
                tail0 = tail[0] if isinstance(tail, list) and len(tail) > 0 and isinstance(tail[0], dict) else None
                tail1 = tail[1] if isinstance(tail, list) and len(tail) > 1 and isinstance(tail[1], dict) else None
                tile_changed = synthesized or has_array_edits
                tile_items = (
                    fine_ctx["tile_entries"][coord]
                    if "tile_entries" in fine_ctx
                    else _iter_box_fine_items(
                        tx, tz, vidxs, tile_size, fine_cell_size, stride, cell_m, cx, cz, ca, sa, hw, hh, eff_blend
                    )
                )

                for vidx, s, domain_arg in tile_items:
                    is_core = s >= 1.0 - 1e-6
                    cur_fh = float(arr[1][vidx])
                    cur_fl = float(arr[2][vidx])
                    cur_fpdep = float(arr[11][vidx])
                    cur_fpcov = float(arr[12][vidx])

                    if is_core:
                        for fk, fval in f32_edits.items():
                            arr[_FINE_F32_ARRAY_MAP[fk]][vidx] = fval
                            if fk == "loose_depth":
                                arr[9][vidx] = fval
                        if turf_val is not None:
                            arr[0][vidx] = turf_val
                            arr[14][vidx] = turf_val
                    elif firm_skirt:
                        for fk, fval in f32_edits.items():
                            arr_i = _FINE_F32_ARRAY_MAP[fk]
                            cur_fv = float(arr[arr_i][vidx])
                            new_fv = _skirt_firm_value(fk, cur_fv, fval, s)
                            arr[arr_i][vidx] = new_fv
                            if fk == "loose_depth":
                                arr[9][vidx] = min(float(arr[9][vidx]), new_fv)

                    delta_fh = 0.0
                    if do_grade:
                        h_edge = height_fn(*domain_arg)
                        new_fh = cur_fh + s * (h_edge - cur_fh)
                        delta_fh = new_fh - cur_fh
                        arr[1][vidx] = new_fh
                        if not (is_core and "loose_depth" in f32_edits) and not (not is_core and firm_skirt):
                            new_fl = (cur_fl + delta_fh) if delta_fh >= 0.0 else max(0.0, cur_fl + delta_fh)
                            arr[2][vidx] = new_fl
                            if delta_fh >= 0.0:
                                arr[9][vidx] = max(float(arr[9][vidx]), new_fl)
                            else:
                                arr[9][vidx] = min(float(arr[9][vidx]), new_fl)

                    if do_grade or mat_val is not None:
                        new_fpdep, new_fpcov, new_fpcol, new_fturf, set_fdtc, set_fdist, set_fmat = _compute_surface_sync(
                            is_core, s, delta_fh, cur_fpdep, cur_fpcov,
                            int(arr[20][vidx]), int(arr[13][vidx]), int(arr[14][vidx]),
                            mat_val, mat_rgb, turf_val, do_grade, has_dist_edit,
                        )
                        if set_fmat and mat_val is not None:
                            arr[13][vidx] = mat_val
                        if new_fpdep is not None:
                            arr[11][vidx] = new_fpdep
                            if _sync_tail1_depth(tail1, vidx, new_fpdep, cur_fpdep):
                                tile_changed = True
                        if new_fpcov is not None:
                            arr[12][vidx] = new_fpcov
                        if new_fpcol is not None:
                            arr[20][vidx] = new_fpcol
                        if new_fturf is not None:
                            arr[0][vidx] = new_fturf
                            arr[14][vidx] = new_fturf
                        if set_fdtc:
                            arr[15][vidx] = 255
                        if set_fdist:
                            arr[4][vidx] = 1.0

                    popped_tail0 = False
                    if is_core and clear_buried_layers and tail0 is not None:
                        if tail0.pop(vidx, None) is not None:
                            popped_tail0 = True
                        if tail0.pop(str(vidx), None) is not None:
                            popped_tail0 = True
                        if popped_tail0:
                            tile_changed = True

                    if has_array_edits or popped_tail0:
                        arr[16][vidx] = 1
                        arr[17][vidx] = 255

                if tile_changed:
                    next_rev += 1
                    tile["rev"] = next_rev
                    if isinstance(tail, list) and len(tail) >= 3:
                        tail[2] = True
                    ref_tile = _synthesize_gwtile03(
                        tx, tz, 0, tile_cells, fine_cell_size, tile_size,
                        gwb_f, gwb_i, width, cell_m, row_major_z,
                        mobilized_zero=True,
                    ) if tile["magic"] == b"GWTILE05" else None
                    encoded_fine_tiles.append((tx, tz, next_rev, _encode_gwtile(tile, ref_tile=ref_tile)))

        backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
        target_save.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = target_save.with_name(target_save.name + ".tmp")
        cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
        new_seq = prev_seq + 1
        plane_updates = {f"terrain.{k}": umap for k, umap in dirty_f32_cells.items() if umap}
        for k, umap in dirty_int_cells.items():
            if umap:
                plane_updates[f"terrain.{k}"] = umap

        try:
            shutil.copyfile(source_save, tmp_path)
            with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f, gw.V6BaselineStore(source_save, base_id) as bstore:
                out_f.seek(0, os.SEEK_END)
                cur_off = out_f.tell()
                if new_t_raw is not None:
                    cur_off = gw.apply_section_replacements(
                        out_f, src_f, manifest, meta_idx, {"terrain": new_t_raw}, cctx, cur_off
                    )
                cur_off, written_pages = gw.write_v6_plane_updates(
                    out_f, src_f, manifest, bstore, plane_updates, cctx, cur_off
                )
                cur_off = _write_fine_tiles(out_f, manifest, fine_ctx, encoded_fine_tiles, cctx, cur_off)
                if isinstance(manifest.get("binary"), dict):
                    manifest["binary"]["epochs"] = [0, 0, 0]
                _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

            with open(tmp_path, "rb") as vf:
                v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
                if v_seq != new_seq:
                    raise ValueError(f"Commit sequence mismatch after soil edit: {v_seq} != {new_seq}")
                if new_t_raw is not None:
                    v_meta_idx = gw.load_metadata_index(vf, v_man)
                    v_raw = gw.read_section_raw(vf, v_man, v_meta_idx, "terrain", verify_hash=True)
                    if v_raw != new_t_raw:
                        raise ValueError("Terrain section readback mismatch after soil splice.")
                for _, _, p_cidx, expected_page in written_pages:
                    v_part = gw.decode_chunk_entry(vf, v_man["body"][p_cidx], verify_hash=True)
                    if v_part != expected_page:
                        raise ValueError(f"Binary page {p_cidx} readback mismatch after soil edit.")
                _verify_fine_tiles_readback(vf, v_man, encoded_fine_tiles, gw)

            os.replace(tmp_path, target_save)
        except Exception:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
            raise

        if target_save.resolve() == source_save.resolve():
            if do_grade and mem_height_updates and terrain_ctx.get("heights") is not None:
                mem_heights = terrain_ctx["heights"]
                h_len = len(mem_heights)
                for src, new_h in mem_height_updates:
                    if src < h_len:
                        mem_heights[src] = new_h
            if isinstance(terrain_ctx.get("soil_state"), dict):
                soil_state = terrain_ctx["soil_state"]
                for k, val in f32_edits.items():
                    arr = soil_state.get(k)
                    if arr is not None:
                        arr_len = len(arr)
                        for src in box_indices:
                            if src < arr_len:
                                arr[src] = val
                for k, updates in mem_skirt_f32_updates.items():
                    if not updates:
                        continue
                    arr = soil_state.get(k)
                    if arr is not None:
                        arr_len = len(arr)
                        for src, new_fv in updates:
                            if src < arr_len:
                                arr[src] = new_fv
                if mem_loose_updates and soil_state.get("loose_depth") is not None:
                    mem_loose = soil_state["loose_depth"]
                    l_len = len(mem_loose)
                    for src, new_loose in mem_loose_updates:
                        if src < l_len:
                            mem_loose[src] = new_loose
                for arr_name, arr_val in (("turf", turf_val), ("material_ids", mat_val)):
                    if arr_val is not None:
                        mem_arr = soil_state.get(arr_name)
                        if mem_arr is not None:
                            arr_len = len(mem_arr)
                            for src in box_indices:
                                if src < arr_len:
                                    mem_arr[src] = arr_val
                if mem_skirt_mats and mat_val is not None and soil_state.get("material_ids") is not None:
                    mem_mat = soil_state["material_ids"]
                    m_len = len(mem_mat)
                    for src in mem_skirt_mats:
                        if src < m_len:
                            mem_mat[src] = mat_val
                if mem_turf_updates and soil_state.get("turf") is not None:
                    mem_turf = soil_state["turf"]
                    t_len = len(mem_turf)
                    for src, new_turf in mem_turf_updates:
                        if src < t_len:
                            mem_turf[src] = new_turf
                if mem_dist_one and soil_state.get("disturbance") is not None:
                    mem_dist = soil_state["disturbance"]
                    d_len = len(mem_dist)
                    for src in mem_dist_one:
                        if src < d_len:
                            mem_dist[src] = 1.0
                if clear_buried_layers:
                    bsl_map = soil_state.get("buried_surface_layers")
                    if isinstance(bsl_map, dict):
                        for src in box_indices:
                            bsl_map.pop(src, None)
                            bsl_map.pop(str(src), None)

        fields_updated = list(f32_edits.keys())
        if turf_val is not None:
            fields_updated.append("turf")
        if mat_val is not None:
            fields_updated.append("material_id")
        if do_grade:
            fields_updated.append("heights")

        return {
            "ok": True,
            "edited_cells": len(box_indices),
            "box_cells": box_cells,
            "fields_updated": fields_updated,
            "cleared_buried_cells": cleared_buried_cells,
            "fine_tiles_updated": len(encoded_fine_tiles),
            "blended_cells": blended_cells,
            "commit_seq": new_seq,
            "target_name": target_save.name,
            "mode": "section_splice" if new_t_raw is not None else "chunk_patch",
            "backup": backup_info,
            "grade_meta": grade_meta,
        }

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        body = manifest["body"]
        key_spans = gw.index_manifest_keys(f, body)
        if "terrain" not in key_spans:
            raise ValueError("Save file does not contain a 'terrain' section.")
        tc0, tc1 = key_spans["terrain"]
        t_chunks = [bytearray(gw.decode_chunk_entry(f, body[i])) for i in range(tc0, tc1 + 1)]
        if is_road_edit:
            assert path_spec is not None
            fine_ctx = _extract_path_fine_ctx(
                f,
                manifest,
                None,
                half_width_m,
                eff_blend,
                width,
                cell_m,
                gw,
                existing_only=False,
                road_specs=path_spec["road_specs"],
            )
        else:
            assert effect_box is not None
            fine_ctx = _extract_fine_ctx(
                f, manifest, effect_box, width, cell_m, gw, existing_only=False, eff_blend=eff_blend if is_poly_box else 0.0
            )

    need_synthesize = (
        need_surface_sync
        and fine_ctx is not None
        and any(coord not in fine_ctx["decoded_tiles"] for coord in fine_ctx["tile_vidxs"])
    )

    target_set: set[str] = set(f32_edits.keys())
    if turf_val is not None:
        target_set.add("turf")
    if mat_val is not None:
        target_set.add("material_ids")
    if clear_buried_layers:
        target_set.add("buried_surface_layers")
    if need_surface_sync:
        target_set.update({
            "heights",
            "loose_depth",
            "placed_surface_color_rgb",
            "placed_surface_coverage",
            "placed_surface_depth_m",
            "turf",
            "disturbance",
            "direct_tool_contact",
            "material_ids",
        })
    if need_synthesize:
        target_set.update(_SYNTH_F32_FIELDS)
        target_set.update(_SYNTH_INT_FIELDS)

    t_raw = b"".join(t_chunks)
    t_fields = _locate_map_fields(t_raw, "terrain", target_set, n_cells)

    f32_offsets: dict[str, int] = {}
    for k in f32_edits:
        if k not in t_fields:
            raise ValueError(f"Terrain section missing requested field {k!r}.")
        data_off = _f32_array_data_offset(t_raw, t_fields[k], n_cells)
        if data_off is None:
            raise ValueError(f"Terrain field {k!r} is not a {n_cells}-element f32 array.")
        f32_offsets[k] = data_off

    if turf_val is not None and "turf" not in t_fields:
        raise ValueError("Terrain section missing requested field 'turf'.")
    if mat_val is not None and "material_ids" not in t_fields:
        raise ValueError("Terrain section missing requested field 'material_ids'.")
    if do_grade and "heights" not in t_fields:
        raise ValueError("Terrain section missing required field 'heights'.")

    # Snapshot pre-edit coarse arrays before mutating terrain if any fine tiles must be synthesized.
    pre_coarse_f: dict[str, list[float]] = {}
    pre_coarse_i: dict[str, list[int]] = {}
    int_arrays: dict[str, tuple[int, int, list[int]]] = {}

    if need_splice:
        int_to_extract: set[str] = set()
        if turf_val is not None or need_surface_sync:
            int_to_extract.add("turf")
        if mat_val is not None or need_surface_sync:
            int_to_extract.add("material_ids")
        if need_surface_sync:
            int_to_extract.add("placed_surface_color_rgb")
            int_to_extract.add("direct_tool_contact")
        if need_synthesize:
            int_to_extract.update(_SYNTH_INT_FIELDS)

        for name in int_to_extract:
            if name not in t_fields:
                continue
            a_start = t_fields[name]
            unpacked = _unpack_coarse_int(t_raw, a_start, n_cells)
            if unpacked is None:
                if (name == "turf" and turf_val is not None) or (name == "material_ids" and mat_val is not None):
                    raise ValueError(f"Terrain {name!r} field is not a {n_cells}-element array.")
                continue
            a_end, arr = unpacked
            int_arrays[name] = (a_start, a_end, arr)
            if need_synthesize and name in _SYNTH_INT_FIELDS:
                pre_coarse_i[name] = list(arr)

    if need_synthesize:
        for name in _SYNTH_F32_FIELDS:
            if name in t_fields:
                off = _f32_array_data_offset(t_raw, t_fields[name], n_cells)
                if off is not None:
                    pre_coarse_f[name] = _unpack_coarse_f32(t_raw, off, n_cells)

    grade_meta: dict = {}
    if do_grade:
        h_off = _f32_array_data_offset(t_raw, t_fields["heights"], n_cells)
        if h_off is None:
            raise ValueError(f"Terrain field 'heights' is not a {n_cells}-element f32 array.")
        f32_offsets["heights"] = h_off
        if prepare_grade_fn is not None:
            height_fn, grade_meta = prepare_grade_fn(t_raw, h_off, fine_ctx, box_cells)
        elif height_fn is None:
            raise ValueError("Grading requires height_fn or prepare_grade_fn.")

    dirty_chunks: dict[int, bytearray] = {}
    new_t_raw: bytes | None = None
    cleared_buried_cells = 0
    blended_cells = 0
    mem_height_updates: list[tuple[int, float]] = []
    mem_loose_updates: list[tuple[int, float]] = []
    mem_turf_updates: list[tuple[int, int]] = []
    mem_dist_one: list[int] = []
    mem_skirt_mats: list[int] = []
    mem_skirt_f32_updates: dict[str, list[tuple[int, float]]] = (
        {k: [] for k in f32_edits} if firm_skirt else {}
    )

    if not need_splice:
        t_starts = _chunk_starts(t_chunks)
        for k, val in f32_edits.items():
            _patch_f32_cells_in_chunks(
                t_chunks,
                t_starts,
                tc0,
                f32_offsets[k],
                box_indices,
                dirty_chunks,
                value=val,
            )
    else:
        t_buf = bytearray(t_raw)
        for k, val in f32_edits.items():
            packed = b"\xca" + struct.pack(">f", val)
            data_off = f32_offsets[k]
            for src in box_indices:
                pos = data_off + src * 5
                t_buf[pos : pos + 5] = packed

        for opt_f32 in ("heights", "loose_depth", "placed_surface_depth_m", "placed_surface_coverage", "disturbance"):
            if opt_f32 not in f32_offsets and opt_f32 in t_fields:
                opt_off = _f32_array_data_offset(t_raw, t_fields[opt_f32], n_cells)
                if opt_off is not None:
                    f32_offsets[opt_f32] = opt_off

        modified_int_names: set[str] = set()
        if turf_val is not None and "turf" in int_arrays:
            turf_arr = int_arrays["turf"][2]
            for src in box_indices:
                turf_arr[src] = turf_val
            modified_int_names.add("turf")
        if mat_val is not None and "material_ids" in int_arrays:
            mat_arr = int_arrays["material_ids"][2]
            for src in box_indices:
                mat_arr[src] = mat_val
            modified_int_names.add("material_ids")

        h_off = f32_offsets.get("heights")
        loose_off = f32_offsets.get("loose_depth")
        pdep_off = f32_offsets.get("placed_surface_depth_m")
        pcov_off = f32_offsets.get("placed_surface_coverage")
        dist_off = f32_offsets.get("disturbance")
        pcol_arr = int_arrays["placed_surface_color_rgb"][2] if "placed_surface_color_rgb" in int_arrays else None
        mat_arr = int_arrays["material_ids"][2] if "material_ids" in int_arrays else None
        turf_arr = int_arrays["turf"][2] if "turf" in int_arrays else None
        dtc_arr = int_arrays["direct_tool_contact"][2] if "direct_tool_contact" in int_arrays else None

        if do_grade or mat_val is not None or (firm_skirt and eff_blend > 0.0 and bool(f32_edits)):
            packed_one = b"\xca" + struct.pack(">f", 1.0)
            mat_rgb = SOIL_MATERIAL_SURFACE_RGB[mat_val] if mat_val is not None else None
            has_dist_edit = "disturbance" in f32_edits
            if path_spec is not None:
                effect_items: list[tuple[int, float, tuple]] = [
                    (src, s, domain_arg) for src, _, _, s, domain_arg in path_spec["effect_entries"]
                ]
            elif poly_effect_entries is not None:
                effect_items = [
                    (src, s, (float(gx) - cx, float(gz) - cz))
                    for src, gx, gz, s in poly_effect_entries
                ]
            else:
                effect_items = []
                for src, gx, gz in effect_cells:
                    dx, dz = gx - cx, gz - cz
                    lx = dx * ca + dz * sa
                    lz = -dx * sa + dz * ca
                    s = 1.0 if eff_blend <= 0.0 else _smoothstep_weight(lx, lz, hw, hh, cell_m, eff_blend)
                    if s > 0.0:
                        effect_items.append((src, s, (lx, lz)))

            for src, s, domain_arg in effect_items:
                is_core = s >= 1.0 - 1e-6
                if not is_core:
                    blended_cells += 1

                cur_h = struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0] if h_off is not None else 0.0
                cur_loose = struct.unpack_from(">f", t_raw, loose_off + src * 5 + 1)[0] if loose_off is not None else 0.0
                cur_pdep = struct.unpack_from(">f", t_raw, pdep_off + src * 5 + 1)[0] if pdep_off is not None else 0.0
                cur_pcov = struct.unpack_from(">f", t_raw, pcov_off + src * 5 + 1)[0] if pcov_off is not None else 0.0
                cur_turf = int(turf_arr[src]) if turf_arr is not None else 0
                cur_pcol = int(pcol_arr[src]) if pcol_arr is not None else 0
                cur_mat = int(mat_arr[src]) if mat_arr is not None else 1

                delta_h = 0.0
                if do_grade and h_off is not None:
                    h_edge = height_fn(*domain_arg)
                    new_h = cur_h + s * (h_edge - cur_h)
                    delta_h = new_h - cur_h
                    t_buf[h_off + src * 5 : h_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_h)
                    mem_height_updates.append((src, new_h))
                    if loose_off is not None and not (is_core and "loose_depth" in f32_edits) and not (not is_core and firm_skirt):
                        new_loose = (cur_loose + delta_h) if delta_h >= 0.0 else max(0.0, cur_loose + delta_h)
                        t_buf[loose_off + src * 5 : loose_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_loose)
                        mem_loose_updates.append((src, new_loose))

                if firm_skirt and not is_core:
                    for fk, fval in f32_edits.items():
                        pos = f32_offsets[fk] + src * 5
                        cur_fv = struct.unpack_from(">f", t_raw, pos + 1)[0]
                        new_fv = _skirt_firm_value(fk, cur_fv, fval, s)
                        t_buf[pos : pos + 5] = b"\xca" + struct.pack(">f", new_fv)
                        mem_skirt_f32_updates[fk].append((src, new_fv))

                if do_grade or mat_val is not None:
                    new_pdep, new_pcov, new_pcol, new_turf, set_dtc, set_dist_one, set_mat = _compute_surface_sync(
                        is_core,
                        s,
                        delta_h,
                        cur_pdep,
                        cur_pcov,
                        cur_pcol,
                        cur_mat,
                        cur_turf,
                        mat_val,
                        mat_rgb,
                        turf_val,
                        do_grade,
                        has_dist_edit,
                    )
                    if set_mat and not is_core and mat_val is not None and mat_arr is not None:
                        mat_arr[src] = mat_val
                        modified_int_names.add("material_ids")
                        mem_skirt_mats.append(src)
                    if new_pdep is not None and pdep_off is not None:
                        t_buf[pdep_off + src * 5 : pdep_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_pdep)
                    if new_pcov is not None and pcov_off is not None:
                        t_buf[pcov_off + src * 5 : pcov_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_pcov)
                    if new_pcol is not None and pcol_arr is not None:
                        pcol_arr[src] = new_pcol
                        modified_int_names.add("placed_surface_color_rgb")
                    if new_turf is not None and turf_arr is not None:
                        turf_arr[src] = new_turf
                        modified_int_names.add("turf")
                        mem_turf_updates.append((src, new_turf))
                    if set_dtc and dtc_arr is not None:
                        dtc_arr[src] = 255
                        modified_int_names.add("direct_tool_contact")
                    if set_dist_one and dist_off is not None:
                        t_buf[dist_off + src * 5 : dist_off + src * 5 + 5] = packed_one
                        mem_dist_one.append(src)

        replacements: list[tuple[int, int, bytes]] = [
            (int_arrays[name][0], int_arrays[name][1], msgpack.packb(int_arrays[name][2], use_bin_type=True))
            for name in modified_int_names
        ]

        if clear_buried_layers and "buried_surface_layers" in t_fields:
            b_start = t_fields["buried_surface_layers"]
            bsl_val, b_end = mp_decode(t_raw, b_start)
            if isinstance(bsl_val, dict):
                box_idx_set = set(box_indices)
                keys_to_del = []
                for bk in bsl_val:
                    try:
                        if int(bk) in box_idx_set:
                            keys_to_del.append(bk)
                    except (TypeError, ValueError):
                        continue
                for bk in keys_to_del:
                    del bsl_val[bk]
                cleared_buried_cells = len(keys_to_del)
                if cleared_buried_cells > 0:
                    replacements.append((b_start, b_end, mp_encode(bsl_val)))

        for r_start, r_end, new_bytes in sorted(replacements, key=lambda r: r[0], reverse=True):
            t_buf[r_start:r_end] = new_bytes
        new_t_raw = bytes(t_buf)

    # Apply edits to overlapping fine tiles (existing, or synthesized when need_surface_sync).
    encoded_fine_tiles: list[tuple[int, int, int, bytes]] = []
    if fine_ctx is not None:
        next_rev = int(fine_ctx["max_rev"])
        has_array_edits = bool(f32_edits) or (turf_val is not None) or (mat_val is not None) or do_grade
        tile_cells = int(fine_ctx["tile_cells"])
        stride = tile_cells + 1
        fine_cell_size = float(fine_ctx["fine_cell_size"])
        tile_size = float(fine_ctx["tile_size"])
        mat_rgb = SOIL_MATERIAL_SURFACE_RGB[mat_val] if mat_val is not None else None
        has_dist_edit = "disturbance" in f32_edits

        for coord, vidxs in fine_ctx["tile_vidxs"].items():
            tx, tz = coord
            tile = fine_ctx["decoded_tiles"].get(coord)
            synthesized = False
            if tile is None:
                if not need_surface_sync:
                    continue
                tile = _synthesize_gwtile03(
                    tx,
                    tz,
                    next_rev + 1,
                    tile_cells,
                    fine_cell_size,
                    tile_size,
                    pre_coarse_f,
                    pre_coarse_i,
                    width,
                    cell_m,
                    row_major_z,
                )
                synthesized = True

            arr = tile["arrays"]
            tail = tile.get("tail")
            tail0 = tail[0] if isinstance(tail, list) and len(tail) > 0 and isinstance(tail[0], dict) else None
            tail1 = tail[1] if isinstance(tail, list) and len(tail) > 1 and isinstance(tail[1], dict) else None
            tile_changed = synthesized or has_array_edits
            tile_items = (
                fine_ctx["tile_entries"][coord]
                if "tile_entries" in fine_ctx
                else _iter_box_fine_items(
                    tx, tz, vidxs, tile_size, fine_cell_size, stride, cell_m, cx, cz, ca, sa, hw, hh, eff_blend
                )
            )

            for vidx, s, domain_arg in tile_items:
                is_core = s >= 1.0 - 1e-6

                cur_fh = float(arr[1][vidx])
                cur_fl = float(arr[2][vidx])
                cur_fpdep = float(arr[11][vidx])
                cur_fpcov = float(arr[12][vidx])

                if is_core:
                    for fk, fval in f32_edits.items():
                        arr[_FINE_F32_ARRAY_MAP[fk]][vidx] = fval
                        if fk == "loose_depth":
                            arr[9][vidx] = fval
                    if turf_val is not None:
                        arr[0][vidx] = turf_val
                        arr[14][vidx] = turf_val
                elif firm_skirt:
                    for fk, fval in f32_edits.items():
                        arr_i = _FINE_F32_ARRAY_MAP[fk]
                        cur_fv = float(arr[arr_i][vidx])
                        new_fv = _skirt_firm_value(fk, cur_fv, fval, s)
                        arr[arr_i][vidx] = new_fv
                        if fk == "loose_depth":
                            arr[9][vidx] = min(float(arr[9][vidx]), new_fv)

                delta_fh = 0.0
                if do_grade:
                    h_edge = height_fn(*domain_arg)
                    new_fh = cur_fh + s * (h_edge - cur_fh)
                    delta_fh = new_fh - cur_fh
                    arr[1][vidx] = new_fh
                    if not (is_core and "loose_depth" in f32_edits) and not (not is_core and firm_skirt):
                        new_fl = (cur_fl + delta_fh) if delta_fh >= 0.0 else max(0.0, cur_fl + delta_fh)
                        arr[2][vidx] = new_fl
                        if delta_fh >= 0.0:
                            arr[9][vidx] = max(float(arr[9][vidx]), new_fl)
                        else:
                            arr[9][vidx] = min(float(arr[9][vidx]), new_fl)

                if do_grade or mat_val is not None:
                    new_fpdep, new_fpcov, new_fpcol, new_fturf, set_fdtc, set_fdist, set_fmat = _compute_surface_sync(
                        is_core,
                        s,
                        delta_fh,
                        cur_fpdep,
                        cur_fpcov,
                        int(arr[20][vidx]),
                        int(arr[13][vidx]),
                        int(arr[14][vidx]),
                        mat_val,
                        mat_rgb,
                        turf_val,
                        do_grade,
                        has_dist_edit,
                    )
                    if set_fmat and mat_val is not None:
                        arr[13][vidx] = mat_val
                    if new_fpdep is not None:
                        arr[11][vidx] = new_fpdep
                        if _sync_tail1_depth(tail1, vidx, new_fpdep, cur_fpdep):
                            tile_changed = True
                    if new_fpcov is not None:
                        arr[12][vidx] = new_fpcov
                    if new_fpcol is not None:
                        arr[20][vidx] = new_fpcol
                    if new_fturf is not None:
                        arr[0][vidx] = new_fturf
                        arr[14][vidx] = new_fturf
                    if set_fdtc:
                        arr[15][vidx] = 255
                    if set_fdist:
                        arr[4][vidx] = 1.0

                popped_tail0 = False
                if is_core and clear_buried_layers and tail0 is not None:
                    if tail0.pop(vidx, None) is not None:
                        popped_tail0 = True
                    if tail0.pop(str(vidx), None) is not None:
                        popped_tail0 = True
                    if popped_tail0:
                        tile_changed = True

                if has_array_edits or popped_tail0:
                    arr[16][vidx] = 1
                    arr[17][vidx] = 255

            if tile_changed:
                next_rev += 1
                tile["rev"] = next_rev
                if isinstance(tail, list) and len(tail) >= 3:
                    tail[2] = True
                encoded_fine_tiles.append((tx, tz, next_rev, _encode_gwtile(tile)))

    backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}

    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    new_seq = prev_seq + 1

    try:
        shutil.copyfile(source_save, tmp_path)
        with open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = out_f.tell()
            if not need_splice:
                cur_off = _write_dirty_chunks(out_f, manifest, dirty_chunks, cctx, cur_off)
            else:
                new_chunks, cur_off = _write_commit_chunks(out_f, new_t_raw, cctx, cur_off)
                manifest["body"][tc0 : tc1 + 1] = new_chunks

            cur_off = _write_fine_tiles(out_f, manifest, fine_ctx, encoded_fine_tiles, cctx, cur_off)
            _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after soil edit: {v_seq} != {new_seq}")
            if not need_splice:
                for ci, expected_buf in dirty_chunks.items():
                    v_part = gw.decode_chunk_entry(vf, v_man["body"][ci], verify_hash=True)
                    if v_part != bytes(expected_buf):
                        raise ValueError(f"Chunk {ci} readback mismatch after soil edit.")
            else:
                v_spans = gw.index_manifest_keys(vf, v_man["body"])
                vc0, vc1 = v_spans["terrain"]
                v_raw = b"".join(
                    gw.decode_chunk_entry(vf, v_man["body"][i], verify_hash=True)
                    for i in range(vc0, vc1 + 1)
                )
                if v_raw != new_t_raw:
                    raise ValueError("Terrain section readback mismatch after soil splice.")
            _verify_fine_tiles_readback(vf, v_man, encoded_fine_tiles, gw)

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    if target_save.resolve() == source_save.resolve():
        if do_grade and mem_height_updates and terrain_ctx.get("heights") is not None:
            mem_heights = terrain_ctx["heights"]
            h_len = len(mem_heights)
            for src, new_h in mem_height_updates:
                if src < h_len:
                    mem_heights[src] = new_h
        if isinstance(terrain_ctx.get("soil_state"), dict):
            soil_state = terrain_ctx["soil_state"]
            for k, val in f32_edits.items():
                arr = soil_state.get(k)
                if arr is not None:
                    arr_len = len(arr)
                    for src in box_indices:
                        if src < arr_len:
                            arr[src] = val
            for k, updates in mem_skirt_f32_updates.items():
                if not updates:
                    continue
                arr = soil_state.get(k)
                if arr is not None:
                    arr_len = len(arr)
                    for src, new_fv in updates:
                        if src < arr_len:
                            arr[src] = new_fv
            if mem_loose_updates and soil_state.get("loose_depth") is not None:
                mem_loose = soil_state["loose_depth"]
                l_len = len(mem_loose)
                for src, new_loose in mem_loose_updates:
                    if src < l_len:
                        mem_loose[src] = new_loose
            for arr_name, arr_val in (("turf", turf_val), ("material_ids", mat_val)):
                if arr_val is not None:
                    mem_arr = soil_state.get(arr_name)
                    if mem_arr is not None:
                        arr_len = len(mem_arr)
                        for src in box_indices:
                            if src < arr_len:
                                mem_arr[src] = arr_val
            if mem_skirt_mats and mat_val is not None and soil_state.get("material_ids") is not None:
                mem_mat = soil_state["material_ids"]
                m_len = len(mem_mat)
                for src in mem_skirt_mats:
                    if src < m_len:
                        mem_mat[src] = mat_val
            if mem_turf_updates and soil_state.get("turf") is not None:
                mem_turf = soil_state["turf"]
                t_len = len(mem_turf)
                for src, new_turf in mem_turf_updates:
                    if src < t_len:
                        mem_turf[src] = new_turf
            if mem_dist_one and soil_state.get("disturbance") is not None:
                mem_dist = soil_state["disturbance"]
                d_len = len(mem_dist)
                for src in mem_dist_one:
                    if src < d_len:
                        mem_dist[src] = 1.0
            if clear_buried_layers:
                bsl_map = soil_state.get("buried_surface_layers")
                if isinstance(bsl_map, dict):
                    for src in box_indices:
                        bsl_map.pop(src, None)
                        bsl_map.pop(str(src), None)

    fields_updated = list(f32_edits.keys())
    if turf_val is not None:
        fields_updated.append("turf")
    if mat_val is not None:
        fields_updated.append("material_id")
    if do_grade:
        fields_updated.append("heights")

    return {
        "ok": True,
        "edited_cells": len(box_indices),
        "box_cells": box_cells,
        "fields_updated": fields_updated,
        "cleared_buried_cells": cleared_buried_cells,
        "fine_tiles_updated": len(encoded_fine_tiles),
        "blended_cells": blended_cells,
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "mode": "section_splice" if need_splice else "chunk_patch",
        "backup": backup_info,
        "grade_meta": grade_meta,
    }


def edit_soil_in_box(
    source_save: Path,
    target_save: Path,
    box: dict,
    terrain_ctx: dict,
    edits: dict | None = None,
    clear_buried_layers: bool = False,
    level_to_high: bool = False,
    grade_mode: str | None = None,
    edge_blend_m: float = 0.0,
    slope_dir: str = "north_south",
    slope_angle_deg: float = 6.0,
    slope_anchor: str = "match_ends",
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Edit soil properties, surface material, and grading (level_high / slope_fit / slope_ramp) inside a rotated box."""
    source_save = Path(source_save)
    target_save = Path(target_save)

    if grade_mode is None:
        eff_grade = "level_high" if level_to_high else "none"
    else:
        eff_grade = str(grade_mode)
        if eff_grade not in ("none", "level_high", "slope_fit", "slope_ramp"):
            raise ValueError(f"Invalid grade_mode: {grade_mode!r}")

    eff_slope_dir = str(slope_dir)
    eff_slope_anchor = str(slope_anchor)
    eff_slope_angle = float(slope_angle_deg)
    if eff_grade == "slope_ramp":
        if eff_slope_dir not in _SLOPE_DIR_SPECS:
            raise ValueError(f"Invalid slope_dir: {slope_dir!r}")
        if eff_slope_anchor not in ("match_ends", "high", "low", "center"):
            raise ValueError(f"Invalid slope_anchor: {slope_anchor!r}")
        if not math.isfinite(eff_slope_angle):
            raise ValueError(f"Non-finite value for slope_angle_deg: {slope_angle_deg!r}")
        eff_slope_angle = max(0.0, min(30.0, eff_slope_angle))

    blend_val = float(edge_blend_m)
    if not math.isfinite(blend_val):
        raise ValueError(f"Non-finite value for edge_blend_m: {edge_blend_m!r}")
    eff_blend = max(0.0, min(15.0, blend_val)) if eff_grade != "none" else 0.0
    do_grade = eff_grade != "none"

    edits_in = dict(edits or {})
    f32_edits: dict[str, float] = {}
    turf_val: int | None = None
    mat_val: int | None = None
    for k, raw_v in edits_in.items():
        if k in SOIL_F32_SPECS:
            val = float(raw_v)
            if not math.isfinite(val):
                raise ValueError(f"Non-finite value for soil field {k!r}: {raw_v!r}")
            lo, hi = SOIL_F32_SPECS[k]
            f32_edits[k] = max(lo, min(hi, val))
        elif k == "turf":
            val = float(raw_v)
            if not math.isfinite(val):
                raise ValueError(f"Non-finite value for soil field 'turf': {raw_v!r}")
            turf_val = max(0, min(255, int(round(val))))
        elif k == "material_id":
            mat_val = _validate_material_id(raw_v)
        else:
            raise ValueError(f"Unsupported soil field: {k!r}")

    if not f32_edits and turf_val is None and mat_val is None and not clear_buried_layers and not do_grade:
        raise ValueError("Select at least one soil property to update.")

    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    cx, cz = float(box["cx"]), float(box["cz"])
    hw, hh = float(box["hw"]), float(box["hh"])
    angle = float(box.get("angle", 0.0))
    ca, sa = math.cos(angle), math.sin(angle)

    def _prepare_grade(
        t_raw: bytes,
        h_off: int,
        fine_ctx: dict | None,
        box_cells: list[tuple[int, int, int]],
    ) -> tuple:
        target_height = 0.0
        plane: tuple[float, float, float, float, float] | None = None
        slope_deg = 0.0

        if eff_grade == "level_high":
            coarse_h_vals = [struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0] for src, _, _ in box_cells]
            fine_h_vals: list[float] = []
            if fine_ctx is not None:
                tile_entries_map = fine_ctx.get("tile_entries")
                if tile_entries_map is not None:
                    for coord, tile in fine_ctx["decoded_tiles"].items():
                        h_arr = tile["arrays"][1]
                        for vidx, s_w, _ in tile_entries_map.get(coord, ()):
                            if s_w >= 1.0 - 1e-6:
                                fine_h_vals.append(float(h_arr[vidx]))
                else:
                    tile_cells = int(fine_ctx["tile_cells"])
                    stride = tile_cells + 1
                    fine_cell_size = float(fine_ctx["fine_cell_size"])
                    tile_size = float(fine_ctx["tile_size"])
                    for coord, tile in fine_ctx["decoded_tiles"].items():
                        tx, tz = coord
                        ox, oz = tx * tile_size, tz * tile_size
                        h_arr = tile["arrays"][1]
                        for vidx in fine_ctx["tile_vidxs"].get(coord, ()):
                            lz_i, lx_i = divmod(vidx, stride)
                            gx_f = (ox + lx_i * fine_cell_size) / cell_m
                            gz_f = (oz + lz_i * fine_cell_size) / cell_m
                            dx, dz = gx_f - cx, gz_f - cz
                            lx = dx * ca + dz * sa
                            lz = -dx * sa + dz * ca
                            if eff_blend <= 0.0 or _smoothstep_weight(lx, lz, hw, hh, cell_m, eff_blend) == 1.0:
                                fine_h_vals.append(float(h_arr[vidx]))
            all_h = [v for v in (coarse_h_vals + fine_h_vals) if math.isfinite(v)]
            if not all_h:
                raise ValueError("No finite height values found inside box for level_high.")
            target_height = max(all_h)
        elif eff_grade == "slope_fit":
            if box.get("polygon") is not None:
                plane = _fit_polygon_perimeter_plane(box_cells, t_raw, h_off, cx, cz)
            else:
                coarse_pts = _collect_box_coarse_pts(box_cells, t_raw, h_off, cx, cz, ca, sa)
                if not coarse_pts:
                    raise ValueError("No finite height values found inside box for slope_fit.")
                plane = _fit_box_perimeter_plane(box, coarse_pts)
            slope_deg = round(math.degrees(math.atan(math.hypot(plane[1], plane[2]) / cell_m)), 1)
        elif eff_grade == "slope_ramp":
            coarse_pts = _collect_box_coarse_pts(box_cells, t_raw, h_off, cx, cz, ca, sa)
            if not coarse_pts:
                raise ValueError("No finite height values found inside box for slope_ramp.")
            plane, slope_deg = _build_slope_ramp_plane(
                box,
                coarse_pts,
                cell_m,
                eff_slope_dir,
                eff_slope_angle,
                eff_slope_anchor,
            )

        return (
            lambda lx, lz: _eval_grade_height(eff_grade, lx, lz, hw, hh, target_height, plane),
            {"target_height": target_height, "slope_deg": slope_deg},
        )

    core = _apply_graded_soil_edit(
        source_save=source_save,
        target_save=target_save,
        box=box,
        terrain_ctx=terrain_ctx,
        f32_edits=f32_edits,
        turf_val=turf_val,
        mat_val=mat_val,
        clear_buried_layers=clear_buried_layers,
        do_grade=do_grade,
        eff_blend=eff_blend,
        prepare_grade_fn=_prepare_grade if do_grade else None,
        run_backup_fn=run_backup_fn,
        check_game=check_game,
        firm_skirt=bool(do_grade and eff_blend > 0.0 and ("compaction" in f32_edits or "loose_depth" in f32_edits)),
    )

    grade_meta = core["grade_meta"]
    is_noop = core["mode"] == "noop"
    res: dict[str, object] = {
        "ok": True,
        "edited_cells": core["edited_cells"],
        "fields_updated": core["fields_updated"],
        "cleared_buried_cells": core["cleared_buried_cells"],
        "fine_tiles_updated": core["fine_tiles_updated"],
        "grade_mode": eff_grade,
        "edge_blend_m": round(eff_blend, 2),
        "level_to_high": eff_grade == "level_high",
        "target_height_m": round(float(grade_meta["target_height"]), 3) if (not is_noop and eff_grade == "level_high") else None,
        "slope_deg": grade_meta.get("slope_deg") if (not is_noop and eff_grade in ("slope_fit", "slope_ramp")) else None,
        "slope_dir": eff_slope_dir if eff_grade == "slope_ramp" else None,
        "slope_anchor": eff_slope_anchor if eff_grade == "slope_ramp" else None,
        "blended_cells": core["blended_cells"],
        "commit_seq": core["commit_seq"],
        "target_name": core["target_name"],
        "mode": core["mode"],
        "backup": core["backup"],
        "box_stats": get_box_soil_stats(terrain_ctx, box),
    }
    if not is_noop and mat_val is not None:
        res["material_id_applied"] = mat_val
        res["edited_grid_cells"] = [[gx, gz] for _, gx, gz in core["box_cells"]]
    return res


def _sample_point_height(
    t_raw: bytes,
    h_off: int,
    width: int,
    row_major_z: bool,
    px: float,
    pz: float,
    radius_cells: float,
) -> float:
    """Sample mean finite coarse height around (px, pz) within radius_cells, falling back to nearest cell."""
    gx_lo = max(0, math.floor(px - radius_cells))
    gx_hi = min(width - 1, math.ceil(px + radius_cells))
    gz_lo = max(0, math.floor(pz - radius_cells))
    gz_hi = min(width - 1, math.ceil(pz + radius_cells))
    r2 = radius_cells * radius_cells + 1e-6
    vals: list[float] = []
    for gz in range(gz_lo, gz_hi + 1):
        dz = gz - pz
        for gx in range(gx_lo, gx_hi + 1):
            dx = gx - px
            if dx * dx + dz * dz <= r2:
                src = gz * width + gx if row_major_z else gx * width + gz
                h_val = struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0]
                if math.isfinite(h_val):
                    vals.append(h_val)
    if vals:
        return sum(vals) / len(vals)

    gx_c = max(0, min(width - 1, int(round(px))))
    gz_c = max(0, min(width - 1, int(round(pz))))
    src_c = gz_c * width + gx_c if row_major_z else gx_c * width + gz_c
    h_c = struct.unpack_from(">f", t_raw, h_off + src_c * 5 + 1)[0]
    if math.isfinite(h_c):
        return h_c
    raise ValueError(f"No finite height values found near road endpoint ({px:.2f}, {pz:.2f}).")


def _build_waypoint_height_profile(
    waypoint_s: list[float],
    h_wp: list[float],
    total_length_m: float,
) -> tuple:
    """Build smoothed piecewise-linear height profile and O(1) height lookup for waypoint_grades."""
    step = 0.5
    n_full = int(math.floor(total_length_m / step))
    prof_s = [i * step for i in range(n_full + 1)]
    if total_length_m - prof_s[-1] > 1e-6:
        prof_s.append(total_length_m)
    else:
        prof_s[-1] = total_length_m

    prof_h: list[float] = []
    wp_i = 0
    n_wp = len(waypoint_s)
    for s_val in prof_s:
        while wp_i + 1 < n_wp - 1 and s_val > waypoint_s[wp_i + 1]:
            wp_i += 1
        s_lo = waypoint_s[wp_i]
        s_hi = waypoint_s[wp_i + 1]
        span = s_hi - s_lo
        if span <= 1e-9:
            prof_h.append(h_wp[wp_i])
        else:
            u = max(0.0, min(1.0, (s_val - s_lo) / span))
            prof_h.append(h_wp[wp_i] + u * (h_wp[wp_i + 1] - h_wp[wp_i]))
    prof_h[0] = h_wp[0]
    prof_h[-1] = h_wp[-1]

    if n_wp >= 3 and len(prof_s) >= 5:
        min_span_m = min(
            max(0.0, waypoint_s[i + 1] - waypoint_s[i]) for i in range(n_wp - 1)
        )
        half_win_m = min(6.0, 0.25 * min_span_m)
        if half_win_m >= step:
            n_prof = len(prof_s)
            for _ in range(2):
                smoothed = list(prof_h)
                for i in range(1, n_prof - 1):
                    si = prof_s[i]
                    w_loc = min(half_win_m, si, total_length_m - si)
                    if w_loc <= 1e-6:
                        continue
                    w_sum = 0.0
                    v_sum = 0.0
                    j = i
                    while j >= 0 and si - prof_s[j] <= w_loc + 1e-9:
                        ds = (si - prof_s[j]) / w_loc
                        wt = math.exp(-2.0 * ds * ds)
                        w_sum += wt
                        v_sum += wt * prof_h[j]
                        j -= 1
                    j = i + 1
                    while j < n_prof and prof_s[j] - si <= w_loc + 1e-9:
                        ds = (prof_s[j] - si) / w_loc
                        wt = math.exp(-2.0 * ds * ds)
                        w_sum += wt
                        v_sum += wt * prof_h[j]
                        j += 1
                    if w_sum > 0.0:
                        smoothed[i] = v_sum / w_sum
                smoothed[0] = h_wp[0]
                smoothed[-1] = h_wp[-1]
                prof_h = smoothed

    peak_slope_deg = 0.0
    for i in range(len(prof_s) - 1):
        ds = prof_s[i + 1] - prof_s[i]
        if ds > 1e-6:
            deg = math.degrees(math.atan(abs(prof_h[i + 1] - prof_h[i]) / ds))
            if deg > peak_slope_deg:
                peak_slope_deg = deg

    last_idx = len(prof_s) - 1

    def _height_fn(s_m: float) -> float:
        if s_m <= 0.0:
            return prof_h[0]
        if s_m >= total_length_m:
            return prof_h[-1]
        idx = int(s_m / step)
        if idx >= last_idx:
            return prof_h[-1]
        s0 = prof_s[idx]
        s1 = prof_s[idx + 1]
        ds = s1 - s0
        if ds <= 1e-9:
            return prof_h[idx]
        return prof_h[idx] + ((s_m - s0) / ds) * (prof_h[idx + 1] - prof_h[idx])

    return _height_fn, peak_slope_deg


def _make_road_height_fn(
    mode: str,
    length_m: float,
    h_a: float,
    h_b: float,
    max_slope_deg: float,
    planned_slope_deg: float,
    level_anchor: str,
    waypoint_s: list[float],
    h_wp: list[float] | None,
) -> tuple:
    """Build a single-road elevation function h(s_m) and return (fn, end_height_m, peak_slope_deg)."""
    if mode == "waypoint_grades":
        assert h_wp is not None
        fn, peak_deg = _build_waypoint_height_profile(waypoint_s, h_wp, length_m)
        return fn, h_wp[-1], peak_deg
    if mode == "planned_slope":
        g = math.tan(math.radians(planned_slope_deg))
        end_h = h_a + g * length_m

        def _fn_planned(s_m: float) -> float:
            return h_a + g * max(0.0, min(length_m, s_m))

        return _fn_planned, end_h, abs(planned_slope_deg)
    if mode == "level_flat":
        g_max = math.tan(math.radians(max_slope_deg))
        if abs(h_b - h_a) >= g_max * length_m:
            slope_ratio = (h_b - h_a) / length_m
            peak_deg = math.degrees(math.atan(abs(slope_ratio)))

            def _fn_ramp(s_m: float) -> float:
                return h_a + slope_ratio * max(0.0, min(length_m, s_m))

            return _fn_ramp, h_b, peak_deg
        min_reach = 0.5 * (h_a + h_b - g_max * length_m)
        max_reach = 0.5 * (h_a + h_b + g_max * length_m)
        h_plat = max(h_a, h_b) if level_anchor == "high" else 0.5 * (h_a + h_b)
        h_plat = max(min_reach, min(max_reach, h_plat))
        r_a = abs(h_plat - h_a) / g_max
        r_b = abs(h_plat - h_b) / g_max
        peak_deg = 0.0 if (r_a <= 1e-9 and r_b <= 1e-9) else round(max_slope_deg, 1)

        def _fn_level(s_m: float) -> float:
            sc = max(0.0, min(length_m, s_m))
            if r_a > 1e-6 and sc <= r_a:
                return h_a + (sc / r_a) * (h_plat - h_a)
            if r_b > 1e-6 and sc >= length_m - r_b:
                return h_plat + ((sc - (length_m - r_b)) / r_b) * (h_b - h_plat)
            return h_plat

        return _fn_level, h_b, peak_deg

    slope_ratio = (h_b - h_a) / length_m
    peak_deg = math.degrees(math.atan(abs(slope_ratio)))

    def _fn_const(s_m: float) -> float:
        return h_a + slope_ratio * max(0.0, min(length_m, s_m))

    return _fn_const, h_b, peak_deg


def build_road_along_path(
    source_save: Path,
    target_save: Path,
    waypoints: list[tuple[float, float]] | list[list[float]],
    terrain_ctx: dict,
    road_width_m: float = 7.0,
    curve_mode: str = "smooth",          # "smooth" | "segmented"
    road_mode: str = "constant_grade",   # "constant_grade" | "waypoint_grades" | "level_flat" | "planned_slope"
    max_slope_deg: float = 6.0,
    planned_slope_deg: float = 0.0,
    level_anchor: str = "high",
    edge_blend_m: float = 4.0,
    material_id: int | None = 4,
    firm_road: bool = True,
    clear_buried_layers: bool = False,
    run_backup_fn=None,
    check_game: bool = True,
    branches: list[dict] | None = None,
) -> dict:
    """Grade and surface a single road or a unified multi-branch road network with slope-matched junctions."""
    source_save = Path(source_save)
    target_save = Path(target_save)

    def _validate_road_params(cm, rm, la, rw, ms, ps):
        e_cm = str(cm)
        if e_cm not in ("smooth", "segmented"):
            raise ValueError(f"Invalid curve_mode: {cm!r}")
        e_rm = str(rm)
        if e_rm not in ("constant_grade", "waypoint_grades", "level_flat", "planned_slope"):
            raise ValueError(f"Invalid road_mode: {rm!r}")
        e_la = str(la)
        if e_la not in ("high", "avg"):
            raise ValueError(f"Invalid level_anchor: {la!r}")
        for pname, pval in (("road_width_m", rw), ("max_slope_deg", ms), ("planned_slope_deg", ps)):
            if not math.isfinite(float(pval)):
                raise ValueError(f"Non-finite value for {pname}: {pval!r}")
        return (
            e_cm,
            e_rm,
            e_la,
            max(3.0, min(40.0, float(rw))),
            max(1.0, min(20.0, float(ms))),
            max(-20.0, min(20.0, float(ps))),
        )

    eff_curve_mode, eff_mode, eff_anchor, eff_width_m, eff_max_slope_deg, eff_planned_slope_deg = _validate_road_params(
        curve_mode, road_mode, level_anchor, road_width_m, max_slope_deg, planned_slope_deg
    )
    if not math.isfinite(float(edge_blend_m)):
        raise ValueError(f"Non-finite value for edge_blend_m: {edge_blend_m!r}")
    eff_blend_m = max(0.0, min(15.0, float(edge_blend_m)))
    mat_val = _validate_material_id(material_id) if material_id is not None else None

    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])

    main_geom = _sample_road_centerline(waypoints, cell_m, curve_mode=eff_curve_mode, sample_step_m=0.75)
    all_defs: list[dict] = [{
        "geom": main_geom,
        "length_m": float(main_geom["total_length_m"]),
        "waypoints_clean": main_geom["waypoints_grid"],
        "waypoint_s": main_geom["waypoint_s"],
        "half_width_m": 0.5 * eff_width_m,
        "width_m": eff_width_m,
        "curve_mode": eff_curve_mode,
        "road_mode": eff_mode,
        "max_slope_deg": eff_max_slope_deg,
        "planned_slope_deg": eff_planned_slope_deg,
        "level_anchor": eff_anchor,
        "start_jct": None,
        "end_jct": None,
        "start_cap_fade_m": None,
        "end_cap_fade_m": None,
    }]

    if branches:
        for b_raw in branches:
            if not isinstance(b_raw, dict):
                raise ValueError("Each branch entry must be a dict.")
            idx = len(all_defs)
            b_wps_raw = b_raw.get("waypoints")
            if not isinstance(b_wps_raw, (list, tuple)) or len(b_wps_raw) < 2:
                raise ValueError(f"Branch {idx} requires at least 2 waypoints.")
            b_wps = [(float(p[0]), float(p[1])) for p in b_wps_raw]
            if not all(math.isfinite(x) and math.isfinite(z) for x, z in b_wps):
                raise ValueError(f"Branch {idx} contains non-finite waypoint coordinates.")

            b_cm, b_rm, b_la, b_w, b_ms, b_ps = _validate_road_params(
                b_raw.get("curve_mode") if b_raw.get("curve_mode") is not None else eff_curve_mode,
                b_raw.get("road_mode") if b_raw.get("road_mode") is not None else eff_mode,
                b_raw.get("level_anchor") if b_raw.get("level_anchor") is not None else eff_anchor,
                b_raw.get("road_width_m") if b_raw.get("road_width_m") is not None else eff_width_m,
                b_raw.get("max_slope_deg") if b_raw.get("max_slope_deg") is not None else eff_max_slope_deg,
                b_raw.get("planned_slope_deg") if b_raw.get("planned_slope_deg") is not None else eff_planned_slope_deg,
            )
            b_hw = 0.5 * b_w

            raw_parent = b_raw.get("parent_branch")
            parent_idx: int | None = None
            if raw_parent is not None:
                parent_idx = int(raw_parent)
                if not (0 <= parent_idx < idx):
                    raise ValueError(f"Branch {idx} invalid parent_branch {parent_idx} (must be 0..{idx - 1}).")
            attach_start = bool(b_raw.get("attach_start", parent_idx is not None))

            raw_end_parent = b_raw.get("end_parent_branch")
            end_parent_idx: int | None = None
            if raw_end_parent is not None:
                end_parent_idx = int(raw_end_parent)
                if not (0 <= end_parent_idx < idx):
                    raise ValueError(f"Branch {idx} invalid end_parent_branch {end_parent_idx} (must be 0..{idx - 1}).")
            attach_end = bool(b_raw.get("attach_end", False))

            start_jct = None
            start_cap_fade_m = None
            if attach_start and parent_idx is not None:
                pdef = all_defs[parent_idx]
                px_m, pz_m, s_att, tpx, tpz, _ = _project_point_onto_centerline(
                    b_wps[0][0] * cell_m, b_wps[0][1] * cell_m, pdef["geom"]["segs"]
                )
                b_wps[0] = (px_m / cell_m, pz_m / cell_m)
                start_jct = {
                    "parent": parent_idx,
                    "s_attach": s_att,
                    "jx_m": px_m,
                    "jz_m": pz_m,
                    "tpx": tpx,
                    "tpz": tpz,
                    "parent_hw_m": float(pdef["half_width_m"]),
                }
                start_cap_fade_m = max(0.5, min(eff_blend_m, 0.35 * float(pdef["half_width_m"]))) if eff_blend_m > 0.0 else 0.5

            end_jct = None
            end_cap_fade_m = None
            if attach_end and end_parent_idx is not None:
                pdef = all_defs[end_parent_idx]
                px_m, pz_m, s_att, tpx, tpz, _ = _project_point_onto_centerline(
                    b_wps[-1][0] * cell_m, b_wps[-1][1] * cell_m, pdef["geom"]["segs"]
                )
                b_wps[-1] = (px_m / cell_m, pz_m / cell_m)
                end_jct = {
                    "parent": end_parent_idx,
                    "s_attach": s_att,
                    "jx_m": px_m,
                    "jz_m": pz_m,
                    "tpx": tpx,
                    "tpz": tpz,
                    "parent_hw_m": float(pdef["half_width_m"]),
                }
                end_cap_fade_m = max(0.5, min(eff_blend_m, 0.35 * float(pdef["half_width_m"]))) if eff_blend_m > 0.0 else 0.5

            b_geom = _sample_road_centerline(b_wps, cell_m, curve_mode=b_cm, sample_step_m=0.75)
            b_len = float(b_geom["total_length_m"])
            if start_jct is not None:
                p_segs = all_defs[start_jct["parent"]]["geom"]["segs"]
                trans_len = min(0.5 * b_len, max(6.0, min(12.0, start_jct["parent_hw_m"] + b_hw)))
                jct_margin = 3.5 * trans_len + start_jct["parent_hw_m"]
                s_att = start_jct["s_attach"]
                start_jct["trans_len_m"] = trans_len
                start_jct["parent_segs"] = [
                    seg for seg in p_segs
                    if (seg[7] + seg[6]) >= s_att - jct_margin and seg[7] <= s_att + jct_margin
                ] or p_segs
            if end_jct is not None:
                p_segs = all_defs[end_jct["parent"]]["geom"]["segs"]
                trans_len = min(0.5 * b_len, max(6.0, min(12.0, end_jct["parent_hw_m"] + b_hw)))
                jct_margin = 3.5 * trans_len + end_jct["parent_hw_m"]
                s_att = end_jct["s_attach"]
                end_jct["trans_len_m"] = trans_len
                end_jct["parent_segs"] = [
                    seg for seg in p_segs
                    if (seg[7] + seg[6]) >= s_att - jct_margin and seg[7] <= s_att + jct_margin
                ] or p_segs

            all_defs.append({
                "geom": b_geom,
                "length_m": b_len,
                "waypoints_clean": b_geom["waypoints_grid"],
                "waypoint_s": b_geom["waypoint_s"],
                "half_width_m": b_hw,
                "width_m": b_w,
                "curve_mode": b_cm,
                "road_mode": b_rm,
                "max_slope_deg": b_ms,
                "planned_slope_deg": b_ps,
                "level_anchor": b_la,
                "start_jct": start_jct,
                "end_jct": end_jct,
                "start_cap_fade_m": start_cap_fade_m,
                "end_cap_fade_m": end_cap_fade_m,
            })

    road_specs_in = [
        {
            "geom": d["geom"],
            "half_width_m": d["half_width_m"],
            "start_cap_fade_m": d["start_cap_fade_m"],
            "end_cap_fade_m": d["end_cap_fade_m"],
        }
        for d in all_defs
    ]
    half_width_m = 0.5 * eff_width_m
    length_m = float(all_defs[0]["length_m"])
    waypoints_clean = all_defs[0]["waypoints_clean"]

    f32_edits: dict[str, float] = {}
    turf_val: int | None = None
    if firm_road:
        f32_edits = {
            "compaction": 1.0,
            "loose_depth": 0.0,
            "moisture": 0.15,
            "mud_plus_depth_remaining": 0.0,
            "rut_depth": 0.0,
            "fracture": 0.0,
            "cut_face_strength": 1.0,
        }
        turf_val = 0

    def _prepare_road_grade(
        t_raw: bytes,
        h_off: int,
        _fine_ctx: dict | None,
        _box_cells: list[tuple[int, int, int]],
    ) -> tuple:
        height_fns: list = []
        branches_meta: list[dict] = []
        for d in all_defs:
            d_hw_grid = d["half_width_m"] / cell_m
            sample_r = max(1.5, min(d_hw_grid, 2.5))
            wps = d["waypoints_clean"]
            sj = d["start_jct"]
            ej = d["end_jct"]
            if sj is not None:
                h_a = float(height_fns[sj["parent"]](sj["s_attach"]))
            else:
                h_a = _sample_point_height(t_raw, h_off, width, row_major_z, wps[0][0], wps[0][1], sample_r)
            if ej is not None:
                h_b = float(height_fns[ej["parent"]](ej["s_attach"]))
            else:
                h_b = _sample_point_height(t_raw, h_off, width, row_major_z, wps[-1][0], wps[-1][1], sample_r)

            h_wp: list[float] | None = None
            if d["road_mode"] == "waypoint_grades":
                h_wp = [
                    _sample_point_height(t_raw, h_off, width, row_major_z, wx, wz, sample_r)
                    for wx, wz in wps
                ]
                if sj is not None:
                    h_wp[0] = h_a
                if ej is not None:
                    h_wp[-1] = h_b

            fn_r, end_h, peak_deg = _make_road_height_fn(
                d["road_mode"],
                d["length_m"],
                h_a,
                h_b,
                d["max_slope_deg"],
                d["planned_slope_deg"],
                d["level_anchor"],
                d["waypoint_s"],
                h_wp,
            )
            height_fns.append(fn_r)
            branches_meta.append({
                "length_m": round(float(d["length_m"]), 2),
                "width_m": round(float(d["width_m"]), 2),
                "road_mode": d["road_mode"],
                "start_height_m": round(float(h_a), 3),
                "end_height_m": round(float(end_h), 3),
                "max_slope_deg": round(float(peak_deg), 1),
                "min_turn_radius_m": d["geom"]["min_turn_radius_m"],
                "attached_start": sj is not None,
                "attached_end": ej is not None,
            })

        def _eval_branch_height(r_idx: int, s_m: float, px_m: float, pz_m: float) -> float:
            d = all_defs[r_idx]
            h_i = float(height_fns[r_idx](s_m))
            sj = d["start_jct"]
            if sj is not None and sj["trans_len_m"] > 1e-6 and s_m < 3.0 * sj["trans_len_m"]:
                _, _, s_p, _, _, d_p = _project_point_onto_centerline(px_m, pz_m, sj["parent_segs"])
                d_edge = max(0.0, d_p - sj["parent_hw_m"])
                u_lat = max(0.0, min(1.0, d_edge / sj["trans_len_m"]))
                u_arc = max(0.0, min(1.0, (s_m - 2.0 * sj["trans_len_m"]) / sj["trans_len_m"]))
                u = u_lat if u_lat >= u_arc else u_arc
                tau = u * u * (3.0 - 2.0 * u)
                if tau < 1.0:
                    h_p = float(height_fns[sj["parent"]](s_p))
                    h_i = (1.0 - tau) * h_p + tau * h_i
            ej = d["end_jct"]
            rem_s = d["length_m"] - s_m
            if ej is not None and ej["trans_len_m"] > 1e-6 and rem_s < 3.0 * ej["trans_len_m"]:
                _, _, s_p, _, _, d_p = _project_point_onto_centerline(px_m, pz_m, ej["parent_segs"])
                d_edge = max(0.0, d_p - ej["parent_hw_m"])
                u_lat = max(0.0, min(1.0, d_edge / ej["trans_len_m"]))
                u_arc = max(0.0, min(1.0, (rem_s - 2.0 * ej["trans_len_m"]) / ej["trans_len_m"]))
                u = u_lat if u_lat >= u_arc else u_arc
                tau = u * u * (3.0 - 2.0 * u)
                if tau < 1.0:
                    h_p = float(height_fns[ej["parent"]](s_p))
                    h_i = (1.0 - tau) * h_p + tau * h_i
            return h_i

        road_hw = [float(d["half_width_m"]) for d in all_defs]

        def _network_height_fn(hits: list[tuple[int, float, float, float]], px_m: float, pz_m: float) -> float:
            if len(hits) == 1:
                r_idx, _, _, s_i = hits[0]
                return _eval_branch_height(r_idx, s_i, px_m, pz_m)
            d_min = min(h[2] for h in hits)
            w_sum = 0.0
            h_sum = 0.0
            for r_idx, w_i, d_c_i, s_i in hits:
                h_i = _eval_branch_height(r_idx, s_i, px_m, pz_m)
                scale = max(2.0, 0.65 * road_hw[r_idx])
                alpha = (w_i * w_i) * math.exp(-(d_c_i - d_min) / scale)
                w_sum += alpha
                h_sum += alpha * h_i
            if w_sum <= 1e-12:
                r_idx, _, _, s_i = hits[0]
                return _eval_branch_height(r_idx, s_i, px_m, pz_m)
            return h_sum / w_sum

        peak_all = max(float(bm["max_slope_deg"]) for bm in branches_meta)
        return _network_height_fn, {
            "start_height_m": branches_meta[0]["start_height_m"],
            "end_height_m": branches_meta[0]["end_height_m"],
            "peak_slope_deg": peak_all,
            "branches_meta": branches_meta,
        }

    core = _apply_graded_soil_edit(
        source_save=source_save,
        target_save=target_save,
        box=None,
        terrain_ctx=terrain_ctx,
        f32_edits=f32_edits,
        turf_val=turf_val,
        mat_val=mat_val,
        clear_buried_layers=clear_buried_layers,
        do_grade=True,
        eff_blend=eff_blend_m,
        prepare_grade_fn=_prepare_road_grade,
        run_backup_fn=run_backup_fn,
        check_game=check_game,
        firm_skirt=bool(firm_road),
        path_geom=None,
        half_width_m=half_width_m,
        road_specs=road_specs_in,
    )

    is_noop = core["mode"] == "noop"
    meta = core["grade_meta"]
    peak_slope = None if is_noop else float(meta["peak_slope_deg"])
    total_net_len = sum(float(d["length_m"]) for d in all_defs)
    res: dict[str, object] = {
        "ok": True,
        "edited_cells": core["edited_cells"],
        "blended_cells": core["blended_cells"],
        "fine_tiles_updated": core["fine_tiles_updated"],
        "cleared_buried_cells": core["cleared_buried_cells"],
        "road_length_m": round(total_net_len if len(all_defs) > 1 else length_m, 2),
        "road_width_m": round(eff_width_m, 2),
        "road_mode": eff_mode,
        "start_height_m": round(float(meta["start_height_m"]), 3) if not is_noop else None,
        "end_height_m": round(float(meta["end_height_m"]), 3) if not is_noop else None,
        "max_slope_deg": round(peak_slope, 1) if peak_slope is not None else None,
        "max_grade_pct": round(100.0 * math.tan(math.radians(peak_slope)), 1) if peak_slope is not None else None,
        "edge_blend_m": round(eff_blend_m, 2),
        "material_id": mat_val,
        "firm_road": bool(firm_road),
        "commit_seq": core["commit_seq"],
        "target_name": core["target_name"],
        "mode": "noop" if is_noop else "road_build",
        "backup": core["backup"],
        "waypoint_count": len(waypoints_clean),
        "curve_mode": eff_curve_mode,
        "min_turn_radius_m": main_geom["min_turn_radius_m"],
        "branch_count": len(all_defs),
        "branches_meta": meta.get("branches_meta", []),
    }
    if not is_noop and mat_val is not None:
        res["material_id_applied"] = mat_val
        res["edited_grid_cells"] = [[gx, gz] for _, gx, gz in core["box_cells"]]
    return res


def build_road_between_points(
    source_save: Path,
    target_save: Path,
    ax: float,
    az: float,
    bx: float,
    bz: float,
    terrain_ctx: dict,
    road_width_m: float = 7.0,
    road_mode: str = "constant_grade",   # "constant_grade" | "level_flat" | "planned_slope"
    max_slope_deg: float = 6.0,          # 1.0..20.0 (used by level_flat)
    planned_slope_deg: float = 0.0,      # -20.0..20.0 (used by planned_slope, + climbs A->B)
    level_anchor: str = "high",          # "high" | "avg" (used by level_flat)
    edge_blend_m: float = 4.0,           # 0.0..15.0
    material_id: int | None = 4,         # 0..6 or None
    firm_road: bool = True,
    clear_buried_layers: bool = False,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Grade and surface a straight road corridor between two grid-space endpoints A(ax, az) and B(bx, bz)."""
    ax_f, az_f, bx_f, bz_f = float(ax), float(az), float(bx), float(bz)
    if not all(math.isfinite(v) for v in (ax_f, az_f, bx_f, bz_f)):
        raise ValueError("Road endpoints must be finite coordinates.")
    return build_road_along_path(
        source_save=source_save,
        target_save=target_save,
        waypoints=[(ax_f, az_f), (bx_f, bz_f)],
        terrain_ctx=terrain_ctx,
        road_width_m=road_width_m,
        curve_mode="segmented",
        road_mode=road_mode,
        max_slope_deg=max_slope_deg,
        planned_slope_deg=planned_slope_deg,
        level_anchor=level_anchor,
        edge_blend_m=edge_blend_m,
        material_id=material_id,
        firm_road=firm_road,
        clear_buried_layers=clear_buried_layers,
        run_backup_fn=run_backup_fn,
        check_game=check_game,
    )


def clear_tailings_in_box(
    source_save: Path,
    target_save: Path,
    box: dict,
    terrain_ctx: dict,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Remove washed_tailings layers inside a rotated box and clamp terrain heights to base_heights."""
    source_save = Path(source_save)
    target_save = Path(target_save)

    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    cell_area = cell_m * cell_m
    n_cells = width * width
    box_cells = _collect_box_cells(box, terrain_ctx)
    box_srcs = {src for src, _, _ in box_cells}

    gw = _gw()
    base_heights = terrain_ctx.get("base_heights")
    t_chunks: list[bytearray] = []
    fine_ctx: dict | None = None
    tc0 = tc1 = 0
    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        if manifest.get("_is_v6"):
            def _noop_v6() -> dict:
                return {
                    "ok": True,
                    "cleared_cells": 0,
                    "removed_layers": 0,
                    "removed_tailings_m3": 0.0,
                    "flattened_volume_m3": 0.0,
                    "cleared_buried_cells": 0,
                    "fine_tiles_updated": 0,
                    "commit_seq": prev_seq,
                    "target_name": target_save.name,
                    "mode": "noop",
                    "backup": {"ok": True, "skipped": True},
                }

            meta_idx = gw.load_metadata_index(f, manifest)
            if "terrain" not in meta_idx["spans"] or not box_srcs:
                return _noop_v6()
            t_raw = gw.read_section_raw(f, manifest, meta_idx, "terrain")
            t_fields = _locate_map_fields(
                t_raw, "terrain", {"placed_gold_layers", "buried_surface_layers"}, n_cells
            )
            if "placed_gold_layers" not in t_fields:
                return _noop_v6()
            pgl_start = t_fields["placed_gold_layers"]
            pgl_val, pgl_end = mp_decode(t_raw, pgl_start)
            matched: list[tuple[object, int]] = []
            if isinstance(pgl_val, dict):
                for pk, layers in pgl_val.items():
                    try:
                        src = int(pk)
                    except (TypeError, ValueError):
                        continue
                    if src in box_srcs and isinstance(layers, list) and any(
                        isinstance(l, dict) and bool(l.get("washed_tailings")) for l in layers
                    ):
                        matched.append((pk, src))
            if not matched:
                return _noop_v6()
            if check_game and is_game_running():
                raise RuntimeError("Groundwork Simulator is running. Quit the game before clearing tailings.")

            row_major_z = bool(terrain_ctx["row_major_z"])
            base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
            plane_ids = {p.get("id") for p in (manifest.get("binary") or {}).get("planes", [])}
            has_fine = isinstance(manifest.get("fine"), dict) and isinstance((manifest.get("fine") or {}).get("tiles"), list)
            f32_to_load = {"heights", "loose_depth", "placed_surface_depth_m", "placed_surface_coverage"}
            int_to_load: set[str] = set()
            if has_fine:
                f32_to_load.update(_SYNTH_F32_FIELDS)
                int_to_load.update(_SYNTH_INT_FIELDS)

            coarse_f: dict[str, list[float]] = {}
            coarse_i: dict[str, list[int]] = {}
            gwb_f: dict[str, list[float]] = {}
            gwb_i: dict[str, list[int]] = {}
            with gw.V6BaselineStore(source_save, base_id) as bstore:
                for name in f32_to_load:
                    pid = f"terrain.{name}"
                    if pid in plane_ids:
                        coarse_f[name] = gw.read_v6_plane(f, manifest, bstore, pid)
                for name in int_to_load:
                    pid = f"terrain.{name}"
                    if pid in plane_ids:
                        coarse_i[name] = gw.read_v6_plane(f, manifest, bstore, pid)
                if has_fine:
                    for name in _SYNTH_F32_FIELDS:
                        pid = f"terrain.{name}"
                        if pid in plane_ids and pid in bstore.planes:
                            gwb_f[name] = gw.read_v6_baseline_plane(manifest, bstore, pid)
                    for name in _SYNTH_INT_FIELDS:
                        pid = f"terrain.{name}"
                        if pid in plane_ids and pid in bstore.planes:
                            gwb_i[name] = gw.read_v6_baseline_plane(manifest, bstore, pid)
                if (base_heights is None or len(base_heights) != n_cells) and "authored_map.runtime_baseline_height" in plane_ids:
                    base_heights = gw.read_v6_plane(f, manifest, bstore, "authored_map.runtime_baseline_height")

            if "heights" not in coarse_f:
                raise ValueError("v6 save missing 'terrain.heights' binary plane.")
            fine_ctx = _extract_fine_ctx(
                f, manifest, box, width, cell_m, gw, existing_only=True,
                pre_coarse_f=gwb_f, pre_coarse_i=gwb_i, row_major_z=row_major_z,
            )
            v6_tailings_ctx = (meta_idx, t_raw, t_fields, pgl_start, pgl_end, pgl_val, matched, base_id, coarse_f, coarse_i, gwb_f, gwb_i, row_major_z, has_fine)
        else:
            v6_tailings_ctx = None
            body = manifest["body"]
            key_spans = gw.index_manifest_keys(f, body)
            if "terrain" in key_spans and box_srcs:
                tc0, tc1 = key_spans["terrain"]
                t_chunks = [bytearray(gw.decode_chunk_entry(f, body[i])) for i in range(tc0, tc1 + 1)]
                if (base_heights is None or len(base_heights) != n_cells) and "authored_map" in key_spans:
                    base_heights = gw.read_authored_map_prefix(f, body, key_spans["authored_map"])[1]
                fine_ctx = _extract_fine_ctx(f, manifest, box, width, cell_m, gw, existing_only=True)

    if v6_tailings_ctx is not None:
        meta_idx, t_raw, t_fields, pgl_start, pgl_end, pgl_val, matched, base_id, coarse_f, coarse_i, gwb_f, gwb_i, row_major_z, has_fine = v6_tailings_ctx
        t_buf = bytearray(t_raw)
        removed_layers = 0
        removed_tailings_m3 = 0.0
        flattened_volume_m3 = 0.0
        cleared_buried_cells = 0
        lowered_set: set[int] = set()
        plane_updates: dict[str, dict[int, float | int]] = {}
        h_arr = coarse_f["heights"]
        loose_arr = coarse_f.get("loose_depth")
        psd_arr = coarse_f.get("placed_surface_depth_m")
        psc_arr = coarse_f.get("placed_surface_coverage")

        for pk, src in matched:
            cur_h = float(h_arr[src])
            base_h = float(base_heights[src]) if (base_heights is not None and src < len(base_heights)) else cur_h
            new_h = min(cur_h, base_h)
            lowered = max(0.0, cur_h - new_h)
            flattened_volume_m3 += lowered * cell_area
            h_arr[src] = new_h
            plane_updates.setdefault("terrain.heights", {})[src] = new_h

            if lowered > 0.0:
                lowered_set.add(src)
                if loose_arr is not None:
                    cur_loose = float(loose_arr[src])
                    new_loose = 0.0 if abs(new_h - base_h) <= 1e-4 else max(0.0, cur_loose - lowered)
                    loose_arr[src] = new_loose
                    plane_updates.setdefault("terrain.loose_depth", {})[src] = new_loose
                if psd_arr is not None:
                    psd_arr[src] = 0.0
                    plane_updates.setdefault("terrain.placed_surface_depth_m", {})[src] = 0.0
                if psc_arr is not None:
                    psc_arr[src] = 0.0
                    plane_updates.setdefault("terrain.placed_surface_coverage", {})[src] = 0.0

            new_layers: list = []
            for l in pgl_val[pk]:
                if not isinstance(l, dict):
                    new_layers.append(l)
                    continue
                if bool(l.get("washed_tailings")):
                    removed_layers += 1
                    removed_tailings_m3 += max(0.0, float(l.get("thickness_m", 0.0))) * cell_area
                    continue
                top_m = float(l.get("top_m", 0.0))
                thk_m = float(l.get("thickness_m", 0.0))
                bot_m = top_m - thk_m
                if thk_m <= 0.0 or bot_m >= new_h - 1e-4:
                    continue
                if top_m > new_h:
                    nl = dict(l)
                    nl["top_m"] = like(l.get("top_m", F32(new_h)), new_h)
                    nl["thickness_m"] = like(l.get("thickness_m", F32(new_h - bot_m)), max(0.0, new_h - bot_m))
                    new_layers.append(nl)
                else:
                    new_layers.append(l)
            if not new_layers:
                del pgl_val[pk]
            else:
                pgl_val[pk] = new_layers

        replacements: list[tuple[int, int, bytes]] = [(pgl_start, pgl_end, mp_encode(pgl_val))]
        if lowered_set and "buried_surface_layers" in t_fields:
            bsl_start = t_fields["buried_surface_layers"]
            bsl_val, bsl_end = mp_decode(t_raw, bsl_start)
            if isinstance(bsl_val, dict):
                keys_to_del = []
                for bk in bsl_val:
                    try:
                        if int(bk) in lowered_set:
                            keys_to_del.append(bk)
                    except (TypeError, ValueError):
                        continue
                for bk in keys_to_del:
                    del bsl_val[bk]
                cleared_buried_cells = len(keys_to_del)
                if cleared_buried_cells > 0:
                    replacements.append((bsl_start, bsl_end, mp_encode(bsl_val)))
        for r_start, r_end, new_bytes in sorted(replacements, key=lambda r: r[0], reverse=True):
            t_buf[r_start:r_end] = new_bytes
        new_t_raw = bytes(t_buf)

        encoded_fine_tiles: list[tuple[int, int, int, bytes]] = []
        if fine_ctx is not None:
            cleared_srcs = {src for _, src in matched}
            tile_size = fine_ctx["tile_size"]
            tile_cells = fine_ctx["tile_cells"]
            fine_cell_size = fine_ctx["fine_cell_size"]
            stride = tile_cells + 1
            next_rev = int(fine_ctx["max_rev"])
            has_base = base_heights is not None and len(base_heights) == n_cells

            for (tx, tz), tile in fine_ctx["decoded_tiles"].items():
                vidxs = fine_ctx["tile_vidxs"].get((tx, tz), ())
                arr = tile["arrays"]
                tail = tile.get("tail")
                tail0 = tail[0] if isinstance(tail, list) and len(tail) > 0 and isinstance(tail[0], dict) else None
                tail1 = tail[1] if isinstance(tail, list) and len(tail) > 1 and isinstance(tail[1], dict) else None
                tile_changed = False
                for vidx in vidxs:
                    lz, lx = divmod(vidx, stride)
                    gx_f = (tx * tile_size + lx * fine_cell_size) / cell_m
                    gz_f = (tz * tile_size + lz * fine_cell_size) / cell_m
                    cgx = min(width - 1, max(0, round(gx_f)))
                    cgz = min(width - 1, max(0, round(gz_f)))
                    c_src = cgz * width + cgx if row_major_z else cgx * width + cgz
                    t1_entry = tail1.get(vidx) if tail1 is not None else None
                    has_fine_tailings = (
                        isinstance(t1_entry, (list, tuple))
                        and len(t1_entry) >= 2
                        and isinstance(t1_entry[1], (list, tuple))
                        and len(t1_entry[1]) >= 3
                        and float(t1_entry[1][2]) > 0.001
                    )
                    if c_src not in cleared_srcs and not has_fine_tailings:
                        continue
                    cur_fh = float(arr[1][vidx])
                    base_h = _bilinear_sample(base_heights, gx_f, gz_f, width, row_major_z) if has_base else cur_fh
                    new_fh = min(cur_fh, base_h)
                    if cur_fh > new_fh + 1e-4:
                        arr[1][vidx] = new_fh
                        arr[2][vidx] = 0.0
                        arr[9][vidx] = 0.0
                        arr[11][vidx] = 0.0
                        arr[12][vidx] = 0.0
                        arr[20][vidx] = 0
                        if tail0 is not None:
                            tail0.pop(vidx, None)
                            tail0.pop(str(vidx), None)
                        if tail1 is not None:
                            tail1.pop(vidx, None)
                        tile_changed = True
                        if isinstance(tail, list) and len(tail) >= 3:
                            tail[2] = True
                    elif has_fine_tailings and tail1 is not None and tail1.pop(vidx, None) is not None:
                        tile_changed = True
                        if isinstance(tail, list) and len(tail) >= 3:
                            tail[2] = True
                if tile_changed:
                    next_rev += 1
                    tile["rev"] = next_rev
                    ref_tile = _synthesize_gwtile03(
                        tx, tz, 0, tile_cells, fine_cell_size, tile_size,
                        gwb_f, gwb_i, width, cell_m, row_major_z,
                        mobilized_zero=True,
                    ) if tile["magic"] == b"GWTILE05" else None
                    encoded_fine_tiles.append((tx, tz, next_rev, _encode_gwtile(tile, ref_tile=ref_tile)))

        backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
        target_save.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = target_save.with_name(target_save.name + ".tmp")
        cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
        new_seq = prev_seq + 1
        try:
            shutil.copyfile(source_save, tmp_path)
            with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f, gw.V6BaselineStore(source_save, base_id) as bstore:
                out_f.seek(0, os.SEEK_END)
                cur_off = gw.apply_section_replacements(
                    out_f, src_f, manifest, meta_idx, {"terrain": new_t_raw}, cctx, out_f.tell()
                )
                cur_off, written_pages = gw.write_v6_plane_updates(
                    out_f, src_f, manifest, bstore, plane_updates, cctx, cur_off
                )
                cur_off = _write_fine_tiles(out_f, manifest, fine_ctx, encoded_fine_tiles, cctx, cur_off)
                if isinstance(manifest.get("binary"), dict):
                    manifest["binary"]["epochs"] = [0, 0, 0]
                _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

            with open(tmp_path, "rb") as vf:
                v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
                if v_seq != new_seq:
                    raise ValueError(f"Commit sequence mismatch after tailings clear: {v_seq} != {new_seq}")
                v_meta_idx = gw.load_metadata_index(vf, v_man)
                v_raw = gw.read_section_raw(vf, v_man, v_meta_idx, "terrain", verify_hash=True)
                if v_raw != new_t_raw:
                    raise ValueError("Terrain section readback mismatch after tailings clear.")
                for _, _, p_cidx, expected_page in written_pages:
                    v_part = gw.decode_chunk_entry(vf, v_man["body"][p_cidx], verify_hash=True)
                    if v_part != expected_page:
                        raise ValueError(f"Binary page {p_cidx} readback mismatch after tailings clear.")
                _verify_fine_tiles_readback(vf, v_man, encoded_fine_tiles, gw)
            os.replace(tmp_path, target_save)
        except Exception:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
            raise

        return {
            "ok": True,
            "cleared_cells": len(matched),
            "removed_layers": removed_layers,
            "removed_tailings_m3": round(removed_tailings_m3, 2),
            "flattened_volume_m3": round(flattened_volume_m3, 2),
            "cleared_buried_cells": cleared_buried_cells,
            "fine_tiles_updated": len(encoded_fine_tiles),
            "commit_seq": new_seq,
            "target_name": target_save.name,
            "mode": "section_splice",
            "backup": backup_info,
        }

    def _noop() -> dict:
        return {
            "ok": True,
            "cleared_cells": 0,
            "removed_layers": 0,
            "removed_tailings_m3": 0.0,
            "flattened_volume_m3": 0.0,
            "cleared_buried_cells": 0,
            "fine_tiles_updated": 0,
            "commit_seq": prev_seq,
            "target_name": target_save.name,
            "mode": "noop",
            "backup": {"ok": True, "skipped": True},
        }

    if "terrain" not in key_spans or not box_srcs:
        return _noop()

    t_raw = b"".join(t_chunks)
    t_fields = _locate_map_fields(
        t_raw,
        "terrain",
        {
            "heights",
            "loose_depth",
            "placed_gold_layers",
            "buried_surface_layers",
            "placed_surface_depth_m",
            "placed_surface_coverage",
        },
        n_cells,
    )
    if "placed_gold_layers" not in t_fields:
        return _noop()
    if "heights" not in t_fields:
        raise ValueError("Terrain section missing required field 'heights'.")

    pgl_start = t_fields["placed_gold_layers"]
    pgl_val, pgl_end = mp_decode(t_raw, pgl_start)
    matched: list[tuple[object, int]] = []
    if isinstance(pgl_val, dict):
        for pk, layers in pgl_val.items():
            try:
                src = int(pk)
            except (TypeError, ValueError):
                continue
            if src in box_srcs and isinstance(layers, list) and any(
                isinstance(l, dict) and bool(l.get("washed_tailings")) for l in layers
            ):
                matched.append((pk, src))

    if not matched:
        return _noop()

    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before clearing tailings.")

    h_off = _f32_array_data_offset(t_raw, t_fields["heights"], n_cells)
    if h_off is None:
        raise ValueError(f"Terrain 'heights' field is not a {n_cells}-element f32 array.")
    loose_off = _f32_array_data_offset(t_raw, t_fields["loose_depth"], n_cells) if "loose_depth" in t_fields else None
    psd_off = (
        _f32_array_data_offset(t_raw, t_fields["placed_surface_depth_m"], n_cells)
        if "placed_surface_depth_m" in t_fields
        else None
    )
    psc_off = (
        _f32_array_data_offset(t_raw, t_fields["placed_surface_coverage"], n_cells)
        if "placed_surface_coverage" in t_fields
        else None
    )

    t_buf = bytearray(t_raw)
    removed_layers = 0
    removed_tailings_m3 = 0.0
    flattened_volume_m3 = 0.0
    cleared_buried_cells = 0
    lowered_set: set[int] = set()

    for pk, src in matched:
        cur_h = struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0]
        base_h = float(base_heights[src]) if (base_heights is not None and src < len(base_heights)) else cur_h
        new_h = min(cur_h, base_h)
        lowered = max(0.0, cur_h - new_h)
        flattened_volume_m3 += lowered * cell_area
        t_buf[h_off + src * 5 : h_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_h)

        if lowered > 0.0:
            lowered_set.add(src)
            if loose_off is not None and t_raw[loose_off + src * 5] == 0xCA:
                cur_loose = struct.unpack_from(">f", t_raw, loose_off + src * 5 + 1)[0]
                new_loose = 0.0 if abs(new_h - base_h) <= 1e-4 else max(0.0, cur_loose - lowered)
                t_buf[loose_off + src * 5 : loose_off + src * 5 + 5] = b"\xca" + struct.pack(">f", new_loose)
            for opt_off in (psd_off, psc_off):
                if opt_off is not None:
                    t_buf[opt_off + src * 5 : opt_off + src * 5 + 5] = b"\xca" + struct.pack(">f", 0.0)

        new_layers: list = []
        for l in pgl_val[pk]:
            if not isinstance(l, dict):
                new_layers.append(l)
                continue
            if bool(l.get("washed_tailings")):
                removed_layers += 1
                removed_tailings_m3 += max(0.0, float(l.get("thickness_m", 0.0))) * cell_area
                continue
            top_m = float(l.get("top_m", 0.0))
            thk_m = float(l.get("thickness_m", 0.0))
            bot_m = top_m - thk_m
            if thk_m <= 0.0 or bot_m >= new_h - 1e-4:
                continue
            if top_m > new_h:
                nl = dict(l)
                nl["top_m"] = like(l.get("top_m", F32(new_h)), new_h)
                nl["thickness_m"] = like(l.get("thickness_m", F32(new_h - bot_m)), max(0.0, new_h - bot_m))
                new_layers.append(nl)
            else:
                new_layers.append(l)

        if not new_layers:
            del pgl_val[pk]
        else:
            pgl_val[pk] = new_layers

    replacements: list[tuple[int, int, bytes]] = [(pgl_start, pgl_end, mp_encode(pgl_val))]
    if lowered_set and "buried_surface_layers" in t_fields:
        bsl_start = t_fields["buried_surface_layers"]
        bsl_val, bsl_end = mp_decode(t_raw, bsl_start)
        if isinstance(bsl_val, dict):
            keys_to_del = []
            for bk in bsl_val:
                try:
                    if int(bk) in lowered_set:
                        keys_to_del.append(bk)
                except (TypeError, ValueError):
                    continue
            for bk in keys_to_del:
                del bsl_val[bk]
            cleared_buried_cells = len(keys_to_del)
            if cleared_buried_cells > 0:
                replacements.append((bsl_start, bsl_end, mp_encode(bsl_val)))

    for r_start, r_end, new_bytes in sorted(replacements, key=lambda r: r[0], reverse=True):
        t_buf[r_start:r_end] = new_bytes
    new_t_raw = bytes(t_buf)

    encoded_fine_tiles: list[tuple[int, int, int, bytes]] = []
    if fine_ctx is not None and fine_ctx["decoded_tiles"]:
        cleared_srcs = {src for _, src in matched}
        row_major_z = bool(terrain_ctx["row_major_z"])
        tile_size = fine_ctx["tile_size"]
        tile_cells = fine_ctx["tile_cells"]
        fine_cell_size = fine_ctx["fine_cell_size"]
        stride = tile_cells + 1
        next_rev = int(fine_ctx["max_rev"])
        has_base = base_heights is not None and len(base_heights) == n_cells

        for (tx, tz), tile in fine_ctx["decoded_tiles"].items():
            vidxs = fine_ctx["tile_vidxs"].get((tx, tz), ())
            if not vidxs:
                continue
            arr = tile["arrays"]
            tail = tile.get("tail")
            tail0 = tail[0] if isinstance(tail, list) and len(tail) > 0 and isinstance(tail[0], dict) else None
            tail1 = tail[1] if isinstance(tail, list) and len(tail) > 1 and isinstance(tail[1], dict) else None
            tile_changed = False

            for vidx in vidxs:
                lz, lx = divmod(vidx, stride)
                gx_f = (tx * tile_size + lx * fine_cell_size) / cell_m
                gz_f = (tz * tile_size + lz * fine_cell_size) / cell_m
                cgx = min(width - 1, max(0, round(gx_f)))
                cgz = min(width - 1, max(0, round(gz_f)))
                c_src = cgz * width + cgx if row_major_z else cgx * width + cgz

                t1_entry = tail1.get(vidx) if tail1 is not None else None
                has_fine_tailings = (
                    isinstance(t1_entry, (list, tuple))
                    and len(t1_entry) >= 2
                    and isinstance(t1_entry[1], (list, tuple))
                    and len(t1_entry[1]) >= 3
                    and float(t1_entry[1][2]) > 0.001
                )
                if c_src not in cleared_srcs and not has_fine_tailings:
                    continue

                cur_fh = float(arr[1][vidx])
                base_h = _bilinear_sample(base_heights, gx_f, gz_f, width, row_major_z) if has_base else cur_fh
                new_fh = min(cur_fh, base_h)
                if cur_fh > new_fh + 1e-4:
                    arr[1][vidx] = new_fh
                    arr[2][vidx] = 0.0
                    arr[9][vidx] = 0.0
                    arr[11][vidx] = 0.0
                    arr[12][vidx] = 0.0
                    arr[20][vidx] = 0
                    if tail0 is not None:
                        tail0.pop(vidx, None)
                        tail0.pop(str(vidx), None)
                    if tail1 is not None:
                        tail1.pop(vidx, None)
                    tile_changed = True
                    if isinstance(tail, list) and len(tail) >= 3:
                        tail[2] = True
                elif has_fine_tailings and tail1 is not None and tail1.pop(vidx, None) is not None:
                    tile_changed = True
                    if isinstance(tail, list) and len(tail) >= 3:
                        tail[2] = True

            if tile_changed:
                next_rev += 1
                tile["rev"] = next_rev
                encoded_fine_tiles.append((tx, tz, next_rev, _encode_gwtile(tile)))

    backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}

    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    new_seq = prev_seq + 1

    try:
        shutil.copyfile(source_save, tmp_path)
        with open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = out_f.tell()
            new_chunks, cur_off = _write_commit_chunks(out_f, new_t_raw, cctx, cur_off)
            manifest["body"][tc0 : tc1 + 1] = new_chunks
            cur_off = _write_fine_tiles(out_f, manifest, fine_ctx, encoded_fine_tiles, cctx, cur_off)
            _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after tailings clear: {v_seq} != {new_seq}")
            v_spans = gw.index_manifest_keys(vf, v_man["body"])
            vc0, vc1 = v_spans["terrain"]
            v_raw = b"".join(
                gw.decode_chunk_entry(vf, v_man["body"][i], verify_hash=True)
                for i in range(vc0, vc1 + 1)
            )
            if v_raw != new_t_raw:
                raise ValueError("Terrain section readback mismatch after tailings clear.")
            _verify_fine_tiles_readback(vf, v_man, encoded_fine_tiles, gw)

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    return {
        "ok": True,
        "cleared_cells": len(matched),
        "removed_layers": removed_layers,
        "removed_tailings_m3": round(removed_tailings_m3, 2),
        "flattened_volume_m3": round(flattened_volume_m3, 2),
        "cleared_buried_cells": cleared_buried_cells,
        "fine_tiles_updated": len(encoded_fine_tiles),
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "mode": "section_splice",
        "backup": backup_info,
    }


# ---------------------------------------------------------------------------
# Entity Move & Turn (Gold Room, Wash Plant, Vehicles, Mobile Equipment)
# ---------------------------------------------------------------------------


def _norm_angle_rad(ang: float) -> float:
    """Wrap an angle in radians into [-pi, pi]."""
    a = math.fmod(float(ang), 2.0 * math.pi)
    if a > math.pi:
        a -= 2.0 * math.pi
    elif a <= -math.pi:
        a += 2.0 * math.pi
    return a


def _set_pos3_like(pos_list: list, x: float, y: float, z: float) -> None:
    """Update a 3-element coordinate list in-place preserving F32 vs float64 types."""
    if len(pos_list) >= 3:
        pos_list[0] = like(pos_list[0], x)
        pos_list[1] = like(pos_list[1], y)
        pos_list[2] = like(pos_list[2], z)


def _zero_vec3_like(vec_list) -> None:
    """Zero a 3-element vector list in-place preserving scalar types."""
    if isinstance(vec_list, list):
        for i in range(min(3, len(vec_list))):
            vec_list[i] = like(vec_list[i], 0.0)


def _set_yaw_quat_like(q_list, yaw: float) -> None:
    """Set a [x, y, z, w] quaternion to a pure Y-axis yaw rotation preserving scalar types."""
    if isinstance(q_list, list) and len(q_list) >= 4:
        hy = 0.5 * float(yaw)
        q_list[0] = like(q_list[0], 0.0)
        q_list[1] = like(q_list[1], math.sin(hy))
        q_list[2] = like(q_list[2], 0.0)
        q_list[3] = like(q_list[3], math.cos(hy))


def _rotate_quat_yaw_like(q_list, d_yaw: float) -> None:
    """Left-multiply an [x, y, z, w] quaternion by a Y-axis delta rotation."""
    if isinstance(q_list, list) and len(q_list) >= 4:
        qx, qy, qz, qw = float(q_list[0]), float(q_list[1]), float(q_list[2]), float(q_list[3])
        hy = 0.5 * float(d_yaw)
        ry = math.sin(hy)
        rw = math.cos(hy)
        nx = rw * qx + ry * qz
        ny = rw * qy + ry * qw
        nz = rw * qz - ry * qx
        nw = rw * qw - ry * qy
        q_list[0] = like(q_list[0], nx)
        q_list[1] = like(q_list[1], ny)
        q_list[2] = like(q_list[2], nz)
        q_list[3] = like(q_list[3], nw)


def _rotate_xz_offset(dx: float, dz: float, d_yaw: float) -> tuple[float, float]:
    """Rotate world offset (dx, dz) by delta yaw (consistent with forward = (sin(yaw), cos(yaw)))."""
    c = math.cos(d_yaw)
    s = math.sin(d_yaw)
    return dx * c + dz * s, -dx * s + dz * c


def _sample_ground_y(
    f,
    manifest: dict,
    terrain_ctx: dict,
    wx: float,
    wz: float,
    gw,
    fine_tile_cache: dict[tuple[int, int], dict],
    fine_index: dict[tuple[int, int], int] | None = None,
    gwb_heights: list[float] | None = None,
) -> float:
    """Sample live terrain height at (wx, wz), preferring GWTILE03/GWTILE05 fine tiles when present."""
    fine = manifest.get("fine")
    if isinstance(fine, dict) and isinstance(fine.get("tiles"), list):
        tile_size = float(fine.get("tile_size", 12.0))
        tile_cells = int(fine.get("tile_cells", 80))
        fine_cell_size = float(fine.get("cell_size", 0.15))
        half = float(terrain_ctx["size_m"]) * 0.5
        tx = int(math.floor((wx + half) / tile_size))
        tz = int(math.floor((wz + half) / tile_size))
        coord = (tx, tz)
        if coord not in fine_tile_cache:
            if fine_index is None:
                fine_index = {(int(t[0]), int(t[1])): i for i, t in enumerate(fine["tiles"]) if len(t) >= 4}
            t_i = fine_index.get(coord)
            if t_i is not None:
                raw = gw.decode_chunk_entry(f, fine["tiles"][t_i][3], verify_hash=False)
                ref_tile = None
                if raw[:8] == b"GWTILE05":
                    ref_h = gwb_heights if gwb_heights is not None else (terrain_ctx.get("base_heights") or terrain_ctx["heights"])
                    ref_tile = _synthesize_gwtile03(
                        tx, tz, 0, tile_cells, fine_cell_size, tile_size,
                        {"heights": ref_h}, {},
                        int(terrain_ctx["width"]), float(terrain_ctx["cell_m"]),
                        bool(terrain_ctx["row_major_z"]),
                        mobilized_zero=True,
                    )
                fine_tile_cache[coord] = _parse_gwtile(raw, ref_tile=ref_tile)
        tile = fine_tile_cache.get(coord)
        if tile is not None:
            stride = tile_cells + 1
            ox = tx * tile_size
            oz = tz * tile_size
            fx = max(0.0, min(float(tile_cells), ((wx + half) - ox) / fine_cell_size))
            fz = max(0.0, min(float(tile_cells), ((wz + half) - oz) / fine_cell_size))
            x0 = min(tile_cells - 1, int(math.floor(fx)))
            z0 = min(tile_cells - 1, int(math.floor(fz)))
            tx_f = fx - x0
            tz_f = fz - z0
            h_arr = tile["arrays"][1]
            h00 = float(h_arr[z0 * stride + x0])
            h10 = float(h_arr[z0 * stride + (x0 + 1)])
            h01 = float(h_arr[(z0 + 1) * stride + x0])
            h11 = float(h_arr[(z0 + 1) * stride + (x0 + 1)])
            val = (h00 * (1.0 - tx_f) + h10 * tx_f) * (1.0 - tz_f) + (h01 * (1.0 - tx_f) + h11 * tx_f) * tz_f
            if math.isfinite(val):
                return val

    return gw.sample_height_bilerp(
        terrain_ctx["heights"],
        int(terrain_ctx["width"]),
        float(terrain_ctx["size_m"]),
        float(terrain_ctx["cell_m"]),
        wx,
        wz,
        bool(terrain_ctx["row_major_z"]),
    )


PIPE_LENGTH_M = 2.4
PIPE_STABLE_ID_PREFIX = 0x50495045 << 32  # ASCII "PIPE" << 32
PIPE_MATERIALS = ("concrete", "steel")
WASH_PLANT_STABLE_ID_PREFIX = 0x57415348 << 16  # ASCII "WASH" << 16


def _parse_stable_id(val) -> int | None:
    """Parse an exact positive stable_id from int or decimal string (safe for >53-bit JS IDs)."""
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, int):
        return val if val > 0 else None
    if isinstance(val, str):
        s = val.strip()
        if not s:
            return None
        try:
            iv = int(s, 10)
        except ValueError:
            return None
        return iv if iv > 0 else None
    try:
        iv = int(val)
    except (TypeError, ValueError):
        return None
    return iv if iv > 0 else None


def _ensure_pipes_container(sp: dict) -> dict:
    """Ensure site_props['pipes'] exists with canonical list/int fields."""
    pipes = sp.get("pipes")
    if not isinstance(pipes, dict):
        pipes = {"pieces": [], "pallets": [], "next_id": 1, "flows": []}
        sp["pipes"] = pipes
    if not isinstance(pipes.get("pieces"), list):
        pipes["pieces"] = []
    if not isinstance(pipes.get("pallets"), list):
        pipes["pallets"] = []
    if not isinstance(pipes.get("flows"), list):
        pipes["flows"] = []
    if not isinstance(pipes.get("next_id"), int):
        pipes["next_id"] = 1
    return pipes


def _alloc_pipe_stable_id(pipes_dict: dict) -> int:
    """Allocate a unique PIPE stable_id (0x50495045 << 32 | seq) and advance next_id."""
    max_low = 0
    for pc in pipes_dict.get("pieces") or []:
        if not isinstance(pc, dict):
            continue
        sid = int(pc.get("stable_id") or 0)
        if (sid >> 32) == 0x50495045:
            max_low = max(max_low, sid & 0xFFFFFFFF)
    seq = max(int(pipes_dict.get("next_id") or 1), max_low + 1)
    pipes_dict["next_id"] = seq + 1
    return PIPE_STABLE_ID_PREFIX | seq


def _pipe_end_world_pos(pc: dict, end_idx: int) -> tuple[float, float, float]:
    """Compute world (x, y, z) of end 0 (-fwd) or end 1 (+fwd) of a pipe piece."""
    pos = pc.get("position") or [0.0, 0.0, 0.0]
    x, y, z = float(pos[0]), float(pos[1]), float(pos[2])
    sign = -1.0 if end_idx == 0 else 1.0
    half_l = 0.5 * PIPE_LENGTH_M
    yaw = float(pc.get("yaw") or 0.0)
    pitch = float(pc.get("pitch") or 0.0)
    cp = math.cos(pitch)
    return (
        x + sign * half_l * cp * math.sin(yaw),
        y + sign * half_l * math.sin(pitch),
        z + sign * half_l * cp * math.cos(yaw),
    )


def _ensure_joints_list(pc: dict) -> list:
    joints = pc.get("joints")
    if not isinstance(joints, list):
        joints = [None, None, None, None]
        pc["joints"] = joints
    while len(joints) < 4:
        joints.append(None)
    return joints


def _reconcile_pipe_joints(
    pieces: list[dict],
    changed_sids: set[int],
    snap_dist_m: float = 0.35,
    auto_connect: bool = True,
) -> None:
    """Break stale joints on changed pipes and optionally link nearby free pipe ends."""
    by_sid: dict[int, dict] = {}
    for pc in pieces:
        if isinstance(pc, dict) and pc.get("stable_id") is not None:
            by_sid[int(pc["stable_id"])] = pc

    # Pass 1: unlink stale or missing neighbor references
    for sid in changed_sids:
        pc = by_sid.get(sid)
        if pc is None or pc.get("kind") != "pipe":
            continue
        joints = _ensure_joints_list(pc)
        for ei in (0, 1):
            j = joints[ei]
            if not isinstance(j, dict):
                continue
            nb_sid = int(j.get("piece") or 0)
            nb_end = int(j.get("end") or 0)
            nb = by_sid.get(nb_sid)
            if nb is None or nb_end not in (0, 1, 2, 3):
                joints[ei] = None
                continue
            nb_joints = _ensure_joints_list(nb)
            if nb.get("kind") != "pipe":
                # Keep junction-box / non-pipe distance check simple using piece center
                p_end = _pipe_end_world_pos(pc, ei)
                np = nb.get("position") or [0.0, 0.0, 0.0]
                if math.dist(p_end, (float(np[0]), float(np[1]), float(np[2]))) > 1.5:
                    joints[ei] = None
                    if isinstance(nb_joints[nb_end], dict) and int(nb_joints[nb_end].get("piece") or 0) == sid:
                        nb_joints[nb_end] = None
                continue
            if math.dist(_pipe_end_world_pos(pc, ei), _pipe_end_world_pos(nb, nb_end)) > snap_dist_m:
                joints[ei] = None
                if isinstance(nb_joints[nb_end], dict) and int(nb_joints[nb_end].get("piece") or 0) == sid:
                    nb_joints[nb_end] = None

    if not auto_connect:
        return

    # Pass 2: connect free ends of changed pipes to nearest free end of any other pipe
    pipe_pieces = [pc for pc in pieces if isinstance(pc, dict) and pc.get("kind") == "pipe" and pc.get("stable_id") is not None]
    for sid in sorted(changed_sids):
        pc = by_sid.get(sid)
        if pc is None or pc.get("kind") != "pipe":
            continue
        joints = _ensure_joints_list(pc)
        for ei in (0, 1):
            if joints[ei] is not None:
                continue
            p_pos = _pipe_end_world_pos(pc, ei)
            best_d = snap_dist_m
            best_nb = None
            best_ej = -1
            for nb in pipe_pieces:
                nb_sid = int(nb["stable_id"])
                if nb_sid == sid:
                    continue
                nb_joints = _ensure_joints_list(nb)
                for ej in (0, 1):
                    if nb_joints[ej] is not None:
                        continue
                    d = math.dist(p_pos, _pipe_end_world_pos(nb, ej))
                    if d <= best_d:
                        best_d = d
                        best_nb = nb
                        best_ej = ej
            if best_nb is not None:
                nb_sid = int(best_nb["stable_id"])
                nb_joints = _ensure_joints_list(best_nb)
                joints[ei] = {"piece": nb_sid, "end": best_ej}
                nb_joints[best_ej] = {"piece": sid, "end": ei}


def _scrub_deleted_pipe_refs(pipes_dict: dict, deleted_sids: set[int]) -> None:
    """Remove all joint and flow references to deleted pipe stable_ids."""
    if not deleted_sids:
        return
    for pc in pipes_dict.get("pieces") or []:
        if not isinstance(pc, dict):
            continue
        joints = pc.get("joints")
        if isinstance(joints, list):
            for i, j in enumerate(joints):
                if isinstance(j, dict) and int(j.get("piece") or 0) in deleted_sids:
                    joints[i] = None
    flows = pipes_dict.get("flows")
    if isinstance(flows, list) and flows:
        kept_flows = []
        for fl in flows:
            if isinstance(fl, dict):
                refs = set()
                for rk in ("piece", "from_piece", "to_piece", "stable_id", "source", "target"):
                    val = fl.get(rk)
                    if isinstance(val, int):
                        refs.add(val)
                if isinstance(fl.get("pieces"), list):
                    refs.update(int(x) for x in fl["pieces"] if isinstance(x, int))
                if refs & deleted_sids:
                    continue
            kept_flows.append(fl)
        pipes_dict["flows"] = kept_flows


def _commit_dirty_sections(
    source_save: Path,
    target_save: Path,
    manifest: dict,
    meta_idx: dict,
    prev_seq: int,
    encoded_dirty: dict[str, bytes],
    run_backup_fn=None,
    label: str = "section edit",
) -> tuple[int, dict]:
    """Atomically replace dirty top-level sections, verify commit & byte readback, and replace target_save."""
    gw = _gw()
    backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    new_seq = prev_seq + 1
    try:
        shutil.copyfile(source_save, tmp_path)
        with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = gw.apply_section_replacements(
                out_f, src_f, manifest, meta_idx, encoded_dirty, cctx, out_f.tell()
            )
            _write_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = gw.read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after {label}: {v_seq} != {new_seq}")
            v_meta_idx = gw.load_metadata_index(vf, v_man)
            for sec_name, expected in encoded_dirty.items():
                v_raw = gw.read_section_raw(vf, v_man, v_meta_idx, sec_name, verify_hash=True)
                if v_raw != expected:
                    raise ValueError(f"Readback verification failed for section '{sec_name}'.")

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise
    return new_seq, backup_info


def _get_item_pos_yaw(obj: dict, pos_keys: tuple[str, ...], yaw_keys: tuple[str, ...]) -> tuple[str, list, float]:
    """Return (pos_key, pos_list, yaw_rad) from an entity dict."""
    pos_key = None
    pos_list = None
    for pk in pos_keys:
        v = obj.get(pk)
        if isinstance(v, list) and len(v) >= 3:
            pos_key = pk
            pos_list = v
            break
    if pos_key is None or pos_list is None:
        raise ValueError(f"Entity missing 3D position field ({pos_keys}).")
    gw = _gw()
    yaw_val: float | None = None
    for yk in yaw_keys:
        if obj.get(yk) is not None and not isinstance(obj[yk], (list, dict, bool)):
            yaw_val = float(obj[yk])
            break
    if yaw_val is None and isinstance(obj.get("quaternion_xyzw"), list):
        yaw_val = gw._quat_yaw(obj["quaternion_xyzw"], 0.0)
    return pos_key, pos_list, float(yaw_val or 0.0)


def move_entities_in_save(
    source_save: Path,
    target_save: Path,
    moves: list[dict],
    terrain_ctx: dict,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Move and/or rotate vehicles, wash plants, gold rooms, tables, trailers, conveyors, feeders, trommels, pumps, or generators."""
    if not isinstance(moves, list) or not moves:
        raise ValueError("moves must be a non-empty list.")
    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before moving entities.")

    source_save = Path(source_save)
    target_save = Path(target_save)
    gw = _gw()
    half = float(terrain_ctx["size_m"]) * 0.5

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        meta_idx = gw.load_metadata_index(f, manifest)
        key_spans = meta_idx["spans"]

        loaded: dict[str, object] = {}
        dirty: set[str] = set()
        fine_tile_cache: dict[tuple[int, int], dict] = {}
        fine_block = manifest.get("fine")
        fine_index = (
            {(int(t[0]), int(t[1])): i for i, t in enumerate(fine_block["tiles"]) if len(t) >= 4}
            if isinstance(fine_block, dict) and isinstance(fine_block.get("tiles"), list)
            else None
        )

        gwb_heights: list[float] | None = None
        if manifest.get("_is_v6") and fine_index:
            base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
            if base_id:
                with gw.V6BaselineStore(source_save, base_id) as bstore:
                    if "terrain.heights" in bstore.planes:
                        gwb_heights = gw.read_v6_baseline_plane(manifest, bstore, "terrain.heights")

        def get_sec(sec_name: str):
            if sec_name not in loaded:
                if sec_name not in key_spans:
                    raise ValueError(f"Save section '{sec_name}' not found.")
                raw = gw.read_section_raw(f, manifest, meta_idx, sec_name, verify_hash=True)
                _, pos = mp_decode(raw, 0)
                val, _ = mp_decode(raw, pos)
                loaded[sec_name] = val
            return loaded[sec_name]

        def opt_sec(sec_name: str):
            return get_sec(sec_name) if sec_name in key_spans else None

        def ground_y(wx: float, wz: float) -> float:
            return _sample_ground_y(f, manifest, terrain_ctx, wx, wz, gw, fine_tile_cache, fine_index, gwb_heights=gwb_heights)

        explicit_set: set[tuple[str, int]] = set()
        for mv in moves:
            if isinstance(mv, dict) and mv.get("move_type") is not None and mv.get("raw_idx") is not None:
                explicit_set.add((str(mv["move_type"]), int(mv["raw_idx"])))

        moved_count = 0
        co_moved_count = 0
        moved_pipe_sids: set[int] = set()

        for idx_m, mv in enumerate(moves):
            if not isinstance(mv, dict):
                raise ValueError(f"Invalid move entry at index {idx_m}.")
            move_type = str(mv.get("move_type") or "")
            raw_idx = int(mv["raw_idx"])
            new_x = max(-half, min(half, float(mv["x"])))
            new_z = max(-half, min(half, float(mv["z"])))
            new_yaw = _norm_angle_rad(float(mv["yaw"]))
            if not (math.isfinite(new_x) and math.isfinite(new_z) and math.isfinite(new_yaw)):
                raise ValueError(f"Non-finite coordinates/yaw for {move_type} #{raw_idx}.")
            auto_ground = bool(mv.get("auto_ground_y", True))
            move_interior = bool(mv.get("move_interior", True))
            exp_sid = _parse_stable_id(mv.get("stable_id"))

            def _resolve_new_y(old_x: float, old_y: float, old_z: float) -> float:
                if mv.get("y") is not None and not auto_ground:
                    return float(mv["y"])
                old_g = ground_y(old_x, old_z)
                new_g = ground_y(new_x, new_z)
                clearance = max(0.0, min(5.0, old_y - old_g))
                return new_g + clearance

            def _check_sid(obj: dict) -> None:
                if exp_sid is not None:
                    actual_sid = obj.get("stable_id") if "stable_id" in obj else obj.get("stableId")
                    if actual_sid is not None and int(actual_sid) != exp_sid:
                        raise ValueError(
                            f"Stable ID mismatch for {move_type}[{raw_idx}]: expected {exp_sid}, got {actual_sid}."
                        )

            if move_type == "vehicle":
                machines = get_sec("machines")
                m = machines[raw_idx]
                pos = m.get("translation")
                if not isinstance(pos, list) or len(pos) < 3:
                    raise ValueError(f"Machine[{raw_idx}] missing translation.")
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                old_yaw = float(m.get("heading") or 0.0)
                new_y = _resolve_new_y(old_x, old_y, old_z)
                _set_pos3_like(pos, new_x, new_y, new_z)
                if "heading" in m:
                    m["heading"] = like(m["heading"], new_yaw)
                for z_key in ("ground_pitch", "ground_roll"):
                    if z_key in m and m[z_key] is not None:
                        m[z_key] = like(m[z_key], 0.0)
                k440 = m.get("k440")
                if isinstance(k440, dict):
                    if "chassis_pose_initialized" in k440:
                        k440["chassis_pose_initialized"] = False
                    if isinstance(k440.get("chassis_quaternion_xyzw"), list):
                        _set_yaw_quat_like(k440["chassis_quaternion_xyzw"], new_yaw)
                    _zero_vec3_like(k440.get("chassis_velocity_mps"))
                    _zero_vec3_like(k440.get("chassis_angular_velocity_radians_per_second"))
                dirty.add("machines")
                moved_count += 1

                # Rigidly co-move any trailer hitched to this machine
                ll = opt_sec("low_loaders")
                if isinstance(ll, dict):
                    d_yaw = new_yaw - old_yaw
                    for t_idx, tr in enumerate(ll.get("trailers") or []):
                        if not isinstance(tr, dict) or tr.get("hitch_owner") != raw_idx:
                            continue
                        if ("trailer", t_idx) in explicit_set:
                            continue
                        dp = tr.get("deck_pose")
                        if not isinstance(dp, dict) or not isinstance(dp.get("translation"), list):
                            continue
                        tp = dp["translation"]
                        tx_old, ty_old, tz_old = float(tp[0]), float(tp[1]), float(tp[2])
                        ndx, ndz = _rotate_xz_offset(tx_old - old_x, tz_old - old_z, d_yaw)
                        tx_new, tz_new = new_x + ndx, new_z + ndz
                        ty_new = ground_y(tx_new, tz_new) + max(0.0, min(5.0, ty_old - ground_y(tx_old, tz_old)))
                        _set_pos3_like(tp, tx_new, ty_new, tz_new)
                        _set_yaw_quat_like(dp.get("quaternion_xyzw"), float(tr.get("heading") or old_yaw) + d_yaw)
                        _zero_vec3_like(dp.get("linear_velocity_mps"))
                        _zero_vec3_like(dp.get("angular_velocity_radians_per_second"))
                        gp = tr.get("gooseneck_pose")
                        if isinstance(gp, dict) and isinstance(gp.get("translation"), list):
                            _set_pos3_like(gp["translation"], tx_new, ty_new, tz_new)
                            _set_yaw_quat_like(gp.get("quaternion_xyzw"), float(tr.get("heading") or old_yaw) + d_yaw)
                            _zero_vec3_like(gp.get("linear_velocity_mps"))
                            _zero_vec3_like(gp.get("angular_velocity_radians_per_second"))
                        if "heading" in tr:
                            tr["heading"] = like(tr["heading"], _norm_angle_rad(float(tr["heading"]) + d_yaw))
                        for z_key in ("settled_pitch_radians", "settled_roll_radians"):
                            if z_key in tr and tr[z_key] is not None:
                                tr[z_key] = like(tr[z_key], 0.0)
                        dirty.add("low_loaders")
                        co_moved_count += 1

            elif move_type == "wash_plant":
                wps = get_sec("wash_plants")
                wp = wps[raw_idx]
                _check_sid(wp)
                pos = wp["position"]
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                new_y = _resolve_new_y(old_x, old_y, old_z)
                _set_pos3_like(pos, new_x, new_y, new_z)
                if "yaw" in wp:
                    wp["yaw"] = like(wp["yaw"], new_yaw)
                for z_key in ("pitch", "roll"):
                    if z_key in wp and wp[z_key] is not None:
                        wp[z_key] = like(wp[z_key], 0.0)
                if "relocated" in wp:
                    wp["relocated"] = True
                dirty.add("wash_plants")
                moved_count += 1

            elif move_type == "gold_room":
                gc = get_sec("gold_cleanup")
                rooms = gc["gold_rooms"]
                room = rooms[raw_idx]
                _check_sid(room)
                pos = room["position"]
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                old_yaw = float(room.get("yaw") or 0.0)
                new_y = _resolve_new_y(old_x, old_y, old_z)
                d_yaw = new_yaw - old_yaw
                dy = new_y - old_y
                _set_pos3_like(pos, new_x, new_y, new_z)
                if isinstance(room.get("previous_position"), list):
                    _set_pos3_like(room["previous_position"], new_x, new_y, new_z)
                if "yaw" in room:
                    room["yaw"] = like(room["yaw"], new_yaw)
                for z_key in ("pitch", "roll"):
                    if z_key in room and room[z_key] is not None:
                        room[z_key] = like(room[z_key], 0.0)
                _zero_vec3_like(room.get("velocity"))
                _zero_vec3_like(room.get("angular_velocity"))
                if "sleeping" in room:
                    room["sleeping"] = True

                if move_interior:
                    moved_pallet_sids: set[int] = set()
                    for t_idx, tbl in enumerate(gc.get("tables") or []):
                        if not isinstance(tbl, dict) or ("gold_table", t_idx) in explicit_set:
                            continue
                        t_pos = tbl.get("position")
                        if not isinstance(t_pos, list) or len(t_pos) < 3:
                            continue
                        tx_old, ty_old, tz_old = float(t_pos[0]), float(t_pos[1]), float(t_pos[2])
                        kind_l = str(tbl.get("kind") or "").lower()
                        if "container" in kind_l and math.hypot(tx_old - old_x, tz_old - old_z) <= 4.5:
                            ndx, ndz = _rotate_xz_offset(tx_old - old_x, tz_old - old_z, d_yaw)
                            _set_pos3_like(t_pos, new_x + ndx, ty_old + dy, new_z + ndz)
                            if "yaw" in tbl and tbl["yaw"] is not None:
                                tbl["yaw"] = like(tbl["yaw"], _norm_angle_rad(float(tbl["yaw"]) + d_yaw))
                            if tbl.get("loaded_pallet") is not None:
                                moved_pallet_sids.add(int(tbl["loaded_pallet"]))
                            co_moved_count += 1

                    c_old, s_old = math.cos(old_yaw), math.sin(old_yaw)
                    for pal in gc.get("pallets") or []:
                        if not isinstance(pal, dict) or pal.get("carried"):
                            continue
                        p_pos = pal.get("position")
                        if not isinstance(p_pos, list) or len(p_pos) < 3:
                            continue
                        px_old, py_old, pz_old = float(p_pos[0]), float(p_pos[1]), float(p_pos[2])
                        p_sid = int(pal.get("stable_id") or 0)
                        dx_p, dz_p = px_old - old_x, pz_old - old_z
                        lx_p = dx_p * c_old - dz_p * s_old
                        lz_p = dx_p * s_old + dz_p * c_old
                        inside_room = abs(lx_p) <= 1.8 and abs(lz_p) <= 3.6
                        if p_sid in moved_pallet_sids or inside_room:
                            ndx, ndz = _rotate_xz_offset(dx_p, dz_p, d_yaw)
                            _set_pos3_like(p_pos, new_x + ndx, py_old + dy, new_z + ndz)
                            if isinstance(pal.get("previous_position"), list):
                                _set_pos3_like(pal["previous_position"], new_x + ndx, py_old + dy, new_z + ndz)
                            _rotate_quat_yaw_like(pal.get("quaternion_xyzw"), d_yaw)
                            _zero_vec3_like(pal.get("velocity"))
                            if "sleeping" in pal:
                                pal["sleeping"] = True
                            co_moved_count += 1

                dirty.add("gold_cleanup")
                moved_count += 1

            elif move_type == "gold_table":
                gc = get_sec("gold_cleanup")
                tbl = gc["tables"][raw_idx]
                _check_sid(tbl)
                pos = tbl["position"]
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                old_yaw = float(tbl.get("yaw") or 0.0)
                new_y = _resolve_new_y(old_x, old_y, old_z)
                d_yaw = new_yaw - old_yaw
                dy = new_y - old_y
                _set_pos3_like(pos, new_x, new_y, new_z)
                if "yaw" in tbl:
                    tbl["yaw"] = like(tbl["yaw"], new_yaw)
                lp = tbl.get("loaded_pallet")
                if lp is not None:
                    for pal in gc.get("pallets") or []:
                        if isinstance(pal, dict) and int(pal.get("stable_id") or 0) == int(lp) and not pal.get("carried"):
                            p_pos = pal.get("position")
                            if isinstance(p_pos, list) and len(p_pos) >= 3:
                                ndx, ndz = _rotate_xz_offset(float(p_pos[0]) - old_x, float(p_pos[2]) - old_z, d_yaw)
                                _set_pos3_like(p_pos, new_x + ndx, float(p_pos[1]) + dy, new_z + ndz)
                                if isinstance(pal.get("previous_position"), list):
                                    _set_pos3_like(pal["previous_position"], new_x + ndx, float(p_pos[1]), new_z + ndz)
                                _rotate_quat_yaw_like(pal.get("quaternion_xyzw"), d_yaw)
                                _zero_vec3_like(pal.get("velocity"))
                                co_moved_count += 1
                dirty.add("gold_cleanup")
                moved_count += 1

            elif move_type == "trailer":
                ll = get_sec("low_loaders")
                tr = ll["trailers"][raw_idx]
                dp = tr.get("deck_pose")
                if isinstance(dp, dict) and isinstance(dp.get("translation"), list):
                    pos = dp["translation"]
                elif isinstance(tr.get("translation"), list):
                    pos = tr["translation"]
                else:
                    pos = tr["position"]
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                new_y = _resolve_new_y(old_x, old_y, old_z)
                _set_pos3_like(pos, new_x, new_y, new_z)
                if isinstance(dp, dict):
                    _set_yaw_quat_like(dp.get("quaternion_xyzw"), new_yaw)
                    _zero_vec3_like(dp.get("linear_velocity_mps"))
                    _zero_vec3_like(dp.get("angular_velocity_radians_per_second"))
                gp = tr.get("gooseneck_pose")
                if isinstance(gp, dict) and isinstance(gp.get("translation"), list):
                    _set_pos3_like(gp["translation"], new_x, new_y, new_z)
                    _set_yaw_quat_like(gp.get("quaternion_xyzw"), new_yaw)
                    _zero_vec3_like(gp.get("linear_velocity_mps"))
                    _zero_vec3_like(gp.get("angular_velocity_radians_per_second"))
                if "heading" in tr:
                    tr["heading"] = like(tr["heading"], new_yaw)
                for z_key in ("settled_pitch_radians", "settled_roll_radians"):
                    if z_key in tr and tr[z_key] is not None:
                        tr[z_key] = like(tr[z_key], 0.0)
                if tr.get("hitch_owner") is not None:
                    tr["hitch_owner"] = None
                    if "mode" in tr:
                        tr["mode"] = "uncoupled-travel"
                dirty.add("low_loaders")
                moved_count += 1

            elif move_type in ("conveyor", "feeder", "trommel"):
                sec_map = {
                    "conveyor": ("tracked_conveyors", "conveyors"),
                    "feeder": ("feeders", "feeders"),
                    "trommel": ("mobile_trommels", "trommels"),
                }
                sec_name, list_key = sec_map[move_type]
                sec_dict = get_sec(sec_name)
                obj = sec_dict[list_key][raw_idx]
                _check_sid(obj)
                _, pos, _ = _get_item_pos_yaw(obj, ("translation", "position"), ("heading", "yaw"))
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                new_y = _resolve_new_y(old_x, old_y, old_z)
                _set_pos3_like(pos, new_x, new_y, new_z)
                if "heading" in obj and obj["heading"] is not None:
                    obj["heading"] = like(obj["heading"], new_yaw)
                if "yaw" in obj and obj["yaw"] is not None:
                    obj["yaw"] = like(obj["yaw"], new_yaw)
                _set_yaw_quat_like(obj.get("quaternion_xyzw"), new_yaw)
                for z_key in ("bodyPitchRadians", "bodyRollRadians", "pitch", "roll"):
                    if z_key in obj and obj[z_key] is not None:
                        obj[z_key] = like(obj[z_key], 0.0)
                dirty.add(sec_name)
                moved_count += 1

            elif move_type in ("water_pump", "generator"):
                wt = get_sec("world_tools")
                list_key = "water_pumps" if move_type == "water_pump" else "generators"
                obj = wt[list_key][raw_idx]
                _check_sid(obj)
                _, pos, _ = _get_item_pos_yaw(obj, ("position", "translation"), ("yaw", "heading"))
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                new_y = _resolve_new_y(old_x, old_y, old_z)
                _set_pos3_like(pos, new_x, new_y, new_z)
                if isinstance(obj.get("previous_position"), list):
                    _set_pos3_like(obj["previous_position"], new_x, new_y, new_z)
                if "yaw" in obj and obj["yaw"] is not None:
                    obj["yaw"] = like(obj["yaw"], new_yaw)
                _set_yaw_quat_like(obj.get("quaternion_xyzw"), new_yaw)
                _zero_vec3_like(obj.get("velocity"))
                _zero_vec3_like(obj.get("angular_velocity"))
                if "revision" in wt and isinstance(wt["revision"], int):
                    wt["revision"] = int(wt["revision"]) + 1
                dirty.add("world_tools")
                moved_count += 1

            elif move_type == "pipe":
                sp = get_sec("site_props")
                pipes_dict = _ensure_pipes_container(sp)
                pieces = pipes_dict["pieces"]
                pc = None
                if exp_sid is not None:
                    for cand in pieces:
                        if isinstance(cand, dict) and int(cand.get("stable_id") or 0) == exp_sid:
                            pc = cand
                            break
                if pc is None:
                    if 0 <= raw_idx < len(pieces) and isinstance(pieces[raw_idx], dict):
                        pc = pieces[raw_idx]
                    else:
                        raise ValueError(f"Pipe piece not found (raw_idx={raw_idx}, stable_id={exp_sid}).")
                _check_sid(pc)
                if str(pc.get("kind") or "") != "pipe":
                    raise ValueError(f"site_props.pipes.pieces[{raw_idx}] is not a pipe (kind={pc.get('kind')!r}).")
                pos = pc.get("position")
                if not isinstance(pos, list) or len(pos) < 3:
                    raise ValueError(f"Pipe #{pc.get('stable_id')} missing 3D position.")
                old_x, old_y, old_z = float(pos[0]), float(pos[1]), float(pos[2])
                if mv.get("y") is not None and not auto_ground:
                    new_y = float(mv["y"])
                    if not math.isfinite(new_y):
                        raise ValueError(f"Non-finite Y coordinate for pipe #{pc.get('stable_id')}.")
                else:
                    old_g = ground_y(old_x, old_z)
                    new_g = ground_y(new_x, new_z)
                    clearance = max(-3.0, min(5.0, old_y - old_g))
                    new_y = new_g + clearance
                _set_pos3_like(pos, new_x, new_y, new_z)
                pc["yaw"] = like(pc.get("yaw", F32(0.0)), new_yaw)
                if mv.get("pitch") is not None:
                    pitch_val = float(mv["pitch"])
                    if not math.isfinite(pitch_val):
                        raise ValueError(f"Non-finite pitch for pipe #{pc.get('stable_id')}.")
                    pitch_val = max(-0.7854, min(0.7854, pitch_val))
                    pc["pitch"] = like(pc.get("pitch", F32(0.0)), pitch_val)
                if mv.get("material") is not None:
                    mat_val = str(mv["material"]).strip().lower()
                    if mat_val not in PIPE_MATERIALS:
                        raise ValueError(f"Unsupported pipe material: {mv['material']!r} (expected concrete or steel).")
                    pc["material"] = mat_val
                pc["motion"] = None
                pc["rigged"] = False
                pc["carrier"] = None
                pc["pallet"] = None
                if pc.get("stable_id") is not None:
                    moved_pipe_sids.add(int(pc["stable_id"]))
                dirty.add("site_props")
                moved_count += 1

            else:
                raise ValueError(f"Unsupported move_type: {move_type!r}")

        if moved_pipe_sids and "site_props" in loaded:
            _reconcile_pipe_joints(
                loaded["site_props"]["pipes"]["pieces"],
                moved_pipe_sids,
                auto_connect=True,
            )

        if not dirty:
            return {
                "ok": True,
                "moved_count": 0,
                "co_moved_count": 0,
                "sections_updated": [],
                "commit_seq": prev_seq,
                "target_name": target_save.name,
                "backup": {"ok": True, "skipped": True},
            }

        encoded_dirty: dict[str, bytes] = {
            sec_name: mp_encode(sec_name) + mp_encode(loaded[sec_name])
            for sec_name in dirty
        }

    new_seq, backup_info = _commit_dirty_sections(
        source_save, target_save, manifest, meta_idx, prev_seq,
        encoded_dirty, run_backup_fn=run_backup_fn, label="entity move",
    )

    return {
        "ok": True,
        "moved_count": moved_count,
        "co_moved_count": co_moved_count,
        "sections_updated": sorted(dirty),
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }


def add_pipes_in_save(
    source_save: Path,
    target_save: Path,
    pipes_to_add: list[dict],
    terrain_ctx: dict,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Add one or more concrete/steel pipe pieces to site_props.pipes.pieces with optional joint linking."""
    if not isinstance(pipes_to_add, list) or not pipes_to_add:
        raise ValueError("pipes must be a non-empty list.")
    if len(pipes_to_add) > 200:
        raise ValueError("Cannot add more than 200 pipes in a single operation.")
    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before adding pipes.")

    source_save = Path(source_save)
    target_save = Path(target_save)
    gw = _gw()
    half = float(terrain_ctx["size_m"]) * 0.5

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        meta_idx = gw.load_metadata_index(f, manifest)
        if "site_props" not in meta_idx["spans"]:
            raise ValueError("Save section 'site_props' not found.")
        raw_sp = gw.read_section_raw(f, manifest, meta_idx, "site_props", verify_hash=True)
        _, pos = mp_decode(raw_sp, 0)
        sp, _ = mp_decode(raw_sp, pos)
        if not isinstance(sp, dict):
            raise ValueError("Save section 'site_props' is not a map.")
        pipes_dict = _ensure_pipes_container(sp)
        pieces = pipes_dict["pieces"]

        fine_tile_cache: dict[tuple[int, int], dict] = {}
        fine_block = manifest.get("fine")
        fine_index = (
            {(int(t[0]), int(t[1])): i for i, t in enumerate(fine_block["tiles"]) if len(t) >= 4}
            if isinstance(fine_block, dict) and isinstance(fine_block.get("tiles"), list)
            else None
        )
        gwb_heights: list[float] | None = None
        if manifest.get("_is_v6") and fine_index:
            base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
            if base_id:
                with gw.V6BaselineStore(source_save, base_id) as bstore:
                    if "terrain.heights" in bstore.planes:
                        gwb_heights = gw.read_v6_baseline_plane(manifest, bstore, "terrain.heights")

        added_sids_list: list[int] = []
        any_connect = False
        for i, spec in enumerate(pipes_to_add):
            if not isinstance(spec, dict):
                raise ValueError(f"Invalid pipe spec at index {i}.")
            mat = str(spec.get("material") or "concrete").strip().lower()
            if mat not in PIPE_MATERIALS:
                raise ValueError(f"Unsupported pipe material at index {i}: {spec.get('material')!r}.")
            px = max(-half, min(half, float(spec["x"])))
            pz = max(-half, min(half, float(spec["z"])))
            yaw = _norm_angle_rad(float(spec.get("yaw") or 0.0))
            pitch = max(-0.7854, min(0.7854, float(spec.get("pitch") or 0.0)))
            if not all(math.isfinite(v) for v in (px, pz, yaw, pitch)):
                raise ValueError(f"Non-finite coordinates or orientation for pipe at index {i}.")

            auto_ground = bool(spec.get("auto_ground_y", True))
            if spec.get("y") is not None and not auto_ground:
                py = float(spec["y"])
                if not math.isfinite(py):
                    raise ValueError(f"Non-finite Y coordinate for pipe at index {i}.")
            else:
                y_off = float(spec.get("y_offset_m") if spec.get("y_offset_m") is not None else 0.30)
                if not math.isfinite(y_off):
                    raise ValueError(f"Non-finite y_offset_m for pipe at index {i}.")
                y_off = max(-5.0, min(10.0, y_off))
                gy = _sample_ground_y(
                    f, manifest, terrain_ctx, px, pz, gw, fine_tile_cache, fine_index, gwb_heights=gwb_heights
                )
                py = gy + y_off

            if bool(spec.get("auto_connect", True)):
                any_connect = True

            sid = _alloc_pipe_stable_id(pipes_dict)
            pieces.append({
                "stable_id": sid,
                "kind": "pipe",
                "position": [F32(px), F32(py), F32(pz)],
                "yaw": F32(yaw),
                "pitch": F32(pitch),
                "rigged": False,
                "carrier": None,
                "pallet": None,
                "joints": [None, None, None, None],
                "material": mat,
                "age_seconds": 0.0,
                "removed_plugs": [False, False, False, False],
                "motion": None,
                "load": None,
            })
            added_sids_list.append(sid)

        if any_connect and added_sids_list:
            _reconcile_pipe_joints(pieces, set(added_sids_list), auto_connect=True)

        encoded_dirty = {"site_props": mp_encode("site_props") + mp_encode(sp)}

    new_seq, backup_info = _commit_dirty_sections(
        source_save, target_save, manifest, meta_idx, prev_seq,
        encoded_dirty, run_backup_fn=run_backup_fn, label="add pipes",
    )
    return {
        "ok": True,
        "added_count": len(added_sids_list),
        "added_stable_ids": added_sids_list,
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }


def delete_pipes_in_save(
    source_save: Path,
    target_save: Path,
    pipe_targets: list,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Delete specified kind=='pipe' pieces from site_props.pipes.pieces and scrub dangling joint/flow refs."""
    if not isinstance(pipe_targets, list) or not pipe_targets:
        raise ValueError("pipes must be a non-empty list of pipe stable_ids or target objects.")
    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before deleting pipes.")

    source_save = Path(source_save)
    target_save = Path(target_save)
    gw = _gw()

    target_sids: set[int] = set()
    target_idxs: set[int] = set()
    for t in pipe_targets:
        if isinstance(t, (int, str)) and not isinstance(t, bool):
            sid = _parse_stable_id(t)
            if sid is not None:
                target_sids.add(sid)
            else:
                raise ValueError(f"Invalid pipe delete target stable_id: {t!r}")
        elif isinstance(t, dict):
            sid = _parse_stable_id(t.get("stable_id"))
            if sid is not None:
                target_sids.add(sid)
            elif t.get("raw_idx") is not None:
                target_idxs.add(int(t["raw_idx"]))
        else:
            raise ValueError(f"Invalid pipe delete target: {t!r}")

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        meta_idx = gw.load_metadata_index(f, manifest)
        if "site_props" not in meta_idx["spans"]:
            raise ValueError("Save section 'site_props' not found.")
        raw_sp = gw.read_section_raw(f, manifest, meta_idx, "site_props", verify_hash=True)
        _, pos = mp_decode(raw_sp, 0)
        sp, _ = mp_decode(raw_sp, pos)
        if not isinstance(sp, dict):
            raise ValueError("Save section 'site_props' is not a map.")
        pipes_dict = _ensure_pipes_container(sp)
        pieces = pipes_dict["pieces"]

        kept: list = []
        deleted_sids: list[int] = []
        for idx, pc in enumerate(pieces):
            if isinstance(pc, dict) and str(pc.get("kind") or "") == "pipe":
                sid = int(pc.get("stable_id") or 0)
                if (sid > 0 and sid in target_sids) or (idx in target_idxs):
                    deleted_sids.append(sid)
                    continue
            kept.append(pc)

        if not deleted_sids:
            return {
                "ok": True,
                "deleted_count": 0,
                "deleted_stable_ids": [],
                "commit_seq": prev_seq,
                "target_name": target_save.name,
                "backup": {"ok": True, "skipped": True},
            }

        pipes_dict["pieces"] = kept
        _scrub_deleted_pipe_refs(pipes_dict, set(deleted_sids))
        encoded_dirty = {"site_props": mp_encode("site_props") + mp_encode(sp)}

    new_seq, backup_info = _commit_dirty_sections(
        source_save, target_save, manifest, meta_idx, prev_seq,
        encoded_dirty, run_backup_fn=run_backup_fn, label="delete pipes",
    )
    return {
        "ok": True,
        "deleted_count": len(deleted_sids),
        "deleted_stable_ids": deleted_sids,
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }


def _is_ocean_water_source(src: dict) -> bool:
    """Return True if a water_v2.sources entry matches the map-edge ocean boundary emitters."""
    pos = src.get("position")
    if not isinstance(pos, (list, tuple)) or len(pos) < 2:
        return False
    return (
        abs(float(pos[1])) >= 350.0
        and float(src.get("maximumSurfaceM") or 0.0) <= -1.0
        and float(src.get("radiusM") or 0.0) >= 8.0
    )


def _find_water_source_idx(sources: list, edit: dict) -> int | None:
    """Locate a water_v2.sources entry by coordinate proximity (<=0.25m), falling back to raw_idx."""
    tx_raw = edit.get("x")
    tz_raw = edit.get("z")
    has_coords = (
        tx_raw is not None
        and tz_raw is not None
        and not isinstance(tx_raw, bool)
        and not isinstance(tz_raw, bool)
    )
    raw_idx_val = edit.get("raw_idx")
    raw_idx: int | None = None
    if raw_idx_val is not None and not isinstance(raw_idx_val, bool):
        try:
            raw_idx = int(raw_idx_val)
        except (TypeError, ValueError):
            raw_idx = None

    if has_coords:
        tx = float(tx_raw)
        tz = float(tz_raw)
        if math.isfinite(tx) and math.isfinite(tz):
            if raw_idx is not None and 0 <= raw_idx < len(sources):
                cand = sources[raw_idx]
                pos = cand.get("position") if isinstance(cand, dict) else None
                if isinstance(pos, (list, tuple)) and len(pos) >= 2:
                    if math.hypot(float(pos[0]) - tx, float(pos[1]) - tz) <= 0.25:
                        return raw_idx
            best_idx: int | None = None
            best_dist = 0.25
            for i, cand in enumerate(sources):
                if not isinstance(cand, dict):
                    continue
                pos = cand.get("position")
                if not isinstance(pos, (list, tuple)) or len(pos) < 2:
                    continue
                d = math.hypot(float(pos[0]) - tx, float(pos[1]) - tz)
                if d <= best_dist:
                    best_dist = d
                    best_idx = i
            return best_idx

    if raw_idx is not None and 0 <= raw_idx < len(sources) and isinstance(sources[raw_idx], dict):
        return raw_idx
    return None


def edit_water_sources_in_save(
    source_save: Path,
    target_save: Path,
    edits: list,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Disable, enable, update, or delete emitters in water_v2.sources while preserving F32 types."""
    if not isinstance(edits, list) or not edits:
        raise ValueError("edits must be a non-empty list of water source edit objects.")
    allowed_actions = {"disable", "enable", "delete", "update"}
    for idx, edit in enumerate(edits):
        if not isinstance(edit, dict):
            raise ValueError(f"Invalid water source edit at index {idx}.")
        action = str(edit.get("action") or "").strip().lower()
        if action not in allowed_actions:
            raise ValueError(f"Unsupported water source action: {action!r}")

    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before editing water sources.")

    source_save = Path(source_save)
    target_save = Path(target_save)
    gw = _gw()

    disabled_count = 0
    enabled_count = 0
    updated_count = 0
    deleted_count = 0

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = gw.read_latest_commit(f)
        meta_idx = gw.load_metadata_index(f, manifest)
        if "water_v2" not in meta_idx["spans"]:
            raise ValueError("Save section 'water_v2' not found.")
        raw_w2 = gw.read_section_raw(f, manifest, meta_idx, "water_v2", verify_hash=True)
        _, pos = mp_decode(raw_w2, 0)
        w2, _ = mp_decode(raw_w2, pos)
        if not isinstance(w2, dict):
            raise ValueError("Save section 'water_v2' is not a map.")
        sources = w2.get("sources")
        if not isinstance(sources, list):
            raise ValueError("Save section 'water_v2.sources' is not a list.")

        for edit in edits:
            action = str(edit.get("action") or "").strip().lower()
            match_idx = _find_water_source_idx(sources, edit)
            if match_idx is None:
                continue
            src = sources[match_idx]
            if action == "disable":
                src["flowM3PerSecond"] = F32(0.0)
                disabled_count += 1
            elif action == "enable":
                flow_val = edit.get("flow_m3s")
                flow_f: float | None = None
                if flow_val is not None and not isinstance(flow_val, bool):
                    fv = float(flow_val)
                    if math.isfinite(fv) and fv > 0.0:
                        flow_f = fv
                if flow_f is None:
                    flow_f = 40.0 if _is_ocean_water_source(src) else 0.8
                src["flowM3PerSecond"] = F32(flow_f)
                enabled_count += 1
            elif action == "update":
                changed_any = False
                flow_val = edit.get("flow_m3s")
                if flow_val is not None and not isinstance(flow_val, bool):
                    fv = float(flow_val)
                    if not math.isfinite(fv) or fv < 0.0:
                        raise ValueError(f"Invalid flow_m3s value: {flow_val!r}")
                    src["flowM3PerSecond"] = F32(fv)
                    changed_any = True
                rad_val = edit.get("radius_m")
                if rad_val is not None and not isinstance(rad_val, bool):
                    rv = float(rad_val)
                    if not math.isfinite(rv) or rv <= 0.0:
                        raise ValueError(f"Invalid radius_m value: {rad_val!r}")
                    src["radiusM"] = F32(rv)
                    changed_any = True
                maxy_val = edit.get("max_surface_m")
                if maxy_val is not None and not isinstance(maxy_val, bool):
                    mv = float(maxy_val)
                    if not math.isfinite(mv):
                        raise ValueError(f"Invalid max_surface_m value: {maxy_val!r}")
                    src["maximumSurfaceM"] = F32(mv)
                    changed_any = True
                if changed_any:
                    updated_count += 1
            elif action == "delete":
                sources.pop(match_idx)
                deleted_count += 1

        changed_count = disabled_count + enabled_count + updated_count + deleted_count
        if changed_count == 0:
            return {
                "ok": True,
                "changed_count": 0,
                "disabled_count": 0,
                "enabled_count": 0,
                "updated_count": 0,
                "deleted_count": 0,
                "remaining_count": len(sources),
                "commit_seq": prev_seq,
                "target_name": target_save.name,
                "backup": {"ok": True, "skipped": True},
            }

        w2["revision"] = int(w2.get("revision") or 0) + 1
        encoded_dirty = {"water_v2": mp_encode("water_v2") + mp_encode(w2)}

    new_seq, backup_info = _commit_dirty_sections(
        source_save, target_save, manifest, meta_idx, prev_seq,
        encoded_dirty, run_backup_fn=run_backup_fn, label="edit water sources",
    )
    return {
        "ok": True,
        "changed_count": changed_count,
        "disabled_count": disabled_count,
        "enabled_count": enabled_count,
        "updated_count": updated_count,
        "deleted_count": deleted_count,
        "remaining_count": len(sources),
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }


def _load_water_depth_grid(save_path: Path, terrain_ctx: dict) -> list[float] | None:
    """Load the coarse terrain water_depth array from a save (v6 binary plane or legacy MsgPack)."""
    gw = _gw()
    width = int(terrain_ctx["width"])
    n_cells = width * width
    try:
        with open(save_path, "rb") as f:
            manifest, _, _, _, _ = gw.read_latest_commit(f)
            if manifest.get("_is_v6"):
                base_id = str((manifest.get("binary") or {}).get("base", {}).get("id") or "")
                plane_ids = {p.get("id") for p in (manifest.get("binary") or {}).get("planes", [])}
                if not base_id or "terrain.water_depth" not in plane_ids:
                    return None
                with gw.V6BaselineStore(save_path, base_id) as bstore:
                    return gw.read_v6_plane(f, manifest, bstore, "terrain.water_depth")
            body = manifest["body"]
            key_spans = gw.index_manifest_keys(f, body)
            if "terrain" not in key_spans:
                return None
            tc0, tc1 = key_spans["terrain"]
            t_raw = b"".join(gw.decode_chunk_entry(f, body[i]) for i in range(tc0, tc1 + 1))
            t_fields = _locate_map_fields(t_raw, "terrain", {"water_depth"}, n_cells)
            wd_start = t_fields.get("water_depth")
            wd_data = _f32_array_data_offset(t_raw, wd_start, n_cells) if wd_start is not None else None
            if wd_data is None:
                return None
            return _unpack_coarse_f32(t_raw, wd_data, n_cells)
    except Exception:
        return None


def _query_water_surface(
    wd_vals: list[float] | None,
    heights: list[float],
    terrain_ctx: dict,
    wx: float,
    wz: float,
    radius_m: float,
    mode: str = "median",
) -> float | None:
    """Return median or max water surface elevation (height + water_depth) within radius_m of (wx, wz)."""
    if not wd_vals or not heights:
        return None
    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])
    half = float(terrain_ctx["size_m"]) * 0.5
    gx_c = (float(wx) + half) / cell_m
    gz_c = (float(wz) + half) / cell_m
    rad_g = max(1.0, float(radius_m) / cell_m)
    r2 = rad_g * rad_g
    gx0 = max(0, int(math.floor(gx_c - rad_g)))
    gx1 = min(width - 1, int(math.ceil(gx_c + rad_g)))
    gz0 = max(0, int(math.floor(gz_c - rad_g)))
    gz1 = min(width - 1, int(math.ceil(gz_c + rad_g)))
    surfs: list[float] = []
    for gz in range(gz0, gz1 + 1):
        dz = gz - gz_c
        dz2 = dz * dz
        row_base = gz * width if row_major_z else 0
        for gx in range(gx0, gx1 + 1):
            dx = gx - gx_c
            if dx * dx + dz2 > r2:
                continue
            src = (row_base + gx) if row_major_z else (gx * width + gz)
            d = float(wd_vals[src])
            if math.isfinite(d) and d > 0.05:
                hv = float(heights[src])
                if math.isfinite(hv):
                    surfs.append(hv + d)
    if not surfs:
        return None
    if mode == "max":
        return max(surfs)
    surfs.sort()
    n = len(surfs)
    mid = n // 2
    return surfs[mid] if (n % 2 == 1) else 0.5 * (surfs[mid - 1] + surfs[mid])


def _detect_local_lake_level(
    save_path: Path,
    wd_vals: list[float] | None,
    terrain_ctx: dict,
    wx: float,
    wz: float,
) -> float | None:
    """Detect the dominant nearby lake/pond/ocean surface elevation around (wx, wz)."""
    heights = terrain_ctx.get("heights") or []
    lvl = _query_water_surface(wd_vals, heights, terrain_ctx, wx, wz, 80.0, mode="median")
    if lvl is not None:
        return lvl
    lvl = _query_water_surface(wd_vals, heights, terrain_ctx, wx, wz, 160.0, mode="median")
    if lvl is not None:
        return lvl
    gw = _gw()
    try:
        with open(save_path, "rb") as f:
            man, _, _, _, _ = gw.read_latest_commit(f)
            meta_idx = gw.load_metadata_index(f, man)
            if "water_v2" not in meta_idx["spans"]:
                return None
            raw_w2 = gw.read_section_raw(f, man, meta_idx, "water_v2")
            _, pos = mp_decode(raw_w2, 0)
            w2, _ = mp_decode(raw_w2, pos)
            if not isinstance(w2, dict):
                return None
            ocean_lvls = [
                float(src["maximumSurfaceM"])
                for src in (w2.get("sources") or [])
                if isinstance(src, dict)
                and _is_ocean_water_source(src)
                and src.get("maximumSurfaceM") is not None
                and math.isfinite(float(src["maximumSurfaceM"]))
            ]
            return max(ocean_lvls) if ocean_lvls else None
    except Exception:
        return None


def _smoothstep_1d_rect(v: float, lo: float, hi: float, w_lo: float, w_hi: float) -> float:
    """Return 1.0 on [lo, hi], 0.0 outside [lo-w_lo, hi+w_hi], and cubic smoothstep in between."""
    if lo <= v <= hi:
        return 1.0
    if v < lo:
        if w_lo <= 0.0:
            return 0.0
        t = (v - (lo - w_lo)) / w_lo
        if t <= 0.0:
            return 0.0
        if t >= 1.0:
            return 1.0
        return t * t * (3.0 - 2.0 * t)
    if w_hi <= 0.0:
        return 0.0
    t = ((hi + w_hi) - v) / w_hi
    if t <= 0.0:
        return 0.0
    if t >= 1.0:
        return 1.0
    return t * t * (3.0 - 2.0 * t)


def _wash_plant_layout(
    px: float,
    pz: float,
    yaw: float,
    use_deployed: bool,
    pad_front_m: float,
    pad_rear_m: float,
    pad_left_m: float,
    pad_right_m: float,
    terrain_ctx: dict,
    entity_type: str = "wash_plant",
    plant_kind: str = "tw2x",
    hopper_ground_level: bool = False,
    hopper_drop_m: float = 3.0,
    water_pit: bool = False,
    pit_layout: str = "split",
    pit_depth_m: float = 2.0,
    pit_width_m: float = 12.0,
    pit_length_m: float = 6.0,
    drain_pipes: bool = False,
    drain_pipe_material: str = "concrete",
    drain_direction: str = "both",
    drain_length_m: float = 14.4,
    drain_slope_pct: float = 2.5,
    drain_outfall_pit: bool = True,
    drain_outfall_size_m: float = 6.0,
) -> dict:
    """Compute plant-local and world geometry for pad box, recessed hopper bay, side/rear catch pits, and drain runs."""
    is_tw2x = (entity_type != "trommel") and (str(plant_kind or "tw2x").strip().lower() == "tw2x")
    if entity_type == "trommel":
        base_left, base_right, base_front, base_rear = 1.4, 1.4, 4.75, 4.75
    elif is_tw2x and use_deployed:
        base_left, base_right, base_front, base_rear = 3.2, 3.2, 16.0, 14.05
    elif is_tw2x:
        base_left, base_right, base_front, base_rear = 2.1, 2.1, 11.5, 5.75
    elif use_deployed:
        base_left, base_right, base_front, base_rear = 3.2, 3.2, 6.6, 14.05
    else:
        base_left, base_right, base_front, base_rear = 2.1, 2.1, 5.75, 5.75

    pf = max(0.0, min(40.0, float(pad_front_m)))
    pr = max(0.0, min(40.0, float(pad_rear_m)))
    pl = max(0.0, min(40.0, float(pad_left_m)))
    pri = max(0.0, min(40.0, float(pad_right_m)))

    eff_base_l = base_left
    eff_base_r = base_right
    lx_min = -(base_left + pl)
    lx_max = base_right + pri
    ly_min = -(base_rear + pr)
    ly_max = base_front + pf

    bay = None
    if hopper_ground_level:
        bay_hw = base_left + 0.8
        if entity_type == "trommel":
            bay_f = 4.5
        elif is_tw2x:
            bay_f = 10.0 if use_deployed else 7.5
        elif use_deployed:
            bay_f = 5.9
        else:
            bay_f = 5.5
        bay = {
            "x0": -bay_hw,
            "x1": bay_hw,
            "y0": -(base_rear + 0.5),
            "y1": bay_f,
            "wall_side": 1.8,
            "wall_rear": 2.0,
            "wall_front": 1.0,
            "drop_m": float(hopper_drop_m),
        }

    eff_pit_layout = str(pit_layout or "split").strip().lower()
    if eff_pit_layout not in ("single", "split"):
        eff_pit_layout = "split"

    pits: list[dict] = []
    front_pool_cy = -11.7
    front_pool_x_mid = 3.9
    front_pool_y0 = -14.7
    tw2x_outer_x = 6.8
    if water_pit:
        pit_wall = 0.75
        wall_in = 0.35
        if not is_tw2x:
            pit_y1 = -5.5 if entity_type == "trommel" else -(base_rear + 0.5)
            pit_wall_f = 0.55
            eff_len = float(pit_length_m)
            pit_y0 = pit_y1 - eff_len
            if eff_pit_layout == "split":
                side_w = max(3.5, 0.5 * float(pit_width_m))
                pits.append({
                    "name": "left",
                    "x0": -(1.0 + side_w),
                    "x1": -1.0,
                    "y0": pit_y0,
                    "y1": pit_y1,
                    "wall_l": pit_wall,
                    "wall_r": wall_in,
                    "wall_b": pit_wall,
                    "wall_f": pit_wall_f,
                    "depth_m": float(pit_depth_m),
                })
                pits.append({
                    "name": "right",
                    "x0": 1.0,
                    "x1": 1.0 + side_w,
                    "y0": pit_y0,
                    "y1": pit_y1,
                    "wall_l": wall_in,
                    "wall_r": pit_wall,
                    "wall_b": pit_wall,
                    "wall_f": pit_wall_f,
                    "depth_m": float(pit_depth_m),
                })
            else:
                eff_w = float(pit_width_m)
                pits.append({
                    "name": "center",
                    "x0": -0.5 * eff_w,
                    "x1": 0.5 * eff_w,
                    "y0": pit_y0,
                    "y1": pit_y1,
                    "wall_l": pit_wall,
                    "wall_r": pit_wall,
                    "wall_b": pit_wall,
                    "wall_f": pit_wall_f,
                    "depth_m": float(pit_depth_m),
                })
            for p in pits:
                lx_min = min(lx_min, p["x0"] - p["wall_l"])
                lx_max = max(lx_max, p["x1"] + p["wall_r"])
                ly_min = min(ly_min, p["y0"] - p["wall_b"])
        else:
            # TW2X: zero side ditches — entire left & right sides stay flat from ply = -7.70 m (pole idx 54) through +16.0 m.
            # Front runoff pool(s) feature a 45° vertical ramp and 45° horizontal corner flares toward the sluice tips.
            eff_w = max(3.0, min(24.0, float(pit_width_m)))
            half_w = max(3.5, 0.5 * eff_w) if eff_pit_layout == "split" else (0.5 * eff_w)
            outer_x = half_w
            tw2x_outer_x = outer_x
            run_45_nom = max(1.0, min(2.5, float(pit_depth_m)))
            front_y1 = -7.70 - run_45_nom
            front_wall_f = run_45_nom
            front_len = max(3.0, float(pit_length_m))
            front_y0 = front_y1 - front_len
            front_pool_y0 = front_y0
            front_pool_cy = 0.5 * (front_y0 + front_y1)
            front_pool_x_mid = 0.5 * (1.0 + outer_x)
            flare_meta = {
                "flare_45": True,
                "flare_lip_base_y": -7.70,
                "flare_lip_cap_y": -4.50,
                "flare_x_flat": 3.20,
            }
            if eff_pit_layout == "split":
                pits.append({
                    "name": "left_front",
                    "x0": -outer_x,
                    "x1": -1.0,
                    "y0": front_y0,
                    "y1": front_y1,
                    "wall_l": pit_wall,
                    "wall_r": wall_in,
                    "wall_b": pit_wall,
                    "wall_f": front_wall_f,
                    "depth_m": float(pit_depth_m),
                    **flare_meta,
                })
                pits.append({
                    "name": "right_front",
                    "x0": 1.0,
                    "x1": outer_x,
                    "y0": front_y0,
                    "y1": front_y1,
                    "wall_l": wall_in,
                    "wall_r": pit_wall,
                    "wall_b": pit_wall,
                    "wall_f": front_wall_f,
                    "depth_m": float(pit_depth_m),
                    **flare_meta,
                })
            else:
                pits.append({
                    "name": "front",
                    "x0": -outer_x,
                    "x1": outer_x,
                    "y0": front_y0,
                    "y1": front_y1,
                    "wall_l": pit_wall,
                    "wall_r": pit_wall,
                    "wall_b": pit_wall,
                    "wall_f": front_wall_f,
                    "depth_m": float(pit_depth_m),
                    **flare_meta,
                })
            eff_base_l = max(base_left, outer_x + pit_wall)
            eff_base_r = max(base_right, outer_x + pit_wall)
            lx_min = -(eff_base_l + pl)
            lx_max = eff_base_r + pri
            for p in pits:
                ly_min = min(ly_min, p["y0"] - p["wall_b"])
                ly_max = max(ly_max, p["y1"] + p["wall_f"])

        # Attach circular pump-hose sump metadata to every catch/runoff pool.
        for p in pits:
            pool_w = float(p["x1"] - p["x0"])
            pool_l = float(p["y1"] - p["y0"])
            max_r = max(0.9, 0.44 * min(pool_w, pool_l))
            r_inner = min(0.85, 0.45 * max_r)
            r_outer = min(2.05, max_r)
            p["sump_cx"] = 0.5 * (float(p["x0"]) + float(p["x1"]))
            p["sump_cy"] = 0.5 * (float(p["y0"]) + float(p["y1"]))
            p["sump_r_inner"] = r_inner
            p["sump_r_outer"] = r_outer
            p["sump_paint_r"] = min(1.05, r_inner + 0.20)
            p["sump_extra_m"] = 0.65
            p["dish_extra_m"] = 0.15

    pit = pits[0] if pits else None

    off_lx = 0.5 * (lx_min + lx_max)
    off_ly = 0.5 * (ly_min + ly_max)
    cy = math.cos(yaw)
    sy = math.sin(yaw)

    def _to_world(plx: float, ply: float) -> tuple[float, float]:
        return (px + plx * cy + ply * sy, pz - plx * sy + ply * cy)

    wx_c, wz_c = _to_world(off_lx, off_ly)
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    half = float(terrain_ctx["size_m"]) * 0.5
    pad_box = {
        "cx": (wx_c + half) / cell_m,
        "cz": (wz_c + half) / cell_m,
        "hw": (0.5 * (lx_max - lx_min)) / cell_m,
        "hh": (0.5 * (ly_max - ly_min)) / cell_m,
        "angle": -yaw,
    }

    drain_runs: list[dict] = []
    if water_pit and drain_pipes and pits:
        eff_slope_pct = max(0.5, float(drain_slope_pct))
        pitch = max(-0.35, min(-0.001, -math.atan(eff_slope_pct / 100.0)))
        cos_p = math.cos(pitch)
        sin_p = math.sin(pitch)
        outfall_blend = 1.8

        run_specs: list[tuple[str, str, float, float, float, float, float, float]] = []
        if is_tw2x:
            if drain_direction in ("left", "both"):
                in_lx, in_ly = -tw2x_outer_x + 0.6, front_pool_cy
                run_specs.append(("left", "left", in_lx, in_ly, -1.0, 0.0, _norm_angle_rad(yaw - math.pi * 0.5), (in_lx - lx_min) + 0.8 + outfall_blend + 0.5))
            if drain_direction in ("right", "both"):
                in_lx, in_ly = tw2x_outer_x - 0.6, front_pool_cy
                run_specs.append(("right", "right", in_lx, in_ly, 1.0, 0.0, _norm_angle_rad(yaw + math.pi * 0.5), (lx_max - in_lx) + 0.8 + outfall_blend + 0.5))
            if drain_direction == "rear":
                if eff_pit_layout == "split":
                    for p_name, x_in in (("left", -front_pool_x_mid), ("right", front_pool_x_mid)):
                        in_ly = front_pool_y0 + 0.6
                        run_specs.append(("rear", p_name, x_in, in_ly, 0.0, -1.0, _norm_angle_rad(yaw + math.pi), (in_ly - ly_min) + 0.8 + outfall_blend + 0.5))
                else:
                    in_ly = front_pool_y0 + 0.6
                    run_specs.append(("rear", "front", 0.0, in_ly, 0.0, -1.0, _norm_angle_rad(yaw + math.pi), (in_ly - ly_min) + 0.8 + outfall_blend + 0.5))
        elif eff_pit_layout == "split" and len(pits) == 2:
            lp, rp = pits[0], pits[1]
            pit_cy = 0.5 * (lp["y0"] + lp["y1"])
            if drain_direction in ("left", "both"):
                in_lx, in_ly = lp["x0"] + 0.6, pit_cy
                run_specs.append(("left", "left", in_lx, in_ly, -1.0, 0.0, _norm_angle_rad(yaw - math.pi * 0.5), (in_lx - lx_min) + 0.8 + outfall_blend + 0.5))
            if drain_direction in ("right", "both"):
                in_lx, in_ly = rp["x1"] - 0.6, pit_cy
                run_specs.append(("right", "right", in_lx, in_ly, 1.0, 0.0, _norm_angle_rad(yaw + math.pi * 0.5), (lx_max - in_lx) + 0.8 + outfall_blend + 0.5))
            if drain_direction == "rear":
                for p_obj in (lp, rp):
                    in_lx = 0.5 * (p_obj["x0"] + p_obj["x1"])
                    in_ly = p_obj["y0"] + 0.6
                    run_specs.append(("rear", p_obj["name"], in_lx, in_ly, 0.0, -1.0, _norm_angle_rad(yaw + math.pi), (in_ly - ly_min) + 0.8 + outfall_blend + 0.5))
        else:
            cp = pits[0]
            pit_cy = 0.5 * (cp["y0"] + cp["y1"])
            if drain_direction in ("left", "both"):
                in_lx, in_ly = cp["x0"] + 0.6, pit_cy
                run_specs.append(("left", "center", in_lx, in_ly, -1.0, 0.0, _norm_angle_rad(yaw - math.pi * 0.5), (in_lx - lx_min) + 0.8 + outfall_blend + 0.5))
            if drain_direction in ("right", "both"):
                in_lx, in_ly = cp["x1"] - 0.6, pit_cy
                run_specs.append(("right", "center", in_lx, in_ly, 1.0, 0.0, _norm_angle_rad(yaw + math.pi * 0.5), (lx_max - in_lx) + 0.8 + outfall_blend + 0.5))
            if drain_direction == "rear":
                in_lx, in_ly = 0.0, cp["y0"] + 0.6
                run_specs.append(("rear", "center", in_lx, in_ly, 0.0, -1.0, _norm_angle_rad(yaw + math.pi), (in_ly - ly_min) + 0.8 + outfall_blend + 0.5))

        for dkey, p_name, in_lx, in_ly, dir_x, dir_y, pipe_yaw, pad_clearance in run_specs:
            eff_horiz = max(float(drain_length_m), pad_clearance)
            n_pieces = max(2, min(30, math.ceil(eff_horiz / (PIPE_LENGTH_M * cos_p))))
            horiz_total = n_pieces * PIPE_LENGTH_M * cos_p
            out_lx = in_lx + dir_x * horiz_total
            out_ly = in_ly + dir_y * horiz_total
            in_wx, in_wz = _to_world(in_lx, in_ly)
            out_wx, out_wz = _to_world(out_lx, out_ly)
            pieces_meta = []
            for k in range(n_pieces):
                s_k = (k + 0.5) * PIPE_LENGTH_M
                h_k = s_k * cos_p
                w_kx, w_kz = _to_world(in_lx + dir_x * h_k, in_ly + dir_y * h_k)
                pieces_meta.append({
                    "x": w_kx,
                    "z": w_kz,
                    "dy": s_k * sin_p,
                    "yaw": pipe_yaw,
                    "pitch": pitch,
                })
            outfall = None
            if drain_outfall_pit:
                oc_off = 0.5 * float(drain_outfall_size_m) - 0.8
                oc_lx = out_lx + dir_x * oc_off
                oc_ly = out_ly + dir_y * oc_off
                oc_wx, oc_wz = _to_world(oc_lx, oc_ly)
                outfall = {
                    "wx": oc_wx,
                    "wz": oc_wz,
                    "size_m": float(drain_outfall_size_m),
                    "blend_m": outfall_blend,
                    "box": {
                        "cx": (oc_wx + half) / cell_m,
                        "cz": (oc_wz + half) / cell_m,
                        "hw": (0.5 * float(drain_outfall_size_m)) / cell_m,
                        "hh": (0.5 * float(drain_outfall_size_m)) / cell_m,
                        "angle": -yaw,
                    },
                }
            drain_runs.append({
                "direction": dkey,
                "pit_name": p_name,
                "material": drain_pipe_material,
                "inlet_wx": in_wx,
                "inlet_wz": in_wz,
                "outlet_wx": out_wx,
                "outlet_wz": out_wz,
                "pipe_yaw": pipe_yaw,
                "pitch": pitch,
                "n_pieces": n_pieces,
                "total_len_m": n_pieces * PIPE_LENGTH_M,
                "end_dy": n_pieces * PIPE_LENGTH_M * sin_p,
                "pieces": pieces_meta,
                "outfall": outfall,
            })

    return {
        "pad_box": pad_box,
        "off_lx": off_lx,
        "off_ly": off_ly,
        "lx_min": lx_min,
        "lx_max": lx_max,
        "ly_min": ly_min,
        "ly_max": ly_max,
        "eff_base_l": eff_base_l,
        "eff_base_r": eff_base_r,
        "bay": bay,
        "pit": pit,
        "pits": pits,
        "pit_layout": eff_pit_layout,
        "drain_runs": drain_runs,
    }


def _wash_plant_pad_box(
    x: float,
    z: float,
    yaw: float,
    use_deployed: bool,
    pad_front_m: float,
    pad_rear_m: float,
    pad_left_m: float,
    pad_right_m: float,
    terrain_ctx: dict,
    entity_type: str = "wash_plant",
    plant_kind: str = "tw2x",
) -> dict:
    """Compute rotated grid-space pad box covering a wash plant or trommel plus adjustable margins on all 4 sides."""
    return _wash_plant_layout(
        x, z, yaw, use_deployed, pad_front_m, pad_rear_m, pad_left_m, pad_right_m,
        terrain_ctx, entity_type=entity_type, plant_kind=plant_kind,
    )["pad_box"]


def _build_wash_plant_record(
    existing_wps: list,
    x: float,
    y: float,
    z: float,
    yaw: float,
    deployed: bool,
    plant_kind: str = "tw2x",
) -> dict:
    """Build a new wash_plants record preserving exact MsgPack scalar types from existing saves."""
    max_low = 0x0065
    for wp in existing_wps:
        if not isinstance(wp, dict):
            continue
        sid = int(wp.get("stable_id") or 0)
        if (sid >> 16) == 0x57415348:
            max_low = max(max_low, sid & 0xFFFF)
    new_sid = WASH_PLANT_STABLE_ID_PREFIX | (max_low + 1)

    eff_kind = str(plant_kind or "tw2x").strip() or "tw2x"
    rec: dict = {}
    template = None
    for wp in existing_wps:
        if isinstance(wp, dict) and str(wp.get("kind") or "tw2x") == eff_kind:
            template = wp
            break
    if template is None and existing_wps and isinstance(existing_wps[0], dict):
        template = existing_wps[0]
    if template is not None:
        rec = copy.deepcopy(template)

    defaults: dict = {
        "schema": 1,
        "kind": eff_kind,
        "stable_id": new_sid,
        "position": [F32(x), F32(y), F32(z)],
        "yaw": F32(yaw),
        "pitch": F32(0.0),
        "roll": F32(0.0),
        "powered": False,
        "self_contained_utilities": False,
        "drag_speed_mps": F32(0.0),
        "delivered_water_m3s": F32(0.0),
        "delivered_power_kw": F32(0.0),
        "delivered": True,
        "relocated": True,
        "transport_levelled": False,
        "mode": "set-up" if deployed else "stowed",
        "setup_progress": F32(1.0 if deployed else 0.0),
        "hopper_bank_volume_m3": F32(0.0),
        "hopper_material_id": 1,
        "hopper_moisture": F32(0.38),
        "hopper_pay_bank_volume_m3": F32(0.0),
        "hopper_pay_grade_volume": F32(0.0),
        "drive": F32(0.0),
        "drive_turns": 0.0,
        "shaker_phase": F32(0.0),
        "belt_travel_m": F32(0.0),
        "water_travel_m": F32(0.0),
        "material_cycle": F32(0.0),
        "material_flow_age_seconds": F32(0.0),
        "visible_hopper_seconds": F32(0.0),
        "material_in_process_seconds": F32(0.0),
        "operating_seconds": 0.0,
        "washed_bank_volume_m3": F32(0.0),
        "stacked_bank_volume_m3": F32(0.0),
        "pending_tailings_m3": F32(0.0),
        "pending_tailings_seconds": F32(0.0),
        "discharge_paused": False,
        "recovered_gold_grams": F32(0.0),
        "water_used_m3": F32(0.0),
        "sluice_gold_grams": F32(0.0),
        "sluice_bank_volume_m3": F32(0.0),
        "sluice_pay_bank_volume_m3": F32(0.0),
        "sluice_pay_grade_volume": F32(0.0),
        "tailings_in_transit": [],
        "screening_rock_count": 0,
        "screening_rock_volume_m3": F32(0.0),
        "next_rock_discharge_at": 0.0,
        "rock_screening_recovery_version": 1,
    }
    rec.update(defaults)
    return rec


def _build_trommel_record(
    existing_trommels: list,
    x: float,
    y: float,
    z: float,
    yaw: float,
) -> dict:
    """Clone an existing mobile_trommels record at a new pose with reset production counters."""
    template = next((t for t in existing_trommels if isinstance(t, dict)), None)
    if template is None:
        raise ValueError(
            "Cannot spawn a new Mobile Trommel because this save has no existing trommel to clone its schema from. "
            "Buy 1 Mobile Trommel in-game first, or choose Shaker Wash Plant (TW2X)."
        )
    rec = copy.deepcopy(template)
    max_sid = max((int(t.get("stable_id") or 0) for t in existing_trommels if isinstance(t, dict)), default=0)
    if "stable_id" in rec:
        rec["stable_id"] = max_sid + 1
    for pk in ("translation", "position"):
        if isinstance(rec.get(pk), list) and len(rec[pk]) >= 3:
            _set_pos3_like(rec[pk], x, y, z)
    if "heading" in rec and rec["heading"] is not None:
        rec["heading"] = like(rec["heading"], yaw)
    if "yaw" in rec and rec["yaw"] is not None:
        rec["yaw"] = like(rec["yaw"], yaw)
    _set_yaw_quat_like(rec.get("quaternion_xyzw"), yaw)
    for z_key in ("bodyPitchRadians", "bodyRollRadians", "pitch", "roll"):
        if z_key in rec and rec[z_key] is not None:
            rec[z_key] = like(rec[z_key], 0.0)
    for v_key in ("velocity", "angular_velocity"):
        _zero_vec3_like(rec.get(v_key))
    for g_key in ("recovered_gold_grams", "gold_grams", "washed_bank_volume_m3", "stacked_bank_volume_m3"):
        if g_key in rec and isinstance(rec[g_key], (int, float)) and not isinstance(rec[g_key], bool):
            rec[g_key] = like(rec[g_key], 0.0)
    for b_key in ("powered", "master_switch_on"):
        if b_key in rec and isinstance(rec[b_key], bool):
            rec[b_key] = False
    return rec


def add_wash_plant_in_save(
    source_save: Path,
    target_save: Path,
    x: float,
    z: float,
    yaw: float,
    terrain_ctx: dict,
    deployed: bool = False,
    fix_ground: bool = True,
    pad_use_deployed_footprint: bool = True,
    pad_front_m: float = 4.0,
    pad_rear_m: float = 4.0,
    pad_left_m: float = 4.0,
    pad_right_m: float = 4.0,
    edge_blend_m: float = 4.0,
    pad_height_mode: str = "level_avg",
    target_height_m: float | None = None,
    material_id: int | None = 4,
    firm_pad: bool = True,
    clear_buried_layers: bool = False,
    dry_around_pad: bool = True,
    hopper_ground_level: bool = False,
    hopper_drop_m: float = 3.0,
    water_pit: bool = False,
    pit_layout: str = "split",
    pit_depth_m: float = 2.0,
    pit_width_m: float = 12.0,
    pit_length_m: float = 6.0,
    drain_pipes: bool = False,
    drain_pipe_material: str = "concrete",
    drain_direction: str = "both",
    drain_length_m: float = 14.4,
    drain_slope_pct: float = 2.5,
    drain_outfall_pit: bool = True,
    drain_outfall_size_m: float = 6.0,
    action: str = "add",
    entity_type: str = "wash_plant",
    plant_kind: str = "tw2x",
    existing_raw_idx: int | None = None,
    existing_stable_id: int | str | None = None,
    run_backup_fn=None,
    check_game: bool = True,
) -> dict:
    """Add or relocate/deploy a wash plant or mobile trommel with leveled pad, hopper bay, single/split catch pits, water drying, and gravity-validated drain pipes."""
    if check_game and is_game_running():
        raise RuntimeError("Groundwork Simulator is running. Quit the game before editing wash plants.")

    eff_action = str(action or "add").strip().lower()
    if eff_action not in ("add", "relocate"):
        raise ValueError(f"Invalid wash plant action: {action!r} (expected 'add' or 'relocate').")
    eff_entity = str(entity_type or "wash_plant").strip().lower()
    if eff_entity not in ("wash_plant", "trommel"):
        raise ValueError(f"Invalid entity_type: {entity_type!r} (expected 'wash_plant' or 'trommel').")
    eff_kind = str(plant_kind or ("mobile-trommel" if eff_entity == "trommel" else "tw2x")).strip()
    target_sid = _parse_stable_id(existing_stable_id)

    eff_pit_layout = str(pit_layout or "split").strip().lower()
    if eff_pit_layout not in ("single", "split"):
        raise ValueError(f"pit_layout must be 'single' or 'split' (got {pit_layout!r}).")

    eff_hopper_drop = float(hopper_drop_m)
    if not math.isfinite(eff_hopper_drop) or eff_hopper_drop < 1.0 or eff_hopper_drop > 5.0:
        raise ValueError(f"hopper_drop_m must be between 1.0 and 5.0 m (got {hopper_drop_m!r}).")
    eff_pit_depth = float(pit_depth_m)
    if not math.isfinite(eff_pit_depth) or eff_pit_depth < 1.2 or eff_pit_depth > 4.5:
        raise ValueError(f"pit_depth_m must be between 1.2 and 4.5 m (got {pit_depth_m!r}).")
    eff_pit_width = float(pit_width_m)
    if not math.isfinite(eff_pit_width) or eff_pit_width < 3.0 or eff_pit_width > 24.0:
        raise ValueError(f"pit_width_m must be between 3.0 and 24.0 m (got {pit_width_m!r}).")
    eff_pit_length = float(pit_length_m)
    if not math.isfinite(eff_pit_length) or eff_pit_length < 3.0 or eff_pit_length > 20.0:
        raise ValueError(f"pit_length_m must be between 3.0 and 20.0 m (got {pit_length_m!r}).")
    eff_drain_mat = str(drain_pipe_material or "concrete").strip().lower()
    if eff_drain_mat not in PIPE_MATERIALS:
        raise ValueError(f"drain_pipe_material must be one of {PIPE_MATERIALS} (got {drain_pipe_material!r}).")
    eff_drain_dir = str(drain_direction or "right").strip().lower()
    if eff_drain_dir not in ("right", "left", "both", "rear"):
        raise ValueError(f"drain_direction must be right, left, both, or rear (got {drain_direction!r}).")
    eff_drain_len = float(drain_length_m)
    if not math.isfinite(eff_drain_len) or eff_drain_len < 4.8 or eff_drain_len > 60.0:
        raise ValueError(f"drain_length_m must be between 4.8 and 60.0 m (got {drain_length_m!r}).")
    eff_drain_slope = float(drain_slope_pct)
    if not math.isfinite(eff_drain_slope) or eff_drain_slope < 0.0 or eff_drain_slope > 15.0:
        raise ValueError(f"drain_slope_pct must be between 0.0 and 15.0% (got {drain_slope_pct!r}).")
    eff_outfall_size = float(drain_outfall_size_m)
    if not math.isfinite(eff_outfall_size) or eff_outfall_size < 4.0 or eff_outfall_size > 16.0:
        raise ValueError(f"drain_outfall_size_m must be between 4.0 and 16.0 m (got {drain_outfall_size_m!r}).")

    source_save = Path(source_save)
    target_save = Path(target_save)
    gw = _gw()
    width = int(terrain_ctx["width"])
    cell_m = float(terrain_ctx.get("cell_m", 1.0))
    row_major_z = bool(terrain_ctx["row_major_z"])
    half = float(terrain_ctx["size_m"]) * 0.5

    px = max(-half, min(half, float(x)))
    pz = max(-half, min(half, float(z)))
    pyaw = _norm_angle_rad(float(yaw))
    if not all(math.isfinite(v) for v in (px, pz, pyaw)):
        raise ValueError("Wash plant coordinates and yaw must be finite numbers.")

    eff_mode = str(pad_height_mode or "level_avg")
    if eff_mode not in ("level_avg", "level_high", "level_center", "custom"):
        raise ValueError(f"Invalid pad_height_mode: {pad_height_mode!r}")
    if eff_mode == "custom":
        if target_height_m is None or not math.isfinite(float(target_height_m)):
            raise ValueError("custom pad_height_mode requires a finite target_height_m.")

    eff_blend = float(edge_blend_m)
    if not math.isfinite(eff_blend):
        raise ValueError(f"Non-finite edge_blend_m: {edge_blend_m!r}")
    eff_blend = max(0.0, min(15.0, eff_blend))

    mat_val: int | None = None
    if material_id is not None and int(material_id) >= 0:
        mat_val = _validate_material_id(material_id)

    for lbl, mv in (
        ("pad_front_m", pad_front_m),
        ("pad_rear_m", pad_rear_m),
        ("pad_left_m", pad_left_m),
        ("pad_right_m", pad_right_m),
    ):
        fv = float(mv)
        if not math.isfinite(fv) or fv < 0.0 or fv > 40.0:
            raise ValueError(f"{lbl} must be between 0 and 40 m (got {mv!r}).")

    backup_info = run_backup_fn() if run_backup_fn else {"ok": True, "skipped": True}
    target_save.parent.mkdir(parents=True, exist_ok=True)
    staging_tmp = target_save.with_name(target_save.name + ".wp.tmp")

    edited_cells = 0
    blended_cells = 0
    fine_tiles_updated = 0
    cleared_buried_cells = 0
    drained_water_cells = 0
    drained_water_m3 = 0.0
    pad_y = 0.0
    plant_y = 0.0
    pit_y: float | None = None
    sump_floor_y: float | None = None
    added_pipe_sids: list[int] = []
    added_marking_count = 0
    surface_local_fn = None
    sump_specs: list[dict] = []
    feasible_runs: list[dict] = []
    skipped_drains: list[dict] = []

    wd_vals = _load_water_depth_grid(source_save, terrain_ctx) if (fix_ground and (water_pit or drain_pipes or dry_around_pad)) else None
    local_lake_y = _detect_local_lake_level(source_save, wd_vals, terrain_ctx, px, pz) if (fix_ground and water_pit) else None

    try:
        layout = None
        f32_edits: dict[str, float] = {}
        turf_val: int | None = None
        if fix_ground:
            layout = _wash_plant_layout(
                px, pz, pyaw,
                bool(deployed or pad_use_deployed_footprint),
                float(pad_front_m), float(pad_rear_m),
                float(pad_left_m), float(pad_right_m),
                terrain_ctx,
                entity_type=eff_entity,
                plant_kind=eff_kind,
                hopper_ground_level=bool(hopper_ground_level),
                hopper_drop_m=eff_hopper_drop,
                water_pit=bool(water_pit),
                pit_layout=eff_pit_layout,
                pit_depth_m=eff_pit_depth,
                pit_width_m=eff_pit_width,
                pit_length_m=eff_pit_length,
                drain_pipes=bool(drain_pipes),
                drain_pipe_material=eff_drain_mat,
                drain_direction=eff_drain_dir,
                drain_length_m=eff_drain_len,
                drain_slope_pct=eff_drain_slope,
                drain_outfall_pit=bool(drain_outfall_pit),
                drain_outfall_size_m=eff_outfall_size,
            )
            pad_box = layout["pad_box"]
            off_lx = float(layout["off_lx"])
            off_ly = float(layout["off_ly"])
            bay_cfg = layout["bay"]
            pits_cfg = layout["pits"]
            if firm_pad:
                f32_edits = {
                    "compaction": 1.0,
                    "loose_depth": 0.0,
                    "moisture": 0.15,
                    "mud_plus_depth_remaining": 0.0,
                    "rut_depth": 0.0,
                    "fracture": 0.0,
                    "cut_face_strength": 1.0,
                }
                turf_val = 0

            ca_p = math.cos(float(pad_box["angle"]))
            sa_p = math.sin(float(pad_box["angle"]))
            bcx, bcz = float(pad_box["cx"]), float(pad_box["cz"])
            bhw, bhh = float(pad_box["hw"]), float(pad_box["hh"])

            def _prepare_pad_grade(
                t_raw: bytes,
                h_off: int,
                fine_ctx: dict | None,
                box_cells: list[tuple[int, int, int]],
            ) -> tuple:
                if eff_mode == "custom":
                    th = float(target_height_m)  # type: ignore[arg-type]
                elif eff_mode == "level_center":
                    th = _sample_point_height(
                        t_raw, h_off, width, row_major_z,
                        (px + half) / cell_m, (pz + half) / cell_m, 1.5,
                    )
                else:
                    coarse_h = [
                        struct.unpack_from(">f", t_raw, h_off + src * 5 + 1)[0]
                        for src, _, _ in box_cells
                    ]
                    fine_h: list[float] = []
                    if fine_ctx is not None:
                        tile_entries_map = fine_ctx.get("tile_entries")
                        if tile_entries_map is not None:
                            for coord, tile in fine_ctx["decoded_tiles"].items():
                                h_arr = tile["arrays"][1]
                                for vidx, s_w, _ in tile_entries_map.get(coord, ()):
                                    if s_w >= 1.0 - 1e-6:
                                        fine_h.append(float(h_arr[vidx]))
                        else:
                            tile_cells = int(fine_ctx["tile_cells"])
                            stride = tile_cells + 1
                            fine_cell_size = float(fine_ctx["fine_cell_size"])
                            tile_size = float(fine_ctx["tile_size"])
                            for coord, tile in fine_ctx["decoded_tiles"].items():
                                tx, tz = coord
                                ox, oz = tx * tile_size, tz * tile_size
                                h_arr = tile["arrays"][1]
                                for vidx in fine_ctx["tile_vidxs"].get(coord, ()):
                                    lz_i, lx_i = divmod(vidx, stride)
                                    gx_f = (ox + lx_i * fine_cell_size) / cell_m
                                    gz_f = (oz + lz_i * fine_cell_size) / cell_m
                                    dx, dz = gx_f - bcx, gz_f - bcz
                                    lx = dx * ca_p + dz * sa_p
                                    lz = -dx * sa_p + dz * ca_p
                                    if eff_blend <= 0.0 or _smoothstep_weight(lx, lz, bhw, bhh, cell_m, eff_blend) == 1.0:
                                        fine_h.append(float(h_arr[vidx]))
                    all_h = [v for v in (coarse_h + fine_h) if math.isfinite(v)]
                    if not all_h:
                        raise ValueError("No finite terrain heights found under wash plant pad.")
                    th = max(all_h) if eff_mode == "level_high" else (sum(all_h) / len(all_h))

                py_val = (th - bay_cfg["drop_m"]) if bay_cfg is not None else th
                if pits_cfg:
                    raw_pit_y = py_val - eff_pit_depth
                    if local_lake_y is not None and (py_val - 0.60) >= (local_lake_y + 0.15):
                        pity_val = max(raw_pit_y, local_lake_y + 0.15)
                    else:
                        pity_val = raw_pit_y
                else:
                    pity_val = None

                run_45_actual = max(1.0, min(2.5, th - pity_val)) if (pity_val is not None) else 1.5

                def _pit_eff_bounds(p_obj: dict) -> tuple[float, float, float]:
                    if p_obj.get("flare_45"):
                        lip_base = float(p_obj["flare_lip_base_y"])
                        return (lip_base - run_45_actual, run_45_actual, 0.5 * (float(p_obj["y0"]) + (lip_base - run_45_actual)))
                    return (float(p_obj["y1"]), float(p_obj["wall_f"]), float(p_obj["sump_cy"]))

                def _surface_local_fn(plx: float, ply: float) -> float:
                    h = th
                    if bay_cfg is not None:
                        s_bay = (
                            _smoothstep_1d_rect(plx, bay_cfg["x0"], bay_cfg["x1"], bay_cfg["wall_side"], bay_cfg["wall_side"])
                            * _smoothstep_1d_rect(ply, bay_cfg["y0"], bay_cfg["y1"], bay_cfg["wall_rear"], bay_cfg["wall_front"])
                        )
                        h -= bay_cfg["drop_m"] * s_bay
                    if pits_cfg and pity_val is not None:
                        h_base = h
                        h_min = h_base
                        for p_obj in pits_cfg:
                            if p_obj.get("flare_45"):
                                lip_y = min(
                                    float(p_obj["flare_lip_cap_y"]),
                                    float(p_obj["flare_lip_base_y"]) + max(0.0, abs(plx) - float(p_obj["flare_x_flat"])),
                                )
                                eff_y1 = lip_y - run_45_actual
                                eff_wall_f = run_45_actual
                                eff_sump_cy = 0.5 * (float(p_obj["y0"]) + (float(p_obj["flare_lip_base_y"]) - run_45_actual))
                            else:
                                eff_y1 = float(p_obj["y1"])
                                eff_wall_f = float(p_obj["wall_f"])
                                eff_sump_cy = float(p_obj["sump_cy"])
                            sp_val = (
                                _smoothstep_1d_rect(plx, p_obj["x0"], p_obj["x1"], p_obj["wall_l"], p_obj["wall_r"])
                                * _smoothstep_1d_rect(ply, p_obj["y0"], eff_y1, p_obj["wall_b"], eff_wall_f)
                            )
                            if sp_val > 0.0:
                                d_sump = math.hypot(plx - float(p_obj["sump_cx"]), ply - eff_sump_cy)
                                r_pool = max(1.0, math.hypot(0.5 * float(p_obj["x1"] - p_obj["x0"]), 0.5 * max(0.5, eff_y1 - float(p_obj["y0"]))))
                                dish_t = max(0.0, min(1.0, 1.0 - d_sump / r_pool))
                                r_in = float(p_obj["sump_r_inner"])
                                r_out = float(p_obj["sump_r_outer"])
                                if d_sump <= r_in:
                                    s_sump = 1.0
                                elif d_sump >= r_out:
                                    s_sump = 0.0
                                else:
                                    u = (r_out - d_sump) / max(1e-6, r_out - r_in)
                                    s_sump = u * u * (3.0 - 2.0 * u)
                                h_pool = pity_val - float(p_obj["dish_extra_m"]) * dish_t - float(p_obj["sump_extra_m"]) * s_sump
                                h_cand = h_base + (h_pool - h_base) * sp_val
                                if h_cand < h_min:
                                    h_min = h_cand
                        h = h_min
                    return h

                def _height_fn(lx: float, lz: float) -> float:
                    if bay_cfg is None and not pits_cfg:
                        return th
                    return _surface_local_fn(lx * cell_m + off_lx, lz * cell_m + off_ly)

                sump_meta = []
                if pits_cfg and pity_val is not None:
                    for p_obj in pits_cfg:
                        eff_y1_m, _, eff_scy = _pit_eff_bounds(p_obj)
                        top_y = float(p_obj["flare_lip_cap_y"]) if p_obj.get("flare_45") else (float(p_obj["y1"]) + float(p_obj["wall_f"]))
                        sump_meta.append({
                            "x0": float(p_obj["x0"]),
                            "x1": float(p_obj["x1"]),
                            "y0": float(p_obj["y0"]),
                            "top_y": top_y,
                            "eff_y1": eff_y1_m,
                            "cx": float(p_obj["sump_cx"]),
                            "cy": eff_scy,
                            "paint_r": float(p_obj["sump_paint_r"]),
                            "sump_floor_y": pity_val - float(p_obj["dish_extra_m"]) - float(p_obj["sump_extra_m"]),
                        })

                return _height_fn, {
                    "target_height": th,
                    "plant_y": py_val,
                    "pit_y": pity_val,
                    "surface_local_fn": _surface_local_fn,
                    "sump_meta": sump_meta,
                }

            core = _apply_graded_soil_edit(
                source_save=source_save,
                target_save=staging_tmp,
                box=pad_box,
                terrain_ctx=terrain_ctx,
                f32_edits=f32_edits,
                turf_val=turf_val,
                mat_val=mat_val,
                clear_buried_layers=bool(clear_buried_layers),
                do_grade=True,
                eff_blend=eff_blend,
                prepare_grade_fn=_prepare_pad_grade,
                run_backup_fn=None,
                check_game=False,
                firm_skirt=bool(firm_pad),
            )
            edited_cells = int(core["edited_cells"])
            blended_cells = int(core["blended_cells"])
            fine_tiles_updated = int(core["fine_tiles_updated"])
            cleared_buried_cells = int(core["cleared_buried_cells"])
            if core["mode"] != "noop":
                pad_y = float(core["grade_meta"]["target_height"])
                plant_y = float(core["grade_meta"]["plant_y"])
                pit_y = core["grade_meta"]["pit_y"]
                surface_local_fn = core["grade_meta"].get("surface_local_fn")
                sump_specs = core["grade_meta"].get("sump_meta") or []
                if sump_specs:
                    sump_floor_y = min(float(sm["sump_floor_y"]) for sm in sump_specs)
            else:
                shutil.copyfile(source_save, staging_tmp)
                pad_y = float(target_height_m) if eff_mode == "custom" else float(terrain_ctx["heights"][0])
                plant_y = (pad_y - eff_hopper_drop) if bay_cfg is not None else pad_y
                if pits_cfg:
                    raw_pit_y = plant_y - eff_pit_depth
                    if local_lake_y is not None and (plant_y - 0.60) >= (local_lake_y + 0.15):
                        pit_y = max(raw_pit_y, local_lake_y + 0.15)
                    else:
                        pit_y = raw_pit_y
                else:
                    pit_y = None

            # Validate every drain pipe run against lake level, driveable pad cover, and outlet ground elevation
            if water_pit and drain_pipes and pit_y is not None and layout["drain_runs"]:
                r_pipe = 0.40
                min_cover = 0.35
                lake_freeboard = 0.15
                with open(staging_tmp, "rb") as sf:
                    s_man, _, _, _, _ = gw.read_latest_commit(sf)
                    s_fine = s_man.get("fine")
                    s_fine_idx = (
                        {(int(t[0]), int(t[1])): i for i, t in enumerate(s_fine["tiles"]) if len(t) >= 4}
                        if isinstance(s_fine, dict) and isinstance(s_fine.get("tiles"), list)
                        else None
                    )
                    s_gwb_h = None
                    if s_man.get("_is_v6") and s_fine_idx:
                        base_id = str((s_man.get("binary") or {}).get("base", {}).get("id") or "")
                        if base_id:
                            with gw.V6BaselineStore(staging_tmp, base_id) as bstore:
                                if "terrain.heights" in bstore.planes:
                                    s_gwb_h = gw.read_v6_baseline_plane(s_man, bstore, "terrain.heights")
                    s_cache: dict = {}
                    for dr in layout["drain_runs"]:
                        label = f"{dr['pit_name']}/{dr['direction']}"
                        outfall_water_y = _query_water_surface(
                            wd_vals, terrain_ctx.get("heights") or [], terrain_ctx,
                            float(dr["outlet_wx"]), float(dr["outlet_wz"]), 10.0, mode="max",
                        )
                        w_cands = [v for v in (local_lake_y, outfall_water_y) if v is not None]
                        eff_water_y = max(w_cands) if w_cands else None
                        pipe_drop = max(0.0, -float(dr["end_dy"]))
                        inlet_y_max = min(pad_y - (r_pipe + min_cover), plant_y - 0.15)
                        inlet_y_min = pit_y + r_pipe
                        if eff_water_y is not None:
                            inlet_y_min = max(inlet_y_min, eff_water_y + lake_freeboard + r_pipe + pipe_drop)
                        if inlet_y_min > inlet_y_max:
                            req_pad = (
                                (eff_water_y + lake_freeboard + 2.0 * r_pipe + min_cover + pipe_drop)
                                if eff_water_y is not None
                                else (pit_y + 2.0 * r_pipe + min_cover)
                            )
                            reason = (
                                f"Cannot keep pipe above water ({eff_water_y:.2f} m) and driveable under pad "
                                f"({pad_y:.2f} m); raise pad to >= {req_pad:.2f} m"
                                if eff_water_y is not None
                                else f"Insufficient vertical clearance under pad ({pad_y:.2f} m) for driveable cover; raise pad to >= {req_pad:.2f} m"
                            )
                            skipped_drains.append({"direction": dr["direction"], "pit": dr["pit_name"], "label": label, "reason": reason})
                            continue
                        inlet_y = inlet_y_min
                        outlet_y = inlet_y - pipe_drop
                        outlet_bottom = outlet_y - r_pipe
                        ground_at_outlet = _sample_ground_y(
                            sf, s_man, terrain_ctx, float(dr["outlet_wx"]), float(dr["outlet_wz"]), gw, s_cache, s_fine_idx, gwb_heights=s_gwb_h
                        )
                        if not drain_outfall_pit:
                            if ground_at_outlet > outlet_bottom + 0.05:
                                skipped_drains.append({
                                    "direction": dr["direction"],
                                    "pit": dr["pit_name"],
                                    "label": label,
                                    "reason": f"Outlet ({outlet_bottom:.2f} m) would be below ground ({ground_at_outlet:.2f} m); enable outfall pit or shorten run",
                                })
                                continue
                            dr["inlet_y"] = inlet_y
                            dr["outlet_y"] = outlet_y
                            dr["need_outfall_excavation"] = False
                            feasible_runs.append(dr)
                        else:
                            of = dr.get("outfall")
                            y_outfall = outlet_y - 0.80
                            if eff_water_y is not None:
                                y_outfall = max(y_outfall, eff_water_y + 0.05)
                            if y_outfall > outlet_bottom - 0.08:
                                skipped_drains.append({
                                    "direction": dr["direction"],
                                    "pit": dr["pit_name"],
                                    "label": label,
                                    "reason": f"Outfall pit cannot drain above water level ({eff_water_y:.2f} m)",
                                })
                                continue
                            ground_at_of = (
                                _sample_ground_y(
                                    sf, s_man, terrain_ctx, float(of["wx"]), float(of["wz"]), gw, s_cache, s_fine_idx, gwb_heights=s_gwb_h
                                )
                                if of is not None
                                else ground_at_outlet
                            )
                            need_exc = max(ground_at_outlet, ground_at_of) > (outlet_bottom - 0.05)
                            dr["inlet_y"] = inlet_y
                            dr["outlet_y"] = outlet_y
                            dr["y_outfall"] = y_outfall
                            dr["need_outfall_excavation"] = need_exc
                            feasible_runs.append(dr)

            # Pass 2: Excavate outfall settling pit(s) for feasible runs that require daylighting
            excavated_outfall_boxes: list[dict] = []
            for dr in feasible_runs:
                of = dr.get("outfall")
                if of is None or not dr.get("need_outfall_excavation"):
                    continue
                y_outfall = float(dr["y_outfall"])
                of_core = _apply_graded_soil_edit(
                    source_save=staging_tmp,
                    target_save=staging_tmp,
                    box=of["box"],
                    terrain_ctx=terrain_ctx,
                    f32_edits=f32_edits,
                    turf_val=turf_val,
                    mat_val=None,
                    clear_buried_layers=bool(clear_buried_layers),
                    do_grade=True,
                    eff_blend=float(of["blend_m"]),
                    height_fn=lambda _lx, _lz, _yo=y_outfall: _yo,
                    run_backup_fn=None,
                    check_game=False,
                    firm_skirt=bool(firm_pad),
                )
                edited_cells += int(of_core["edited_cells"])
                blended_cells += int(of_core["blended_cells"])
                fine_tiles_updated += int(of_core["fine_tiles_updated"])
                cleared_buried_cells += int(of_core["cleared_buried_cells"])
                excavated_outfall_boxes.append({
                    **of["box"],
                    "hw": float(of["box"]["hw"]) + (float(of["blend_m"]) + 3.0) / cell_m,
                    "hh": float(of["box"]["hh"]) + (float(of["blend_m"]) + 3.0) / cell_m,
                })

            # Pass 2.5: Dry all residual water around the pad (plus blend skirt + 8m margin) and excavated outfalls
            if dry_around_pad:
                dry_margin_g = (eff_blend + 8.0) / cell_m
                dry_boxes = [{
                    **pad_box,
                    "hw": float(pad_box["hw"]) + dry_margin_g,
                    "hh": float(pad_box["hh"]) + dry_margin_g,
                }] + excavated_outfall_boxes
                for dbox in dry_boxes:
                    dres = drain_water_in_box(
                        staging_tmp, staging_tmp, dbox, terrain_ctx,
                        run_backup_fn=None, check_game=False,
                    )
                    drained_water_cells += int(dres.get("drained_cells") or 0)
                    drained_water_m3 += float(dres.get("drained_m3") or 0.0)
        else:
            shutil.copyfile(source_save, staging_tmp)
            with open(staging_tmp, "rb") as sf:
                s_man, _, _, _, _ = gw.read_latest_commit(sf)
                s_fine = s_man.get("fine")
                s_fine_idx = (
                    {(int(t[0]), int(t[1])): i for i, t in enumerate(s_fine["tiles"]) if len(t) >= 4}
                    if isinstance(s_fine, dict) and isinstance(s_fine.get("tiles"), list)
                    else None
                )
                s_gwb_h = None
                if s_man.get("_is_v6") and s_fine_idx:
                    base_id = str((s_man.get("binary") or {}).get("base", {}).get("id") or "")
                    if base_id:
                        with gw.V6BaselineStore(staging_tmp, base_id) as bstore:
                            if "terrain.heights" in bstore.planes:
                                s_gwb_h = gw.read_v6_baseline_plane(s_man, bstore, "terrain.heights")
                pad_y = _sample_ground_y(
                    sf, s_man, terrain_ctx, px, pz, gw, {}, s_fine_idx, gwb_heights=s_gwb_h
                )
                plant_y = pad_y

        # Pass 3: add or relocate target wash plant / trommel (plus buried drain pipes if enabled) onto staging_tmp
        with open(staging_tmp, "rb") as wf:
            w_man, _, _, _, w_prev_seq = gw.read_latest_commit(wf)
            w_meta_idx = gw.load_metadata_index(wf, w_man)
            if eff_entity == "wash_plant":
                if "wash_plants" not in w_meta_idx["spans"]:
                    raise ValueError("Save section 'wash_plants' not found.")
                raw_wp = gw.read_section_raw(wf, w_man, w_meta_idx, "wash_plants", verify_hash=True)
                _, wpos = mp_decode(raw_wp, 0)
                wps, _ = mp_decode(raw_wp, wpos)
                if not isinstance(wps, list):
                    wps = []
                if eff_action == "relocate":
                    wp_idx = None
                    if target_sid is not None:
                        for i_wp, cand in enumerate(wps):
                            if isinstance(cand, dict) and int(cand.get("stable_id") or 0) == target_sid:
                                wp_idx = i_wp
                                break
                    if wp_idx is None and existing_raw_idx is not None:
                        ri = int(existing_raw_idx)
                        if 0 <= ri < len(wps) and isinstance(wps[ri], dict):
                            wp_idx = ri
                    if wp_idx is None:
                        raise ValueError(f"Target wash plant not found (idx={existing_raw_idx}, stable_id={existing_stable_id}).")
                    target_rec = wps[wp_idx]
                    _set_pos3_like(target_rec["position"], px, plant_y, pz)
                    target_rec["yaw"] = like(target_rec.get("yaw", F32(0.0)), pyaw)
                    for z_key in ("pitch", "roll"):
                        if z_key in target_rec and target_rec[z_key] is not None:
                            target_rec[z_key] = like(target_rec[z_key], 0.0)
                    target_rec["relocated"] = True
                    target_rec["mode"] = "set-up" if deployed else "stowed"
                    target_rec["setup_progress"] = like(
                        target_rec.get("setup_progress", F32(0.0)), 1.0 if deployed else 0.0
                    )
                    eff_kind = str(target_rec.get("kind") or eff_kind)
                    result_sid = int(target_rec.get("stable_id") or 0)
                    result_mode = str(target_rec["mode"])
                    commit_label = "relocate wash plant"
                else:
                    target_rec = _build_wash_plant_record(
                        wps, px, plant_y, pz, pyaw, bool(deployed), plant_kind=eff_kind
                    )
                    wps.append(target_rec)
                    wp_idx = len(wps) - 1
                    result_sid = int(target_rec["stable_id"])
                    result_mode = str(target_rec["mode"])
                    commit_label = "add wash plant"
                encoded_dirty = {"wash_plants": mp_encode("wash_plants") + mp_encode(wps)}
            else:
                if "mobile_trommels" not in w_meta_idx["spans"]:
                    raise ValueError("Save section 'mobile_trommels' not found.")
                raw_mt = gw.read_section_raw(wf, w_man, w_meta_idx, "mobile_trommels", verify_hash=True)
                _, mpos = mp_decode(raw_mt, 0)
                mt, _ = mp_decode(raw_mt, mpos)
                if not isinstance(mt, dict) or not isinstance(mt.get("trommels"), list):
                    raise ValueError("Save section 'mobile_trommels' has unexpected structure.")
                trommels = mt["trommels"]
                if eff_action == "relocate":
                    wp_idx = None
                    if target_sid is not None:
                        for i_tr, cand in enumerate(trommels):
                            if isinstance(cand, dict) and int(cand.get("stable_id") or 0) == target_sid:
                                wp_idx = i_tr
                                break
                    if wp_idx is None and existing_raw_idx is not None:
                        ri = int(existing_raw_idx)
                        if 0 <= ri < len(trommels) and isinstance(trommels[ri], dict):
                            wp_idx = ri
                    if wp_idx is None:
                        raise ValueError(f"Target mobile trommel not found (idx={existing_raw_idx}, stable_id={existing_stable_id}).")
                    target_rec = trommels[wp_idx]
                    _, tr_pos, _ = _get_item_pos_yaw(target_rec, ("translation", "position"), ("heading", "yaw"))
                    _set_pos3_like(tr_pos, px, plant_y, pz)
                    if "heading" in target_rec and target_rec["heading"] is not None:
                        target_rec["heading"] = like(target_rec["heading"], pyaw)
                    if "yaw" in target_rec and target_rec["yaw"] is not None:
                        target_rec["yaw"] = like(target_rec["yaw"], pyaw)
                    _set_yaw_quat_like(target_rec.get("quaternion_xyzw"), pyaw)
                    for z_key in ("bodyPitchRadians", "bodyRollRadians", "pitch", "roll"):
                        if z_key in target_rec and target_rec[z_key] is not None:
                            target_rec[z_key] = like(target_rec[z_key], 0.0)
                    eff_kind = str(target_rec.get("kind") or eff_kind)
                    result_sid = int(target_rec.get("stable_id") or 0)
                    result_mode = str(target_rec.get("mode") or "relocated")
                    commit_label = "relocate trommel"
                else:
                    target_rec = _build_trommel_record(trommels, px, plant_y, pz, pyaw)
                    trommels.append(target_rec)
                    wp_idx = len(trommels) - 1
                    eff_kind = str(target_rec.get("kind") or eff_kind)
                    result_sid = int(target_rec.get("stable_id") or 0)
                    result_mode = str(target_rec.get("mode") or "stowed")
                    commit_label = "add trommel"
                encoded_dirty = {"mobile_trommels": mp_encode("mobile_trommels") + mp_encode(mt)}

            if fix_ground and water_pit and drain_pipes and feasible_runs:
                if "site_props" not in w_meta_idx["spans"]:
                    raise ValueError("Save section 'site_props' not found.")
                raw_sp = gw.read_section_raw(wf, w_man, w_meta_idx, "site_props", verify_hash=True)
                _, spos = mp_decode(raw_sp, 0)
                sp, _ = mp_decode(raw_sp, spos)
                if not isinstance(sp, dict):
                    raise ValueError("Save section 'site_props' is not a map.")
                pipes_dict = _ensure_pipes_container(sp)
                pieces = pipes_dict["pieces"]
                for dr in feasible_runs:
                    inlet_y = float(dr["inlet_y"])
                    for pm in dr["pieces"]:
                        sid = _alloc_pipe_stable_id(pipes_dict)
                        pieces.append({
                            "stable_id": sid,
                            "kind": "pipe",
                            "position": [F32(pm["x"]), F32(inlet_y + float(pm["dy"])), F32(pm["z"])],
                            "yaw": F32(pm["yaw"]),
                            "pitch": F32(pm["pitch"]),
                            "rigged": False,
                            "carrier": None,
                            "pallet": None,
                            "joints": [None, None, None, None],
                            "material": str(dr["material"]),
                            "age_seconds": 0.0,
                            "removed_plugs": [False, False, False, False],
                            "motion": None,
                            "load": None,
                        })
                        added_pipe_sids.append(sid)
                if added_pipe_sids:
                    _reconcile_pipe_joints(pieces, set(added_pipe_sids), auto_connect=True)
                encoded_dirty["site_props"] = mp_encode("site_props") + mp_encode(sp)

            if fix_ground and water_pit and pits_cfg and pit_y is not None and surface_local_fn is not None and sump_specs and "world_tools" in w_meta_idx["spans"]:
                raw_wt = gw.read_section_raw(wf, w_man, w_meta_idx, "world_tools", verify_hash=True)
                _, wt_pos = mp_decode(raw_wt, 0)
                wt, _ = mp_decode(raw_wt, wt_pos)
                if isinstance(wt, dict):
                    cy_w, sy_w = math.cos(pyaw), math.sin(pyaw)

                    def _wt_to_world(plx_v: float, ply_v: float) -> tuple[float, float]:
                        return (px + plx_v * cy_w + ply_v * sy_w, pz - plx_v * sy_w + ply_v * cy_w)

                    def _wt_to_local(wx_v: float, wz_v: float) -> tuple[float, float]:
                        dx_v, dz_v = wx_v - px, wz_v - pz
                        return (dx_v * cy_w - dz_v * sy_w, dx_v * sy_w + dz_v * cy_w)

                    existing_marks = wt.get("markings")
                    if not isinstance(existing_marks, list):
                        existing_marks = []
                    # Remove only stale spray marks sitting inside the newly carved pool footprints.
                    kept_marks = []
                    max_mark_sid = 0
                    for mk in existing_marks:
                        if isinstance(mk, dict):
                            try:
                                max_mark_sid = max(max_mark_sid, int(mk.get("stable_id") or 0))
                            except (TypeError, ValueError):
                                pass
                            mpos = mk.get("position")
                            if isinstance(mpos, (list, tuple)) and len(mpos) >= 3:
                                mplx, mply = _wt_to_local(float(mpos[0]), float(mpos[2]))
                                in_pool = any(
                                    (sm["x0"] - 0.5) <= mplx <= (sm["x1"] + 0.5)
                                    and (sm["y0"] - 0.5) <= mply <= (sm["top_y"] + 0.5)
                                    for sm in sump_specs
                                )
                                if in_pool:
                                    continue
                        kept_marks.append(mk)

                    next_sid = max(int(wt.get("next_stable_id") or 1), max_mark_sid + 1)
                    n_ring = 28
                    eps = 0.15
                    for sm in sump_specs:
                        paint_r = float(sm["paint_r"])
                        scx, scy = float(sm["cx"]), float(sm["cy"])
                        for ki in range(n_ring):
                            theta = (2.0 * math.pi * ki) / n_ring
                            mplx = scx + paint_r * math.cos(theta)
                            mply = scy + paint_r * math.sin(theta)
                            wx, wz = _wt_to_world(mplx, mply)
                            wy = float(surface_local_fn(mplx, mply))
                            # Central-difference world-space unit surface normal
                            lx_px, ly_px = _wt_to_local(wx + eps, wz)
                            lx_mx, ly_mx = _wt_to_local(wx - eps, wz)
                            lx_pz, ly_pz = _wt_to_local(wx, wz + eps)
                            lx_mz, ly_mz = _wt_to_local(wx, wz - eps)
                            dhdx = (float(surface_local_fn(lx_px, ly_px)) - float(surface_local_fn(lx_mx, ly_mx))) / (2.0 * eps)
                            dhdz = (float(surface_local_fn(lx_pz, ly_pz)) - float(surface_local_fn(lx_mz, ly_mz))) / (2.0 * eps)
                            nx_u, ny_u, nz_u = -dhdx, 1.0, -dhdz
                            nlen = math.sqrt(nx_u * nx_u + ny_u * ny_u + nz_u * nz_u) or 1.0
                            nx_u, ny_u, nz_u = nx_u / nlen, ny_u / nlen, nz_u / nlen
                            kept_marks.append({
                                "stable_id": next_sid,
                                "position": [F32(wx), F32(wy), F32(wz)],
                                "radius_m": F32(0.28),
                                "angle": F32(theta + math.pi * 0.5),
                                "size": F32(1.0),
                                "surface_y": F32(wy),
                                "surface_normal": [F32(nx_u), F32(ny_u), F32(nz_u)],
                                "rock_surface": False,
                                "rock_stable_id": None,
                                "rock_local_position": [F32(0.0), F32(0.0), F32(0.0)],
                                "rock_local_normal": [F32(0.0), F32(1.0), F32(0.0)],
                            })
                            next_sid += 1
                            added_marking_count += 1

                    wt["markings"] = kept_marks
                    wt["next_stable_id"] = next_sid
                    wt["revision"] = int(wt.get("revision") or 0) + 1
                    encoded_dirty["world_tools"] = mp_encode("world_tools") + mp_encode(wt)

        new_seq, _ = _commit_dirty_sections(
            staging_tmp, staging_tmp, w_man, w_meta_idx, w_prev_seq,
            encoded_dirty, run_backup_fn=None, label=commit_label,
        )
        os.replace(staging_tmp, target_save)
    except Exception:
        if staging_tmp.exists():
            staging_tmp.unlink(missing_ok=True)
        raise

    return {
        "ok": True,
        "action": eff_action,
        "entity_type": eff_entity,
        "plant_kind": eff_kind,
        "stable_id": result_sid,
        "wash_plant_idx": wp_idx,
        "position": [round(px, 3), round(plant_y, 3), round(pz, 3)],
        "yaw": round(pyaw, 4),
        "mode": result_mode,
        "fix_ground": bool(fix_ground),
        "pad_height_m": round(pad_y, 3),
        "plant_y_m": round(plant_y, 3),
        "pit_floor_m": round(pit_y, 3) if pit_y is not None else None,
        "sump_floor_m": round(sump_floor_y, 3) if sump_floor_y is not None else None,
        "added_marking_count": added_marking_count,
        "pit_layout": eff_pit_layout,
        "local_lake_y_m": round(local_lake_y, 3) if local_lake_y is not None else None,
        "drained_water_cells": drained_water_cells,
        "drained_water_m3": round(drained_water_m3, 1),
        "skipped_drains": skipped_drains,
        "added_pipe_count": len(added_pipe_sids),
        "added_pipe_stable_ids": added_pipe_sids,
        "edited_cells": edited_cells,
        "blended_cells": blended_cells,
        "fine_tiles_updated": fine_tiles_updated,
        "cleared_buried_cells": cleared_buried_cells,
        "commit_seq": new_seq,
        "target_name": target_save.name,
        "backup": backup_info,
    }
