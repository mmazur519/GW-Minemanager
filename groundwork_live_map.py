#!/usr/bin/env python3
"""
Groundwork Mine Manager
=======================
Reads a local Groundwork Simulator save file (GRNDW001/GRNDW002/GWCOMMIT format),
generates an interactive live map reflecting current digs, cut/fill changes,
remaining gold seams, live water/flooded pits, stockpiled paydirt, boreholes,
wash plants, active fleet, spray markings, and placed marker poles, and serves
a local HTTP backend for Mine Manager save editing after creating backups.

Requirements:
    pip install -r requirements.txt

Usage:
    python mine_manager.py --setup
    python mine_manager.py --show-config
    python mine_manager.py --serve
    python mine_manager.py --static --no-open
    python groundwork_live_map.py "C:\\path\\to\\slot-01.groundwork-simulator" --serve
"""

import argparse
import array
import base64
import bisect
import hashlib
import itertools
import json
import math
import operator
import os
import shutil
import struct
import subprocess
import sys
import threading
import urllib.parse
import webbrowser
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

try:
    import msgpack
    import zstandard
except ImportError as exc:
    sys.exit(
        f"Missing required library: {exc.name}\n"
        "Install dependencies with:\n"
        "    pip install zstandard msgpack"
    )

import save_editor_backend as se

APP_NAME = "Groundwork Mine Manager"
CONFIG_FILENAME = "mine_manager.config.json"
DEFAULT_HOST = "127.0.0.1"
DEFAULT_PORT = 8765

CONFIG_SPECS = [
    {
        "key": "saves_dir",
        "env": "MINE_MANAGER_SAVES_DIR",
        "label": "Saves folder",
        "kind": "dir",
        "default": "",
        "explanation": (
            "Folder containing Groundwork Simulator save slots (*.groundwork-simulator). "
            "Leave blank to auto-detect %APPDATA%\\groundwork-simulator\\groundwork-simulator\\data\\saves\\slots."
        ),
    },
    {
        "key": "default_save",
        "env": "MINE_MANAGER_DEFAULT_SAVE",
        "label": "Default save slot",
        "kind": "file",
        "default": "",
        "explanation": (
            "Default save slot filename (e.g. slot-01.groundwork-simulator) or full path to open "
            "when no save argument is given. Leave blank to auto-pick slot-01 or the first slot-*.groundwork-simulator file."
        ),
    },
    {
        "key": "baselines_dir",
        "env": "MINE_MANAGER_BASELINES_DIR",
        "label": "Baselines folder",
        "kind": "dir",
        "default": "",
        "explanation": (
            "Folder containing read-only v6 terrain baseline files (*.gwi / *.gwb). "
            "Leave blank to auto-detect the sibling 'baselines' folder next to 'slots'."
        ),
    },
    {
        "key": "backup_script",
        "env": "MINE_MANAGER_BACKUP_SCRIPT",
        "label": "External backup script (optional)",
        "kind": "file",
        "default": "",
        "explanation": (
            "Optional path to an external PowerShell backup script to run before every save write "
            "(e.g. C:\\Backups\\backup-gw.ps1). Leave blank to skip; Mine Manager always creates "
            "timestamped backups inside <saves_dir>\\editor-backups\\ automatically."
        ),
    },
    {
        "key": "backup_shell",
        "env": "MINE_MANAGER_BACKUP_SHELL",
        "label": "Backup shell executable (optional)",
        "kind": "str",
        "default": "",
        "explanation": (
            "Optional shell executable used to run backup_script (e.g. powershell.exe or pwsh). "
            "Leave blank to auto-detect Windows PowerShell or pwsh on PATH."
        ),
    },
    {
        "key": "export_slot",
        "env": "MINE_MANAGER_EXPORT_SLOT",
        "label": "Alternate export save (optional)",
        "kind": "file",
        "default": "",
        "explanation": (
            "Optional alternate save file path or slot filename to write edits into instead of "
            "overwriting the opened save in-place. Leave blank to overwrite the selected save in-place after backing it up."
        ),
    },
    {
        "key": "output_html",
        "env": "MINE_MANAGER_OUTPUT_HTML",
        "label": "Output HTML path (optional)",
        "kind": "file",
        "default": "",
        "explanation": (
            "Optional output path for the generated standalone HTML map file. Leave blank to write "
            "mine_manager.html (via mine_manager.py) or groundwork_live_map.html (via groundwork_live_map.py)."
        ),
    },
    {
        "key": "host",
        "env": "MINE_MANAGER_HOST",
        "label": "Server host",
        "kind": "str",
        "default": DEFAULT_HOST,
        "explanation": "Network interface for the local web server. Keep 127.0.0.1 for local-only access on your PC.",
    },
    {
        "key": "port",
        "env": "MINE_MANAGER_PORT",
        "label": "Server port",
        "kind": "int",
        "default": DEFAULT_PORT,
        "explanation": f"TCP port for the local web server (default {DEFAULT_PORT}).",
    },
    {
        "key": "show_commit_ids",
        "env": "MINE_MANAGER_SHOW_COMMIT_IDS",
        "label": "Show save commit IDs",
        "kind": "bool",
        "default": False,
        "explanation": (
            "Show Groundwork Simulator internal save commit numbers (e.g. 'commit #4243' and 'Commit Seq') "
            "in the UI and terminal logs. Defaults to false for cleaner public releases."
        ),
    },
]


def _parse_bool(val, default: bool = False) -> bool:
    if isinstance(val, bool):
        return val
    text = str(val if val is not None else "").strip().lower()
    if text in ("1", "true", "yes", "on"):
        return True
    if text in ("0", "false", "no", "off"):
        return False
    return default


def _default_config_path() -> Path:
    return Path(__file__).resolve().with_name(CONFIG_FILENAME)


def _expand_path(raw: str | Path | None, base_dir: Path | None = None) -> Path | None:
    text = str(raw or "").strip()
    if not text:
        return None
    expanded = os.path.expanduser(os.path.expandvars(text))
    p = Path(expanded)
    if not p.is_absolute() and base_dir is not None:
        p = base_dir / p
    return p


def detect_default_saves_dir() -> Path:
    """Resolve the default Groundwork Simulator save slots directory without hardcoded usernames."""
    appdata = os.environ.get("APPDATA")
    if appdata:
        return Path(appdata) / "groundwork-simulator" / "groundwork-simulator" / "data" / "saves" / "slots"
    return Path.home() / "AppData" / "Roaming" / "groundwork-simulator" / "groundwork-simulator" / "data" / "saves" / "slots"


def resolve_default_save_path(saves_dir: Path, configured_default_save: str = "") -> Path:
    """Resolve default save path from config or auto-detect slot-01 / first slot-*.groundwork-simulator."""
    cfg_raw = str(configured_default_save or "").strip()
    if cfg_raw:
        p = _expand_path(cfg_raw, base_dir=saves_dir)
        if p is not None:
            return p
    slot01 = saves_dir / "slot-01.groundwork-simulator"
    if slot01.is_file():
        return slot01
    if saves_dir.is_dir():
        candidates = sorted(
            p for p in saves_dir.glob("slot-*.groundwork-simulator")
            if p.is_file()
        )
        if candidates:
            return candidates[0]
    return slot01


def detect_default_backup_shell() -> str | None:
    """Locate PowerShell for optional external backup scripts."""
    win_ps = Path(r"C:\Windows\System32\WindowsPowerShell\v1.0\powershell.exe")
    if win_ps.is_file():
        return str(win_ps)
    for exe in ("pwsh", "powershell", "powershell.exe"):
        found = shutil.which(exe)
        if found:
            return found
    return None


def load_config_file(config_path: Path) -> dict:
    """Read mine_manager.config.json if present, ignoring metadata keys prefixed with '_'."""
    if not config_path.is_file():
        return {}
    try:
        data = json.loads(config_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RuntimeError(f"Could not read config file {config_path}: {exc}") from exc
    if not isinstance(data, dict):
        raise RuntimeError(f"Config file {config_path} must contain a JSON object.")
    return {k: v for k, v in data.items() if not str(k).startswith("_")}


def build_config_payload(values: dict, about: str | None = None) -> dict:
    """Assemble config JSON with synchronized plain-English explanations."""
    payload: dict = {
        "_about": about or f"Local {APP_NAME} configuration. Run 'python mine_manager.py --setup' to edit interactively.",
        "_explanations": {spec["key"]: spec["explanation"] for spec in CONFIG_SPECS},
    }
    for spec in CONFIG_SPECS:
        k = spec["key"]
        raw = values.get(k, spec["default"])
        if spec["kind"] == "int":
            try:
                payload[k] = int(raw) if str(raw).strip() != "" else int(spec["default"])
            except (TypeError, ValueError):
                payload[k] = int(spec["default"])
        elif spec["kind"] == "bool":
            payload[k] = _parse_bool(raw, default=bool(spec["default"]))
        else:
            payload[k] = str(raw or "").strip()
    return payload


def resolve_runtime_paths(
    config_path: Path | None = None,
    cli_overrides: dict | None = None,
    default_html_name: str = "groundwork_live_map.html",
) -> dict:
    """Merge CLI > MINE_MANAGER_* env vars > mine_manager.config.json > OS auto-detection."""
    cfg_path = Path(config_path) if config_path is not None else _default_config_path()
    file_cfg = load_config_file(cfg_path)
    cli = cli_overrides or {}
    sources: dict[str, str] = {}
    raw_vals: dict[str, str | int] = {}

    for spec in CONFIG_SPECS:
        k = spec["key"]
        env_name = spec["env"]
        if k in cli and cli[k] is not None:
            raw_vals[k] = cli[k]
            sources[k] = "cli"
        elif env_name in os.environ:
            raw_vals[k] = os.environ[env_name]
            sources[k] = f"env:{env_name}"
        elif k in file_cfg and file_cfg[k] is not None:
            raw_vals[k] = file_cfg[k]
            sources[k] = f"config:{cfg_path.name}"
        else:
            raw_vals[k] = spec["default"]
            sources[k] = "auto"

    auto_saves_dir = detect_default_saves_dir()
    saves_dir = _expand_path(raw_vals["saves_dir"]) or auto_saves_dir
    if not str(raw_vals["saves_dir"] or "").strip():
        sources["saves_dir"] = "auto"

    save_arg = _expand_path(raw_vals["default_save"], base_dir=saves_dir)
    if save_arg is not None:
        save_path = save_arg
    else:
        save_path = resolve_default_save_path(saves_dir)
        sources["default_save"] = "auto"

    baselines_dir = _expand_path(raw_vals["baselines_dir"])
    if baselines_dir is None:
        baselines_dir = save_path.parent.parent / "baselines"
        baselines_dir_configured = None
        sources["baselines_dir"] = "auto"
    else:
        baselines_dir_configured = baselines_dir

    backup_script = _expand_path(raw_vals["backup_script"])
    if backup_script is None:
        sources["backup_script"] = "disabled (built-in editor-backups/ only)"

    backup_shell_raw = str(raw_vals["backup_shell"] or "").strip()
    backup_shell = backup_shell_raw or detect_default_backup_shell()
    if not backup_shell_raw:
        sources["backup_shell"] = "auto"

    export_slot = _expand_path(raw_vals["export_slot"], base_dir=save_path.parent)
    if export_slot is None:
        sources["export_slot"] = "in-place"

    output_html = _expand_path(raw_vals["output_html"], base_dir=Path(__file__).resolve().parent)
    if output_html is None:
        output_html = Path(__file__).resolve().with_name(default_html_name)
        sources["output_html"] = "default"

    host = str(raw_vals["host"] or "").strip() or DEFAULT_HOST
    try:
        port = int(raw_vals["port"]) if str(raw_vals["port"]).strip() != "" else DEFAULT_PORT
    except (TypeError, ValueError) as exc:
        raise ValueError(f"Invalid port value: {raw_vals['port']!r}") from exc
    show_commit_ids = _parse_bool(raw_vals["show_commit_ids"], default=False)

    return {
        "config_path": cfg_path,
        "config_exists": cfg_path.is_file(),
        "saves_dir": saves_dir,
        "default_save": save_path,
        "baselines_dir": baselines_dir_configured,
        "baselines_dir_effective": baselines_dir,
        "backup_script": backup_script,
        "backup_shell": backup_shell,
        "export_slot": export_slot,
        "output_html": output_html,
        "host": host,
        "port": port,
        "show_commit_ids": show_commit_ids,
        "raw": raw_vals,
        "sources": sources,
    }


def _describe_path_status(path: Path | None, kind: str) -> str:
    if path is None:
        return "not configured"
    if kind == "dir":
        return "exists" if path.is_dir() else "NOT FOUND"
    return "exists" if path.is_file() else "NOT FOUND"


def print_resolved_config(runtime_cfg: dict) -> None:
    """Print every Mine Manager path/setting with its explanation, source, and disk status."""
    cfg_path = runtime_cfg["config_path"]
    cfg_state = "loaded" if runtime_cfg["config_exists"] else "not created yet (using auto-detection)"
    print(f"\n{APP_NAME} — Resolved Configuration")
    print("=" * 60)
    print(f"Config file: {cfg_path} [{cfg_state}]\n")
    for spec in CONFIG_SPECS:
        k = spec["key"]
        src = runtime_cfg["sources"].get(k, "auto")
        if k == "saves_dir":
            val = f"{runtime_cfg['saves_dir']} ({_describe_path_status(runtime_cfg['saves_dir'], 'dir')})"
        elif k == "default_save":
            val = f"{runtime_cfg['default_save']} ({_describe_path_status(runtime_cfg['default_save'], 'file')})"
        elif k == "baselines_dir":
            bd = runtime_cfg["baselines_dir_effective"]
            val = f"{bd} ({_describe_path_status(bd, 'dir')})"
        elif k == "backup_script":
            bs = runtime_cfg["backup_script"]
            val = f"{bs} ({_describe_path_status(bs, 'file')})" if bs else "disabled (built-in editor-backups/ always runs)"
        elif k == "backup_shell":
            val = str(runtime_cfg["backup_shell"] or "not found")
        elif k == "export_slot":
            es = runtime_cfg["export_slot"]
            val = str(es) if es else "in-place (overwrite opened save after backup)"
        elif k == "output_html":
            val = str(runtime_cfg["output_html"])
        elif spec["kind"] == "bool":
            val = "enabled" if runtime_cfg[k] else "disabled"
        else:
            val = str(runtime_cfg[k])
        print(f"{spec['label']} ({k}) [{src}]:")
        print(f"  Value: {val}")
        print(f"  About: {spec['explanation']}\n")


def run_setup_wizard(config_path: Path | None = None) -> dict:
    """Interactive setup wizard writing mine_manager.config.json with explanations."""
    cfg_path = Path(config_path) if config_path is not None else _default_config_path()
    existing = load_config_file(cfg_path) if cfg_path.is_file() else {}
    auto_saves = detect_default_saves_dir()
    auto_save = resolve_default_save_path(auto_saves)
    auto_baselines = auto_saves.parent / "baselines"

    print(f"\n{APP_NAME} — Interactive Path Setup")
    print("=" * 60)
    print(f"Config file: {cfg_path}")
    print("Press Enter to keep the current value, type 'clear' (or '-') to reset to blank/auto-detect.\n")

    new_values: dict = {}
    for spec in CONFIG_SPECS:
        k = spec["key"]
        cur = existing.get(k, spec["default"])
        cur_str = "" if cur is None else str(cur)
        print(f"--- {spec['label']} ({k}) ---")
        print(f"  {spec['explanation']}")
        if k == "saves_dir":
            print(f"  Auto-detected default: {auto_saves} ({_describe_path_status(auto_saves, 'dir')})")
        elif k == "default_save":
            print(f"  Auto-detected default: {auto_save} ({_describe_path_status(auto_save, 'file')})")
        elif k == "baselines_dir":
            print(f"  Auto-detected default: {auto_baselines} ({_describe_path_status(auto_baselines, 'dir')})")
        elif k == "backup_shell":
            print(f"  Auto-detected default: {detect_default_backup_shell() or 'none found'}")

        if spec["kind"] == "bool":
            cur_bool = _parse_bool(cur, default=bool(spec["default"]))
            display_cur = "true" if cur_bool else "false"
        else:
            display_cur = cur_str if cur_str != "" else ("<auto-detect / blank>" if spec["kind"] != "int" else str(spec["default"]))
        while True:
            ans = input(f"  Value [{display_cur}]: ").strip()
            if ans == "":
                chosen = cur_str if spec["kind"] != "bool" else display_cur
            elif ans.lower() in ("clear", "-"):
                if spec["kind"] == "bool":
                    chosen = "true" if spec["default"] else "false"
                else:
                    chosen = str(spec["default"]) if spec["kind"] == "int" else ""
            else:
                chosen = ans.strip('"')

            if spec["kind"] == "bool":
                low = chosen.lower()
                if low in ("1", "true", "yes", "y", "on"):
                    new_values[k] = True
                    break
                if low in ("0", "false", "no", "n", "off"):
                    new_values[k] = False
                    break
                print("  Please enter true/yes or false/no.")
                continue

            if spec["kind"] == "int":
                try:
                    int(chosen or spec["default"])
                except ValueError:
                    print("  Please enter a valid whole number port (e.g. 8765).")
                    continue
                new_values[k] = int(chosen or spec["default"])
                break

            if chosen and k in ("saves_dir", "baselines_dir", "default_save", "backup_script"):
                base_dir = _expand_path(new_values.get("saves_dir")) or auto_saves if k == "default_save" else None
                check_p = _expand_path(chosen, base_dir=base_dir)
                exists = check_p.is_dir() if spec["kind"] == "dir" else check_p.is_file()
                if not exists:
                    confirm = input(f"  Warning: '{check_p}' was not found. Keep it anyway? [y/N]: ").strip().lower()
                    if confirm not in ("y", "yes"):
                        continue
            new_values[k] = chosen
            break
        print()

    payload = build_config_payload(new_values)
    cfg_path.parent.mkdir(parents=True, exist_ok=True)
    cfg_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Saved configuration to: {cfg_path}")
    resolved = resolve_runtime_paths(config_path=cfg_path, default_html_name="mine_manager.html")
    print_resolved_config(resolved)
    return resolved


ACTIVE_RUNTIME_CONFIG = resolve_runtime_paths()
DEFAULT_SAVE_PATH = str(resolve_default_save_path(detect_default_saves_dir()))

COMMIT_MAGIC = b"GWCOMMIT"
COMMIT_FOOTER_SIZE = 96
CHUNK_SIZE = 65536


# ---------------------------------------------------------------------------
# GRNDW002 / GWCOMMIT Binary Save Reader & Surgical Writer
# ---------------------------------------------------------------------------

def decode_key(x) -> str:
    return x.decode("utf-8", "replace") if isinstance(x, (bytes, bytearray)) else str(x)


def safe_map_hook(pairs):
    try:
        return dict(pairs)
    except TypeError:
        return ("__map__", pairs)


def extract_xz_from_obj(obj):
    """Best-effort extraction of (x, z) coordinates from a vehicle/entity dict."""
    if not isinstance(obj, dict):
        return None
    for k in ("position", "pos", "world_position", "world_pos", "location", "translation", "collar_xz"):
        if k in obj:
            p = obj[k]
            if isinstance(p, (list, tuple)):
                if len(p) == 3 and all(isinstance(c, (int, float)) for c in p):
                    return float(p[0]), float(p[2])
                if len(p) == 2 and all(isinstance(c, (int, float)) for c in p):
                    return float(p[0]), float(p[1])
            elif isinstance(p, dict):
                if "x" in p and "z" in p:
                    return float(p["x"]), float(p["z"])
    for nested_k in ("transform", "pose", "chassis", "body", "state", "physics"):
        if nested_k in obj and isinstance(obj[nested_k], dict):
            res = extract_xz_from_obj(obj[nested_k])
            if res is not None:
                return res
    return None


JS_MAX_SAFE_INT = (1 << 53) - 1


def _js_safe_id(val) -> int | str:
    """Return int if exact in IEEE-754 float64 (<= 2^53 - 1), else decimal string for lossless JSON/JS round-trip."""
    iv = int(val or 0)
    return str(iv) if abs(iv) > JS_MAX_SAFE_INT else iv


def extract_label_from_obj(obj, fallback: str) -> str:
    if not isinstance(obj, dict):
        return fallback
    for k in ("display_name", "name", "label", "model", "kind", "vehicle_type", "type", "archetype", "stable_id", "id"):
        if k in obj and obj[k]:
            val = obj[k]
            if isinstance(val, (str, int)):
                return str(val)
    return fallback


def _try_parse_commit_at(f, footer_off: int, file_size: int):
    """Attempt to read and SHA-256 verify a 96-byte GWCOMMIT footer + manifest."""
    if footer_off < 0 or footer_off + COMMIT_FOOTER_SIZE > file_size:
        return None
    f.seek(footer_off)
    footer = f.read(COMMIT_FOOTER_SIZE)
    if len(footer) != COMMIT_FOOTER_SIZE or footer[:8] != COMMIT_MAGIC:
        return None
    manifest_off, manifest_len, seq = struct.unpack_from("<QQQ", footer, 8)
    if manifest_off < 91 or manifest_len == 0 or manifest_off + manifest_len > footer_off:
        return None
    if hashlib.sha256(footer[:64]).digest() != footer[64:96]:
        return None
    f.seek(manifest_off)
    manifest_bytes = f.read(manifest_len)
    if len(manifest_bytes) != manifest_len:
        return None
    if hashlib.sha256(manifest_bytes).digest() != footer[32:64]:
        return None
    manifest = msgpack.unpackb(manifest_bytes, raw=False, strict_map_key=False)
    if not isinstance(manifest, dict) or not isinstance(manifest.get("body"), list):
        return None
    return manifest, manifest_bytes, manifest_off, manifest_len, seq


def is_v6_manifest(manifest: dict) -> bool:
    """Return True if manifest uses the v6 packed-inner + binary-plane save format."""
    return isinstance(manifest, dict) and int(manifest.get("version") or 0) >= 6 and "packed" in manifest


def _decode_v6_packed_raw(f, outer_manifest: dict, _depth: int = 0) -> bytes:
    """Decompress a v6 outer manifest's packed payload, resolving anchor deltas if patch_codec == 1."""
    if _depth > 8:
        raise ValueError("v6 manifest anchor chain exceeded depth limit.")
    packed = outer_manifest.get("packed")
    if not isinstance(packed, (bytes, bytearray, memoryview)):
        raise ValueError("v6 manifest missing packed bytes.")
    codec = int(outer_manifest.get("patch_codec") or 0)
    dec_stream = zstandard.ZstdDecompressor().decompressobj().decompress(bytes(packed))

    if codec == 0:
        raw = dec_stream
    elif codec == 1:
        anc = outer_manifest.get("anchor")
        if not isinstance(anc, dict) or "offset" not in anc or "length" not in anc:
            raise ValueError("v6 patch_codec == 1 commit missing anchor descriptor.")
        anc_off = int(anc["offset"])
        anc_len = int(anc["length"])
        f.seek(anc_off)
        anc_bytes = f.read(anc_len)
        if len(anc_bytes) != anc_len:
            raise ValueError(f"Truncated v6 anchor manifest at offset {anc_off}.")
        if "hash" in anc and hashlib.sha256(anc_bytes).digest() != bytes(anc["hash"]):
            raise ValueError("v6 anchor manifest SHA-256 mismatch.")
        anc_manifest = msgpack.unpackb(anc_bytes, raw=False, strict_map_key=False)
        base_raw = _decode_v6_packed_raw(f, anc_manifest, _depth + 1)

        out = bytearray()
        pos = 0
        n = len(dec_stream)
        base_len = len(base_raw)
        while pos < n:
            op = dec_stream[pos]
            pos += 1
            if op == 1:
                off, ln = struct.unpack_from("<II", dec_stream, pos)
                pos += 8
                if off + ln > base_len:
                    raise ValueError(f"v6 patch copy out of bounds ({off}+{ln} > {base_len}).")
                out.extend(base_raw[off : off + ln])
            elif op == 0:
                (ln,) = struct.unpack_from("<I", dec_stream, pos)
                pos += 4
                if pos + ln > n:
                    raise ValueError(f"v6 patch literal out of bounds ({pos}+{ln} > {n}).")
                out.extend(dec_stream[pos : pos + ln])
                pos += ln
            else:
                raise ValueError(f"Unsupported v6 manifest patch opcode {op} at offset {pos - 1}.")
        raw = bytes(out)
    else:
        raise ValueError(f"Unsupported v6 manifest patch_codec: {codec}")

    if "decoded" in outer_manifest and len(raw) != int(outer_manifest["decoded"]):
        raise ValueError(f"v6 unpacked manifest length {len(raw)} != expected {outer_manifest['decoded']}.")
    if "raw_hash" in outer_manifest and hashlib.sha256(raw).digest() != bytes(outer_manifest["raw_hash"]):
        raise ValueError("v6 unpacked manifest SHA-256 mismatch.")
    return raw


_V6_OUTER_KNOWN_KEYS = frozenset({
    "version", "baseline", "metadata", "extensions", "body", "fine",
    "decoded", "raw_hash", "anchor", "patch_codec", "packed",
})
_V6_INNER_KNOWN_KEYS = frozenset({
    "version", "baseline", "body", "fine", "world", "binary",
})


def describe_save_format(manifest: dict) -> tuple[int, str]:
    """Return (version_number, human_label) for a v2 or v6+ save manifest."""
    ver = int(manifest.get("_format_version") or manifest.get("version") or 0)
    if manifest.get("_is_v6") or ver >= 6:
        return ver, f"v{ver} (packed + binary planes)"
    return ver, f"v{ver} (chunked msgpack)"


def _unpack_commit_result(f, res):
    manifest, manifest_bytes, manifest_off, manifest_len, seq = res
    ver = int(manifest.get("version") or 0)
    manifest["_format_version"] = ver
    if is_v6_manifest(manifest):
        raw = _decode_v6_packed_raw(f, manifest)
        inner = msgpack.unpackb(raw, raw=False, strict_map_key=False)
        if not isinstance(inner, dict) or not isinstance(inner.get("body"), list):
            raise ValueError("Invalid unpacked v6 inner manifest.")
        manifest["_is_v6"] = True
        manifest["_v6_inner_version"] = int(inner.get("version", ver or 6))
        manifest["_orig_patch_codec"] = int(manifest.get("patch_codec") or 0)
        manifest["_v6_extra_outer"] = {
            k: v for k, v in manifest.items()
            if k not in _V6_OUTER_KNOWN_KEYS and not (isinstance(k, str) and k.startswith("_"))
        }
        manifest["_v6_extra_inner"] = {
            k: v for k, v in inner.items()
            if k not in _V6_INNER_KNOWN_KEYS
        }
        manifest["body"] = inner["body"]
        manifest["fine"] = inner.get("fine")
        manifest["world"] = inner.get("world")
        manifest["binary"] = inner.get("binary")
    elif ver >= 6:
        raise ValueError(
            f"Unsupported save manifest format v{ver}: missing packed binary payload."
        )
    else:
        manifest["_is_v6"] = False
    return manifest, manifest_bytes, manifest_off, manifest_len, seq


def read_latest_commit(f):
    """Locate, verify, and unpack the latest GWCOMMIT manifest in an open save file."""
    f.seek(0, os.SEEK_END)
    file_size = f.tell()
    if file_size < COMMIT_FOOTER_SIZE:
        raise ValueError("Save file is smaller than a 96-byte GWCOMMIT footer.")

    head = _try_parse_commit_at(f, file_size - COMMIT_FOOTER_SIZE, file_size)
    if head is not None:
        return _unpack_commit_result(f, head)

    # Fallback: scan backwards for the last valid GWCOMMIT marker.
    window = 4 * 1024 * 1024
    pos = file_size
    while pos > 0:
        start = max(0, pos - window)
        read_end = min(file_size, pos + COMMIT_FOOTER_SIZE)
        f.seek(start)
        buf = f.read(read_end - start)
        search_from = len(buf)
        while True:
            idx = buf.rfind(COMMIT_MAGIC, 0, search_from)
            if idx == -1:
                break
            res = _try_parse_commit_at(f, start + idx, file_size)
            if res is not None:
                return _unpack_commit_result(f, res)
            search_from = idx
        pos = start
    raise ValueError("No valid GWCOMMIT record found in save file.")


def write_commit_manifest_and_footer(out_f, manifest: dict, manifest_off: int, new_seq: int) -> None:
    """Serialize a v2 or v6+ commit manifest, append it with its GWCOMMIT footer, and fsync."""
    if manifest.get("_is_v6") or int(manifest.get("version") or 0) >= 6:
        inner = {
            **(manifest.get("_v6_extra_inner") or {}),
            "version": int(manifest.get("_v6_inner_version", 6)),
            "baseline": manifest.get("baseline", ""),
            "body": manifest.get("body", []),
            "fine": manifest.get("fine"),
            "world": manifest.get("world"),
            "binary": manifest.get("binary"),
        }
        inner_raw = msgpack.packb(inner, use_bin_type=True, use_single_float=False)
        cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
        packed = cctx.compress(inner_raw)
        outer = {
            **(manifest.get("_v6_extra_outer") or {}),
            "version": int(manifest.get("version", 6)),
            "baseline": manifest.get("baseline", ""),
            "metadata": manifest.get("metadata", {}),
            "extensions": manifest.get("extensions", {}),
            "body": [],
            "fine": None,
            "decoded": len(inner_raw),
            "raw_hash": list(hashlib.sha256(inner_raw).digest()),
            "anchor": None,
            "patch_codec": 0,
            "packed": packed,
        }
        new_manifest_bytes = msgpack.packb(outer, use_bin_type=True, use_single_float=False)
    else:
        clean_man = {k: v for k, v in manifest.items() if not (isinstance(k, str) and k.startswith("_"))}
        new_manifest_bytes = msgpack.packb(clean_man, use_bin_type=True, use_single_float=False)

    out_f.write(new_manifest_bytes)
    man_hash = hashlib.sha256(new_manifest_bytes).digest()
    commit_head = COMMIT_MAGIC + struct.pack("<QQQ", manifest_off, len(new_manifest_bytes), new_seq) + man_hash
    out_f.write(commit_head + hashlib.sha256(commit_head).digest())
    out_f.flush()
    os.fsync(out_f.fileno())


def decode_shuffled_xor(buf: bytes, elem_size: int) -> bytes:
    """Decode LSB-first byte-shuffled prefix-XOR stream of elem_size-byte elements."""
    if elem_size <= 0 or (len(buf) % elem_size) != 0:
        raise ValueError(f"Invalid shuffled-XOR buffer length {len(buf)} for elem_size={elem_size}.")
    n = len(buf) // elem_size
    if n == 0:
        return b""
    if elem_size == 1:
        return bytes(itertools.accumulate(buf, operator.xor))
    mv = memoryview(buf)
    inter = bytearray(n * elem_size)
    for k in range(elem_size):
        inter[k::elem_size] = bytes(itertools.accumulate(mv[k * n : (k + 1) * n], operator.xor))
    return bytes(inter)


def encode_shuffled_xor(buf: bytes, elem_size: int) -> bytes:
    """Encode raw bytes into LSB-first byte-shuffled prefix-XOR format."""
    if elem_size <= 0 or (len(buf) % elem_size) != 0:
        raise ValueError(f"Invalid plain buffer length {len(buf)} for elem_size={elem_size}.")
    n = len(buf) // elem_size
    if n == 0:
        return b""
    if elem_size == 1:
        return bytes(map(operator.xor, buf, b"\x00" + buf[:-1]))
    mv = memoryview(buf)
    out = bytearray(n * elem_size)
    for k in range(elem_size):
        plane = bytes(mv[k::elem_size])
        out[k * n : (k + 1) * n] = bytes(map(operator.xor, plane, b"\x00" + plane[:-1]))
    return bytes(out)


def find_baselines_dir(
    save_path: Path,
    base_id: str,
    configured_baselines_dir: Path | None = None,
) -> Path:
    """Locate the read-only saves/baselines directory containing <base_id>.gwi."""
    save_path = Path(save_path)
    gwi_name = f"{base_id}.gwi"
    candidates: list[Path] = []
    cfg_bd = configured_baselines_dir if configured_baselines_dir is not None else ACTIVE_RUNTIME_CONFIG.get("baselines_dir")
    if cfg_bd is not None:
        candidates.append(Path(cfg_bd))
    candidates.extend([
        save_path.parent.parent / "baselines",
        save_path.parent.parent.parent / "baselines",
        save_path.parent / "baselines",
        detect_default_saves_dir().parent / "baselines",
    ])
    for cand in candidates:
        if (cand / gwi_name).is_file():
            return cand
    raise FileNotFoundError(
        f"Baseline index {gwi_name} not found near {save_path} or configured baselines_dir "
        f"(run 'python mine_manager.py --setup' to configure baselines_dir)."
    )


class V6BaselineStore:
    """Read-only reader for v6 .gwi/.gwb baseline terrain & map planes."""

    def __init__(self, save_path: Path, base_id: str) -> None:
        self.base_id = str(base_id)
        self.baselines_dir = find_baselines_dir(save_path, self.base_id)
        gwi_bytes = (self.baselines_dir / f"{self.base_id}.gwi").read_bytes()
        if len(gwi_bytes) < 33:
            raise ValueError(f"Truncated .gwi baseline index for {self.base_id}.")
        if hashlib.sha256(gwi_bytes[32:]).digest() != gwi_bytes[:32]:
            raise ValueError(f"SHA-256 mismatch in {self.base_id}.gwi.")
        idx = msgpack.unpackb(gwi_bytes[32:], raw=False, strict_map_key=False)
        self.planes: dict[str, dict] = {pl["id"]: pl for pl in idx.get("planes", [])}
        self.chunks: list[dict] = idx.get("chunks", [])
        self._part_files: dict[int, object] = {}
        self._tile_cache: dict[tuple[int, int], bytes] = {}

    def close(self) -> None:
        for pf in self._part_files.values():
            try:
                pf.close()
            except Exception:
                pass
        self._part_files.clear()

    def __enter__(self) -> "V6BaselineStore":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    def _get_part_file(self, part: int):
        pf = self._part_files.get(part)
        if pf is None:
            gwb_path = self.baselines_dir / f"{self.base_id}-{part:04d}.gwb"
            pf = open(gwb_path, "rb")
            self._part_files[part] = pf
        return pf

    def get_tile_bytes(self, chunk_id: int, elem_size: int) -> bytes:
        key = (int(chunk_id), int(elem_size))
        cached = self._tile_cache.get(key)
        if cached is not None:
            return cached
        entry = self.chunks[int(chunk_id)]
        part = int(entry["part"])
        ch = entry["chunk"]
        pf = self._get_part_file(part)
        comp_len = int(ch["length"])
        pf.seek(int(ch["offset"]))
        comp = pf.read(comp_len)
        if len(comp) != comp_len:
            raise ValueError(f"Truncated baseline chunk {chunk_id} in part {part}.")
        raw = zstandard.ZstdDecompressor().decompressobj().decompress(comp)
        if len(raw) != int(ch["decoded"]):
            raise ValueError(f"Baseline chunk {chunk_id} decoded length mismatch.")
        if raw[0] != 0:
            raise ValueError(f"Unexpected baseline chunk tag {raw[0]} in chunk {chunk_id}.")
        dec = decode_shuffled_xor(raw[1:], elem_size)
        self._tile_cache[key] = dec
        return dec


def _plane_elem_spec(kind: str) -> tuple[int, str]:
    if kind == "U8":
        return 1, "B"
    if kind == "F32":
        return 4, "f"
    if kind == "U32":
        return 4, "I"
    raise ValueError(f"Unsupported v6 binary plane kind: {kind!r}")


def _decode_v6_plane_tile(
    f,
    body: list,
    baseline: V6BaselineStore,
    plane_id: str,
    gpl: dict | None,
    ti: int,
    bid: int,
    esz: int,
) -> bytes:
    if bid & 0x80000000:
        cidx = bid & 0x7FFFFFFF
        raw_b = decode_chunk_entry(f, body[cidx])
        tag = raw_b[0]
        dec = decode_shuffled_xor(raw_b[1:], esz)
        if tag == 1:
            if gpl is None:
                raise ValueError(f"Baseline plane {plane_id!r} missing for XOR delta tile {ti}.")
            bdec = baseline.get_tile_bytes(int(gpl["blocks"][ti]), esz)
            if len(bdec) != len(dec):
                raise ValueError(f"Baseline tile size mismatch for {plane_id!r}[{ti}].")
            dec = (int.from_bytes(bdec, "little") ^ int.from_bytes(dec, "little")).to_bytes(len(dec), "little")
        elif tag != 0:
            raise ValueError(f"Unsupported binary tile tag {tag} in {plane_id!r}[{ti}].")
        return dec
    return baseline.get_tile_bytes(bid, esz)


def read_v6_plane(f, manifest: dict, baseline: V6BaselineStore, plane_id: str) -> list:
    """Reconstruct a full flat row-major array from a v6 binary plane."""
    binary = manifest.get("binary") or {}
    pl = next((p for p in binary.get("planes", []) if p.get("id") == plane_id), None)
    if pl is None:
        raise KeyError(f"v6 binary plane not found: {plane_id!r}")
    total_len = int(pl["len"])
    W = int(pl["row"])
    if total_len == 0 or W <= 0:
        return []
    esz, fmt = _plane_elem_spec(str(pl["kind"]))
    H = total_len // W
    tx_n = (W + 127) // 128
    gpl = baseline.planes.get(plane_id)
    body = manifest["body"]
    out: list = ([0.0] if fmt == "f" else [0]) * total_len
    for ti, raw_bid in enumerate(pl["blocks"]):
        tz, tx = divmod(ti, tx_n)
        tw = min(128, W - tx * 128)
        th = min(128, H - tz * 128)
        dec = _decode_v6_plane_tile(f, body, baseline, plane_id, gpl, ti, int(raw_bid), esz)
        vals = struct.unpack(f"<{tw * th}{fmt}", dec)
        for lz in range(th):
            dst = (tz * 128 + lz) * W + tx * 128
            out[dst : dst + tw] = vals[lz * tw : (lz + 1) * tw]
    return out


def read_v6_baseline_plane(manifest: dict, baseline: V6BaselineStore, plane_id: str) -> list:
    """Reconstruct a full flat row-major array from the immutable .gwb baseline plane."""
    binary = manifest.get("binary") or {}
    pl = next((p for p in binary.get("planes", []) if p.get("id") == plane_id), None)
    if pl is None:
        raise KeyError(f"v6 binary plane not found: {plane_id!r}")
    total_len = int(pl["len"])
    W = int(pl["row"])
    if total_len == 0 or W <= 0:
        return []
    gpl = baseline.planes.get(plane_id)
    if gpl is None:
        raise KeyError(f"v6 baseline plane not found: {plane_id!r}")
    esz, fmt = _plane_elem_spec(str(pl["kind"]))
    H = total_len // W
    tx_n = (W + 127) // 128
    out: list = ([0.0] if fmt == "f" else [0]) * total_len
    for ti, raw_bid in enumerate(gpl["blocks"]):
        tz, tx = divmod(ti, tx_n)
        tw = min(128, W - tx * 128)
        th = min(128, H - tz * 128)
        dec = baseline.get_tile_bytes(int(raw_bid), esz)
        vals = struct.unpack(f"<{tw * th}{fmt}", dec)
        for lz in range(th):
            dst = (tz * 128 + lz) * W + tx * 128
            out[dst : dst + tw] = vals[lz * tw : (lz + 1) * tw]
    return out


def write_v6_plane_updates(
    out_f,
    f_src,
    manifest: dict,
    baseline: V6BaselineStore,
    plane_cell_updates: dict[str, dict[int, float | int]],
    cctx: zstandard.ZstdCompressor,
    cur_off: int,
) -> tuple[int, list[tuple[str, int, int, bytes]]]:
    """Patch v6 binary planes per-tile against baseline, append dirty chunks, and update manifest['binary']."""
    binary = manifest["binary"]
    planes_by_id = {pl["id"]: pl for pl in binary.get("planes", [])}
    body = manifest["body"]
    written_pages: list[tuple[str, int, int, bytes]] = []

    for plane_id, cell_map in plane_cell_updates.items():
        if not cell_map:
            continue
        pl = planes_by_id.get(plane_id)
        if pl is None or int(pl.get("len") or 0) == 0:
            continue
        esz, fmt = _plane_elem_spec(str(pl["kind"]))
        W = int(pl["row"])
        H = int(pl["len"]) // W
        tx_n = (W + 127) // 128
        gpl = baseline.planes.get(plane_id)
        if gpl is None:
            raise ValueError(f"Baseline plane {plane_id!r} missing for v6 plane write.")

        tile_updates: dict[int, list[tuple[int, float | int]]] = {}
        for src, val in cell_map.items():
            gz, gx = divmod(int(src), W)
            tx, lx = divmod(gx, 128)
            tz, lz = divmod(gz, 128)
            ti = tz * tx_n + tx
            tw = min(128, W - tx * 128)
            tile_updates.setdefault(ti, []).append((lz * tw + lx, val))

        blocks = pl["blocks"]
        pack_fmt = "<" + fmt
        for ti, items in sorted(tile_updates.items()):
            cur_bid = int(blocks[ti])
            cur_dec = _decode_v6_plane_tile(f_src, body, baseline, plane_id, gpl, ti, cur_bid, esz)
            buf = bytearray(cur_dec)
            for lidx, val in items:
                struct.pack_into(pack_fmt, buf, lidx * esz, val)
            new_dec = bytes(buf)

            base_bid = int(gpl["blocks"][ti])
            bdec = baseline.get_tile_bytes(base_bid, esz)
            if new_dec == bdec:
                blocks[ti] = base_bid
                continue

            xor_bytes = (int.from_bytes(bdec, "little") ^ int.from_bytes(new_dec, "little")).to_bytes(len(new_dec), "little")
            raw_page = b"\x01" + encode_shuffled_xor(xor_bytes, esz)
            comp = cctx.compress(raw_page)
            out_f.write(comp)
            new_cidx = len(body)
            body.append({
                "offset": cur_off,
                "length": len(comp),
                "decoded": len(raw_page),
                "encoded": len(raw_page),
                "raw_hash": list(hashlib.sha256(raw_page).digest()),
                "compressed_hash": list(hashlib.sha256(comp).digest()),
                "base": None,
            })
            cur_off += len(comp)
            blocks[ti] = 0x80000000 | new_cidx
            written_pages.append((plane_id, ti, new_cidx, raw_page))

        pl["edits"] = []
        pl["revision"] = None

    return cur_off, written_pages


def decode_chunk_entry(f, entry: dict, verify_hash: bool = False) -> bytes:
    """Decompress one manifest body chunk and recursively apply any base delta patches."""
    comp_len = int(entry["length"])
    f.seek(int(entry["offset"]))
    comp = f.read(comp_len)
    if len(comp) != comp_len:
        raise ValueError(f"Truncated chunk at offset {entry['offset']}.")
    if verify_hash and hashlib.sha256(comp).digest() != bytes(entry["compressed_hash"]):
        raise ValueError(f"compressed_hash mismatch at offset {entry['offset']}.")

    d = zstandard.ZstdDecompressor().decompressobj()
    raw = d.decompress(comp) + d.flush()
    if len(raw) != int(entry["encoded"]):
        raise ValueError(f"Decoded Zstd length {len(raw)} != expected {entry['encoded']}.")

    base = entry.get("base")
    if base is not None:
        buf = bytearray(decode_chunk_entry(f, base, verify_hash=verify_hash))
        expected_len = int(entry["decoded"])
        if len(buf) < expected_len:
            buf.extend(b"\x00" * (expected_len - len(buf)))
        pos = 0
        n = len(raw)
        while pos < n:
            poff, plen = struct.unpack_from("<II", raw, pos)
            pos += 8
            if poff + plen > len(buf):
                buf.extend(b"\x00" * (poff + plen - len(buf)))
            buf[poff : poff + plen] = raw[pos : pos + plen]
            pos += plen
        out = bytes(buf[:expected_len])
    else:
        out = raw

    if verify_hash:
        if len(out) != int(entry["decoded"]):
            raise ValueError(f"Chunk decoded length {len(out)} != expected {entry['decoded']}.")
        if hashlib.sha256(out).digest() != bytes(entry["raw_hash"]):
            raise ValueError(f"raw_hash mismatch at offset {entry['offset']}.")
    return out


def index_manifest_keys(f, body: list) -> dict[str, tuple[int, int]]:
    """Map each top-level MessagePack key name to its inclusive chunk range (c0, c1)."""
    hdr_raw = decode_chunk_entry(f, body[0])
    hdr_up = msgpack.Unpacker(raw=False, strict_map_key=False)
    hdr_up.feed(hdr_raw)
    n_keys = hdr_up.read_map_header()

    segments = []
    seg_start = 1
    for idx in range(1, len(body)):
        if int(body[idx]["decoded"]) < CHUNK_SIZE:
            segments.append((seg_start, idx))
            seg_start = idx + 1
    if seg_start < len(body):
        segments.append((seg_start, len(body) - 1))

    spans: dict[str, tuple[int, int]] = {}
    if len(segments) == n_keys:
        for c0, c1 in segments:
            first_raw = decode_chunk_entry(f, body[c0])
            kup = msgpack.Unpacker(raw=False, max_buffer_size=0)
            kup.feed(first_raw)
            spans[decode_key(kup.unpack())] = (c0, c1)
        return spans

    # Fallback if any top-level key ended on an exact 65,536-byte boundary.
    chunk_ranges = []
    cum = 0
    for idx in range(1, len(body)):
        dec_len = int(body[idx]["decoded"])
        chunk_ranges.append((cum, cum + dec_len, idx))
        cum += dec_len

    up = msgpack.Unpacker(
        raw=True, use_list=True, strict_map_key=False,
        max_buffer_size=0, object_pairs_hook=safe_map_hook,
    )
    for idx in range(1, len(body)):
        up.feed(decode_chunk_entry(f, body[idx]))

    def chunk_for_offset(byte_pos: int) -> int:
        for s, e, ci in chunk_ranges:
            if s <= byte_pos < e:
                return ci
        return len(body) - 1

    for _ in range(n_keys):
        ks = up.tell()
        key = decode_key(up.unpack())
        _ = up.unpack()
        ve = up.tell()
        spans[key] = (chunk_for_offset(ks), chunk_for_offset(max(ks, ve - 1)))
    return spans


def decode_key_value(f, body: list, key_span: tuple[int, int], raw: bool = False):
    """Decode all chunks for a top-level key and unpack its value."""
    c0, c1 = key_span
    payload = b"".join(decode_chunk_entry(f, body[i]) for i in range(c0, c1 + 1))
    up = msgpack.Unpacker(
        raw=raw, use_list=True, strict_map_key=False,
        max_buffer_size=0, object_pairs_hook=safe_map_hook if raw else None,
    )
    up.feed(payload)
    _ = up.unpack()
    return up.unpack()


def read_authored_map_prefix(f, body: list, key_span: tuple[int, int]) -> tuple[str, list | None]:
    """Stream only the prefix of authored_map needed for map_name & runtime_baseline_height."""
    c0, c1 = key_span
    up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    stage = "top_key"
    remaining = 0
    cur_key = None
    map_name = "MAIN MAP"
    baseline_heights = None
    got_name = False

    for idx in range(c0, c1 + 1):
        up.feed(decode_chunk_entry(f, body[idx]))
        while True:
            try:
                if stage == "top_key":
                    _ = up.unpack()
                    stage = "map_hdr"
                elif stage == "map_hdr":
                    remaining = up.read_map_header()
                    stage = "sub_key"
                elif stage == "sub_key":
                    if remaining <= 0:
                        return map_name, baseline_heights
                    cur_key = decode_key(up.unpack())
                    stage = "sub_val"
                elif stage == "sub_val":
                    val = up.unpack()
                    if cur_key == "map_name" and val:
                        map_name = str(val)
                        got_name = True
                    elif cur_key == "runtime_baseline_height" and isinstance(val, list):
                        baseline_heights = val
                    remaining -= 1
                    stage = "sub_key"
                    if got_name and baseline_heights is not None:
                        return map_name, baseline_heights
            except msgpack.OutOfData:
                break
    return map_name, baseline_heights


def load_metadata_index(f, manifest: dict) -> dict:
    """Index top-level MessagePack section spans and byte sizes for both v2 and v6 saves."""
    body = manifest["body"]
    if not manifest.get("_is_v6"):
        spans = index_manifest_keys(f, body)
        sizes = {
            k: sum(int(body[i]["decoded"]) for i in range(c0, c1 + 1))
            for k, (c0, c1) in spans.items()
        }
        return {"is_v6": False, "spans": spans, "sizes": sizes}

    mp = int(manifest["binary"]["metadata_pages"])
    chunk_starts: list[int] = []
    parts: list[bytes] = []
    pos = 0
    for i in range(mp):
        chunk_starts.append(pos)
        part = decode_chunk_entry(f, body[i])
        parts.append(part)
        pos += len(part)
    meta_raw = b"".join(parts)

    up = msgpack.Unpacker(raw=True, strict_map_key=False, max_buffer_size=0)
    up.feed(meta_raw)
    n_keys = up.read_map_header()
    spans: dict[str, tuple[int, int]] = {}
    sizes: dict[str, int] = {}
    for _ in range(n_keys):
        ks = up.tell()
        k = decode_key(up.unpack())
        up.skip()
        ve = up.tell()
        spans[k] = (ks, ve)
        sizes[k] = ve - ks

    return {
        "is_v6": True,
        "spans": spans,
        "sizes": sizes,
        "chunk_starts": chunk_starts,
        "total_len": pos,
        "metadata_pages": mp,
    }


def read_section_raw(
    f, manifest: dict, meta_idx: dict, key: str, verify_hash: bool = False
) -> bytes:
    """Return exact MessagePack bytes (key + value) for a top-level section in v2 or v6."""
    body = manifest["body"]
    if not meta_idx.get("is_v6"):
        c0, c1 = meta_idx["spans"][key]
        return b"".join(decode_chunk_entry(f, body[i], verify_hash=verify_hash) for i in range(c0, c1 + 1))

    bs, be = meta_idx["spans"][key]
    starts = meta_idx["chunk_starts"]
    c0 = bisect.bisect_right(starts, bs) - 1
    c1 = bisect.bisect_right(starts, max(bs, be - 1)) - 1
    raw = b"".join(decode_chunk_entry(f, body[i], verify_hash=verify_hash) for i in range(c0, c1 + 1))
    base_off = starts[c0]
    return raw[bs - base_off : be - base_off]


def decode_section_value(f, manifest: dict, meta_idx: dict, key: str, raw: bool = False):
    """Unpack the value of a top-level section in v2 or v6."""
    if not meta_idx.get("is_v6"):
        return decode_key_value(f, manifest["body"], meta_idx["spans"][key], raw=raw)
    payload = read_section_raw(f, manifest, meta_idx, key, verify_hash=False)
    up = msgpack.Unpacker(
        raw=raw, use_list=True, strict_map_key=False,
        max_buffer_size=0, object_pairs_hook=safe_map_hook if raw else None,
    )
    up.feed(payload)
    _ = up.unpack()
    return up.unpack()


def read_authored_map_name_v6(f, manifest: dict, meta_idx: dict) -> str:
    """Stream only the beginning of v6 authored_map to read map_name without decoding 25k entities."""
    bs, be = meta_idx["spans"]["authored_map"]
    starts = meta_idx["chunk_starts"]
    c0 = bisect.bisect_right(starts, bs) - 1
    c1 = bisect.bisect_right(starts, max(bs, be - 1)) - 1
    body = manifest["body"]

    up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    stage = "top_key"
    remaining = 0
    cur_key = None
    map_name = "MAIN MAP"

    for idx in range(c0, c1 + 1):
        chunk = decode_chunk_entry(f, body[idx])
        if idx == c0:
            chunk = chunk[bs - starts[c0] :]
        up.feed(chunk)
        while True:
            try:
                if stage == "top_key":
                    _ = up.unpack()
                    stage = "map_hdr"
                elif stage == "map_hdr":
                    remaining = up.read_map_header()
                    stage = "sub_key"
                elif stage == "sub_key":
                    if remaining <= 0:
                        return map_name
                    cur_key = decode_key(up.unpack())
                    stage = "sub_val"
                elif stage == "sub_val":
                    if cur_key == "map_name":
                        val = up.unpack()
                        if val:
                            return str(val)
                    else:
                        up.skip()
                    remaining -= 1
                    stage = "sub_key"
            except msgpack.OutOfData:
                break
    return map_name


def apply_section_replacements(
    out_f,
    f_src,
    manifest: dict,
    meta_idx: dict,
    replacements: dict[str, bytes],
    cctx: zstandard.ZstdCompressor,
    cur_off: int,
) -> int:
    """Replace one or more top-level sections in v2 or v6, keeping v6 binary plane indices shifted."""
    if not replacements:
        return cur_off
    body = manifest["body"]
    if not meta_idx.get("is_v6"):
        spans = meta_idx["spans"]
        for k in sorted(replacements, key=lambda name: spans[name][0], reverse=True):
            c0, c1 = spans[k]
            new_raw = replacements[k]
            new_chunks = []
            for pos in range(0, len(new_raw), CHUNK_SIZE):
                part = new_raw[pos : pos + CHUNK_SIZE]
                comp = cctx.compress(part)
                out_f.write(comp)
                new_chunks.append({
                    "offset": cur_off,
                    "length": len(comp),
                    "decoded": len(part),
                    "encoded": len(part),
                    "raw_hash": list(hashlib.sha256(part).digest()),
                    "compressed_hash": list(hashlib.sha256(comp).digest()),
                    "base": None,
                })
                cur_off += len(comp)
            body[c0 : c1 + 1] = new_chunks
        return cur_off

    spans = meta_idx["spans"]
    starts = meta_idx["chunk_starts"]
    mp = int(manifest["binary"]["metadata_pages"])
    min_bs = min(spans[k][0] for k in replacements)
    first_dirty = bisect.bisect_right(starts, min_bs) - 1
    tail_base = starts[first_dirty]

    tail_buf = bytearray(b"".join(decode_chunk_entry(f_src, body[i]) for i in range(first_dirty, mp)))
    for k in sorted(replacements, key=lambda name: spans[name][0], reverse=True):
        bs, be = spans[k]
        tail_buf[bs - tail_base : be - tail_base] = replacements[k]

    tail_bytes = bytes(tail_buf)
    new_chunks = []
    for pos in range(0, len(tail_bytes), CHUNK_SIZE):
        part = tail_bytes[pos : pos + CHUNK_SIZE]
        comp = cctx.compress(part)
        out_f.write(comp)
        new_chunks.append({
            "offset": cur_off,
            "length": len(comp),
            "decoded": len(part),
            "encoded": len(part),
            "raw_hash": list(hashlib.sha256(part).digest()),
            "compressed_hash": list(hashlib.sha256(comp).digest()),
            "base": None,
        })
        cur_off += len(comp)

    body[first_dirty:mp] = new_chunks
    new_mp = first_dirty + len(new_chunks)
    delta = new_mp - mp
    manifest["binary"]["metadata_pages"] = new_mp
    if delta != 0:
        for pl in manifest["binary"].get("planes", []):
            blocks = pl.get("blocks")
            if isinstance(blocks, list):
                for idx, raw_bid in enumerate(blocks):
                    bid = int(raw_bid)
                    if bid & 0x80000000:
                        blocks[idx] = 0x80000000 | ((bid & 0x7FFFFFFF) + delta)
    return cur_off


def sample_height_bilerp(
    heights, width: int, size_m: float, cell_m: float,
    wx: float, wz: float, row_major_z: bool = True,
) -> float:
    """Bilinearly interpolate heights at world coordinates (wx, wz)."""
    half = size_m / 2.0
    fx = max(0.0, min(float(width - 1), (wx + half) / cell_m))
    fz = max(0.0, min(float(width - 1), (wz + half) / cell_m))
    x0 = min(width - 2, int(math.floor(fx)))
    z0 = min(width - 2, int(math.floor(fz)))
    tx = fx - x0
    tz = fz - z0
    if row_major_z:
        h00 = heights[z0 * width + x0]
        h10 = heights[z0 * width + (x0 + 1)]
        h01 = heights[(z0 + 1) * width + x0]
        h11 = heights[(z0 + 1) * width + (x0 + 1)]
    else:
        h00 = heights[x0 * width + z0]
        h10 = heights[(x0 + 1) * width + z0]
        h01 = heights[x0 * width + (z0 + 1)]
        h11 = heights[(x0 + 1) * width + (z0 + 1)]
    return float((h00 * (1.0 - tx) + h10 * tx) * (1.0 - tz) + (h01 * (1.0 - tx) + h11 * tx) * tz)


def _format_vehicle_name(machine: dict, fleet_labels: dict[str, str], idx: int) -> str:
    spawn_id = str(machine.get("authored_spawn_id") or "")
    machine_id = str(machine.get("id") or "")
    if spawn_id in fleet_labels and fleet_labels[spawn_id]:
        lbl = fleet_labels[spawn_id]
        for suffix in (" Runtime Spawn", " Start"):
            if lbl.endswith(suffix):
                lbl = lbl[: -len(suffix)]
        return lbl
    if spawn_id.startswith("runtime-spawn-"):
        parts = spawn_id.split("-", 3)
        if len(parts) == 4 and parts[3]:
            short = parts[3].upper()
            return f"{short} ({machine_id})" if machine_id else short
    return machine_id.upper() if machine_id else f"Vehicle #{idx + 1}"


# ---------------------------------------------------------------------------
# Save File Parsing & Export
# ---------------------------------------------------------------------------

MACHINE_DIMENSIONS: dict[str, tuple[float, float]] = {
    "pu-44": (2.0, 5.2),
    "rv-44": (2.1, 5.8),
    "dr-64": (2.5, 7.2),
    "dz-05": (2.7, 4.6),
    "dz-21": (3.4, 5.9),
    "dz-51": (4.3, 8.2),
    "ex-20c": (2.9, 9.0),
    "ex-25": (3.2, 10.0),
    "ex-25-lr": (3.2, 11.5),
    "ex-76": (4.0, 11.2),
    "ex-94": (4.5, 12.0),
    "wl-19": (2.7, 7.4),
    "wl-98c": (3.1, 8.5),
    "wl-02": (3.5, 9.8),
    "mg-18": (3.7, 9.8),
    "ah-66": (3.5, 11.2),
    "dt-44": (2.6, 7.5),
    "dt-88": (4.8, 10.6),
    "tt-44c": (2.5, 7.2),
    "tt-64": (2.6, 7.8),
    "tt-66": (2.6, 7.9),
}


def _machine_dimensions(model_id: str) -> tuple[float, float]:
    key = model_id.strip().lower()
    return MACHINE_DIMENSIONS.get(key, (3.0, 7.5))


def _quat_yaw(quat, fallback: float = 0.0) -> float:
    """Extract yaw angle (radians) from an [x, y, z, w] quaternion."""
    if isinstance(quat, (list, tuple)) and len(quat) == 4:
        qx, qy, qz, qw = float(quat[0]), float(quat[1]), float(quat[2]), float(quat[3])
        return round(math.atan2(2.0 * (qw * qy + qx * qz), 1.0 - 2.0 * (qy * qy + qz * qz)), 4)
    return round(float(fallback or 0.0), 4)


def _extract_xz_point(pt) -> tuple[float, float] | None:
    """Extract (x, z) coordinates from a 2D/3D sequence or {x, z} dict."""
    if isinstance(pt, (list, tuple)):
        if len(pt) >= 3 and isinstance(pt[0], (int, float)) and isinstance(pt[2], (int, float)):
            return float(pt[0]), float(pt[2])
        if len(pt) == 2 and isinstance(pt[0], (int, float)) and isinstance(pt[1], (int, float)):
            return float(pt[0]), float(pt[1])
    elif isinstance(pt, dict) and "x" in pt and "z" in pt:
        return float(pt["x"]), float(pt["z"])
    return None


def _extract_pos3(
    obj,
    keys=("position", "translation", "world_position", "world_pos", "location", "pos"),
) -> tuple[float, float, float] | None:
    """Extract (x, y, z) float triple from a dict's position-like fields."""
    if not isinstance(obj, dict):
        return None
    for k in keys:
        p = obj.get(k)
        if isinstance(p, (list, tuple)):
            if len(p) == 3 and all(isinstance(c, (int, float)) for c in p):
                return float(p[0]), float(p[1]), float(p[2])
            if len(p) == 2 and all(isinstance(c, (int, float)) for c in p):
                return float(p[0]), 0.0, float(p[1])
        elif isinstance(p, dict) and "x" in p and "z" in p:
            return float(p["x"]), float(p.get("y") or 0.0), float(p["z"])
    return None


def _extract_poly_xz(raw_verts) -> list[list[float]]:
    """Convert raw vertex list into rounded [[x, z], ...] world coordinates."""
    pts: list[list[float]] = []
    if not isinstance(raw_verts, (list, tuple)):
        return pts
    for v in raw_verts:
        xz = _extract_xz_point(v)
        if xz is not None:
            pts.append([round(xz[0], 2), round(xz[1], 2)])
    return pts


def _resolve_footprint(obj: dict, default_w: float, default_l: float):
    """Resolve (x, y, z, width_m, length_m, polygon) from vertices/footprint or position."""
    poly = _extract_poly_xz(obj.get("vertices") or obj.get("footprint"))
    pos = _extract_pos3(obj)
    if len(poly) >= 3:
        xs = [pt[0] for pt in poly]
        zs = [pt[1] for pt in poly]
        cx = sum(xs) / len(poly)
        cz = sum(zs) / len(poly)
        cy = pos[1] if pos else float(obj.get("ground_y") or obj.get("y") or 0.0)
        w_m = max(0.5, max(xs) - min(xs))
        l_m = max(0.5, max(zs) - min(zs))
        return cx, cy, cz, w_m, l_m, poly
    if pos is not None:
        return pos[0], pos[1], pos[2], default_w, default_l, None
    return None


def _downsample_xz_points(raw_pts, max_pts: int = 160) -> list[list[float]]:
    """Extract and downsample a polyline of 2D/3D points to at most max_pts."""
    pts: list[list[float]] = []
    for pt in (raw_pts or []):
        xz = _extract_xz_point(pt)
        if xz is not None:
            pts.append([round(xz[0], 2), round(xz[1], 2)])
    if len(pts) > max_pts:
        step = (len(pts) - 1) / float(max_pts - 1)
        sampled = [pts[int(round(k * step))] for k in range(max_pts - 1)]
        sampled.append(pts[-1])
        return sampled
    return pts


def read_live_save(save_path: Path):
    """Read latest committed terrain, baseline heights, entities, and world_tools."""
    meta = {}
    terrain = {}
    base_heights = None
    wash_plants = []
    bore_logs = []
    vehicles = []
    marker_poles = []
    markings = []
    pipes_list = []
    water_hoses = []
    water_pumps = []
    pallets = []
    structures = []
    power_cables = []
    map_name = "MAIN MAP"

    def add_structure(
        category: str,
        kind: str,
        name: str,
        x: float,
        y: float,
        z: float,
        yaw: float = 0.0,
        width_m: float = 2.0,
        length_m: float = 2.0,
        stable_id: int = 0,
        polygon: list[list[float]] | None = None,
        info: list[list[str]] | None = None,
        movable: bool = False,
        move_type: str | None = None,
        raw_idx: int | None = None,
    ) -> None:
        entry = {
            "idx": len(structures),
            "stable_id": _js_safe_id(stable_id),
            "category": str(category),
            "kind": str(kind),
            "name": str(name),
            "x": round(float(x), 2),
            "y": round(float(y), 2),
            "z": round(float(z), 2),
            "yaw": round(float(yaw or 0.0), 4),
            "width_m": round(float(width_m), 2),
            "length_m": round(float(length_m), 2),
            "info": [[str(k), str(v)] for k, v in (info or [])],
        }
        if polygon:
            entry["polygon"] = [[round(float(px), 2), round(float(pz), 2)] for px, pz in polygon]
        if movable and move_type is not None and raw_idx is not None:
            entry["movable"] = True
            entry["move_type"] = str(move_type)
            entry["raw_idx"] = int(raw_idx)
        structures.append(entry)

    with open(save_path, "rb") as f:
        manifest, _, _, _, seq = read_latest_commit(f)
        body = manifest["body"]
        meta_idx = load_metadata_index(f, manifest)
        key_spans = meta_idx["spans"]

        fmt_ver, fmt_label = describe_save_format(manifest)
        meta["save_format_version"] = fmt_ver
        meta["save_format_label"] = fmt_label
        meta["commit_seq"] = seq
        meta["patch_frames_applied"] = (
            sum(1 for e in body if e.get("base") is not None)
            + (1 if manifest.get("_orig_patch_codec") == 1 else 0)
        )
        for k in ("session_difficulty", "tick", "elapsed_simulation_seconds", "seed", "site", "geology"):
            if k in key_spans:
                meta[k] = decode_section_value(f, manifest, meta_idx, k, raw=False)

        if "terrain" in key_spans:
            full_terrain = decode_section_value(f, manifest, meta_idx, "terrain", raw=False)
            keep = {
                "gold_abundance_multiplier", "size_m", "cell_size_m", "width",
                "heights", "water_depth", "gold_richness", "gold_seam_top_m",
                "gold_seam_thickness_m", "direct_tool_contact", "disturbance",
                "placed_gold_layers", "loose_depth", "moisture", "compaction",
                "turf", "mud_plus_depth_remaining", "fracture",
                "cut_face_strength", "rut_depth", "material_ids",
                "buried_surface_layers",
            }
            terrain = {k: v for k, v in full_terrain.items() if k in keep}

        if manifest.get("_is_v6"):
            base_id = (manifest.get("binary") or {}).get("base", {}).get("id")
            if base_id:
                with V6BaselineStore(save_path, str(base_id)) as bstore:
                    for tk in (
                        "heights", "water_depth", "gold_richness", "gold_seam_top_m",
                        "gold_seam_thickness_m", "direct_tool_contact", "disturbance",
                        "loose_depth", "moisture", "compaction", "turf",
                        "mud_plus_depth_remaining", "fracture", "cut_face_strength",
                        "rut_depth", "material_ids",
                    ):
                        if not terrain.get(tk):
                            terrain[tk] = read_v6_plane(f, manifest, bstore, f"terrain.{tk}")
                    if "authored_map" in key_spans:
                        map_name = read_authored_map_name_v6(f, manifest, meta_idx)
                    base_heights = read_v6_plane(f, manifest, bstore, "authored_map.runtime_baseline_height")
            elif "authored_map" in key_spans:
                map_name = read_authored_map_name_v6(f, manifest, meta_idx)
        elif "authored_map" in key_spans:
            map_name, base_heights = read_authored_map_prefix(f, body, key_spans["authored_map"])

        if "wash_plants" in key_spans:
            raw_wp = decode_section_value(f, manifest, meta_idx, "wash_plants", raw=False)
            if isinstance(raw_wp, list):
                for i, wp in enumerate(raw_wp):
                    if not isinstance(wp, dict):
                        continue
                    xz = extract_xz_from_obj(wp)
                    if xz:
                        pos = _extract_pos3(wp)
                        wp_name = f"Wash Plant #{i + 1}"
                        for nk in ("display_name", "name", "label"):
                            if isinstance(wp.get(nk), str) and wp[nk].strip():
                                wp_name = wp[nk].strip()
                                break
                        setup_prog = float(wp.get("setup_progress") or 0.0)
                        wp_mode = str(wp.get("mode") or "unknown")
                        wash_plants.append({
                            "raw_idx": i,
                            "movable": True,
                            "move_type": "wash_plant",
                            "kind": str(wp.get("kind") or "tw2x"),
                            "stable_id": _js_safe_id(wp.get("stable_id") or 0),
                            "name": wp_name,
                            "x": round(xz[0], 2),
                            "y": round(pos[1], 2) if pos else 0.0,
                            "z": round(xz[1], 2),
                            "yaw": round(float(wp.get("yaw") or 0.0), 4),
                            "width_m": 4.2,
                            "length_m": 11.5,
                            "setup_progress": round(setup_prog, 3),
                            "deployed": (wp_mode == "set-up") or (setup_prog > 0.05),
                            "powered": bool(wp.get("powered", False)),
                            "water": round(float(wp.get("delivered_water_m3s") or 0.0), 3),
                            "mode": wp_mode,
                            "recovered_gold_g": round(float(wp.get("recovered_gold_grams") or 0.0), 1),
                            "washed_m3": round(float(wp.get("washed_bank_volume_m3") or 0.0), 1),
                            "stacked_m3": round(float(wp.get("stacked_bank_volume_m3") or 0.0), 1),
                            "power_kw": round(float(wp.get("delivered_power_kw") or 0.0), 1),
                        })

        if "bore_logs" in key_spans:
            raw_bl = decode_section_value(f, manifest, meta_idx, "bore_logs", raw=False)
            if isinstance(raw_bl, list):
                for i, bl in enumerate(raw_bl):
                    if not isinstance(bl, dict):
                        continue
                    xz = extract_xz_from_obj(bl)
                    if xz:
                        raw_flag = bl.get("flag")
                        flagged = (
                            bool(raw_flag) and not bool(raw_flag.get("removed", False))
                            if isinstance(raw_flag, dict)
                            else bool(raw_flag)
                        )
                        bore_logs.append({
                            "id": i + 1,
                            "x": round(xz[0], 2),
                            "z": round(xz[1], 2),
                            "y": round(float(bl.get("collar_ground_y", 0.0)), 2),
                            "depth": round(float(bl.get("depth_m", 0.0)), 2),
                            "finished": bool(bl.get("finished", False)),
                            "flag": flagged,
                            "gold": bl.get("gold"),
                        })

        fleet_labels: dict[str, str] = {}
        raw_af = None
        if "authored_fleet" in key_spans:
            raw_af = decode_section_value(f, manifest, meta_idx, "authored_fleet", raw=False)
            if isinstance(raw_af, dict):
                recs = raw_af.get("records", [])
                if isinstance(recs, dict):
                    recs = list(recs.values())
                if isinstance(recs, list):
                    for rec in recs:
                        if isinstance(rec, dict) and rec.get("id") and rec.get("label"):
                            fleet_labels[str(rec["id"])] = str(rec["label"])

        if "machines" in key_spans:
            raw_machines = decode_section_value(f, manifest, meta_idx, "machines", raw=False)
            active_idx = (
                decode_section_value(f, manifest, meta_idx, "active_machine", raw=False)
                if "active_machine" in key_spans
                else None
            )
            if isinstance(raw_machines, list):
                for idx, m in enumerate(raw_machines):
                    if not isinstance(m, dict) or m.get("retired"):
                        continue
                    pos = m.get("translation")
                    if isinstance(pos, (list, tuple)) and len(pos) == 3:
                        model_id = str(m.get("id") or "")
                        w_m, l_m = _machine_dimensions(model_id)
                        vehicles.append({
                            "idx": len(vehicles),
                            "raw_idx": idx,
                            "movable": True,
                            "move_type": "vehicle",
                            "name": _format_vehicle_name(m, fleet_labels, idx),
                            "model": model_id,
                            "width_m": w_m,
                            "length_m": l_m,
                            "x": round(float(pos[0]), 2),
                            "y": round(float(pos[1]), 2),
                            "z": round(float(pos[2]), 2),
                            "heading": round(float(m.get("heading") or 0.0), 4),
                            "fuel": round(float(m.get("fuel_fraction") or 0.0) * 100.0),
                            "payload_m3": round(float(m.get("payload_m3") or 0.0), 2),
                            "parking_brake": bool(m.get("parking_brake", False)),
                            "active": idx == active_idx,
                        })
        elif isinstance(raw_af, dict):
            recs = raw_af.get("records", [])
            if isinstance(recs, dict):
                recs = list(recs.values())
            if isinstance(recs, list):
                for i, rec in enumerate(recs):
                    if not isinstance(rec, dict) or not rec.get("owned", True):
                        continue
                    rs = rec.get("runtimeState")
                    xz = extract_xz_from_obj(rs if isinstance(rs, dict) else rec)
                    if xz:
                        model_id = str(rec.get("prototypeId") or "")
                        w_m, l_m = _machine_dimensions(model_id)
                        vehicles.append({
                            "idx": len(vehicles),
                            "name": extract_label_from_obj(rec, f"Vehicle #{i + 1}"),
                            "model": model_id,
                            "width_m": w_m,
                            "length_m": l_m,
                            "x": round(xz[0], 2),
                            "y": 0.0,
                            "z": round(xz[1], 2),
                            "heading": 0.0,
                            "fuel": 100,
                            "payload_m3": round(float(rec.get("payload_m3") or 0.0), 2),
                            "parking_brake": bool(rec.get("parking_brake", False)),
                            "active": bool(rec.get("active", False)),
                        })

        if "world_tools" in key_spans:
            wt = decode_section_value(f, manifest, meta_idx, "world_tools", raw=False)
            if isinstance(wt, dict):
                seen_sheet_ids: set[int] = set()
                sp_wt = wt.get("sheet_piling")
                if isinstance(sp_wt, dict):
                    for sheet in sp_wt.get("sheets") or []:
                        if not isinstance(sheet, dict):
                            continue
                        sid = int(sheet.get("stable_id") or 0)
                        seen_sheet_ids.add(sid)
                        pos = _extract_pos3(sheet)
                        sx = sheet.get("x") if sheet.get("x") is not None else (pos[0] if pos else None)
                        sz = sheet.get("z") if sheet.get("z") is not None else (pos[2] if pos else None)
                        if sx is None or sz is None:
                            continue
                        sy = sheet.get("ground_y") if sheet.get("ground_y") is not None else (pos[1] if pos else 0.0)
                        add_structure(
                            category="sheet_piling",
                            kind="sheet-piling",
                            name=f"Sheet Piling #{sid}",
                            x=float(sx),
                            y=float(sy or 0.0),
                            z=float(sz),
                            yaw=float(sheet.get("angle") or 0.0),
                            width_m=1.0,
                            length_m=0.32,
                            stable_id=sid,
                            info=[
                                ["Mode", str(sheet.get("mode") or "installed")],
                                ["Driven Depth", f"{float(sheet.get('driven_depth_m') or 0.0):.2f} m"],
                            ],
                        )

                for p in wt.get("placed") or []:
                    if not isinstance(p, dict):
                        continue
                    slot = str(p.get("slot") or "")
                    pos = _extract_pos3(p)
                    if not pos:
                        continue
                    sid = int(p.get("stable_id") or 0)
                    heading = float(p.get("heading") or 0.0)
                    if slot == "pole":
                        marker_poles.append({
                            "stable_id": _js_safe_id(sid),
                            "x": round(pos[0], 2),
                            "y": round(pos[1], 2),
                            "z": round(pos[2], 2),
                            "heading": round(heading, 3),
                        })
                    elif slot == "sheet-piling":
                        if sid not in seen_sheet_ids:
                            seen_sheet_ids.add(sid)
                            add_structure(
                                category="sheet_piling",
                                kind="sheet-piling",
                                name=f"Sheet Piling #{sid}",
                                x=pos[0],
                                y=pos[1],
                                z=pos[2],
                                yaw=heading,
                                width_m=1.0,
                                length_m=0.32,
                                stable_id=sid,
                                info=[["Mode", "placed"]],
                            )
                    elif slot and slot not in ("pole", "sheet-piling", "pump", "hose", "cable"):
                        l_m = 0.35 if any(w in slot.lower() for w in ("barrier", "fence")) else 2.4
                        add_structure(
                            category="building",
                            kind=slot,
                            name=f"{slot.replace('-', ' ').title()} #{sid}",
                            x=pos[0],
                            y=pos[1],
                            z=pos[2],
                            yaw=heading,
                            width_m=2.4,
                            length_m=l_m,
                            stable_id=sid,
                            info=[["Slot", slot]],
                        )

                for m in wt.get("markings") or []:
                    if isinstance(m, dict):
                        pos = _extract_pos3(m)
                        if pos:
                            markings.append({
                                "x": round(pos[0], 2),
                                "z": round(pos[2], 2),
                                "r": round(float(m.get("radius_m", 0.32)), 2),
                            })

                for h in wt.get("water_hoses") or []:
                    if not isinstance(h, dict):
                        continue
                    pts = _downsample_xz_points(h.get("nodes") or [])
                    if pts:
                        water_hoses.append({
                            "stable_id": _js_safe_id(h.get("stable_id") or 0),
                            "role": str(h.get("role") or ""),
                            "pump_id": h.get("pump_id"),
                            "points": pts,
                        })

                for cab in wt.get("power_cables") or []:
                    if not isinstance(cab, dict):
                        continue
                    pts = _downsample_xz_points(cab.get("nodes") or cab.get("points") or [])
                    if pts:
                        power_cables.append({
                            "stable_id": _js_safe_id(cab.get("stable_id") or 0),
                            "points": pts,
                        })

                for wp_idx, wpump in enumerate(wt.get("water_pumps") or []):
                    if not isinstance(wpump, dict):
                        continue
                    pos = _extract_pos3(wpump)
                    if not pos:
                        continue
                    dims = wpump.get("dimensions_m")
                    w_m = round(float(dims[0]), 2) if isinstance(dims, (list, tuple)) and len(dims) >= 1 else 2.0
                    l_m = round(float(dims[2]), 2) if isinstance(dims, (list, tuple)) and len(dims) >= 3 else 3.6
                    yaw = _quat_yaw(wpump.get("quaternion_xyzw"), wpump.get("yaw", 0.0))
                    water_pumps.append({
                        "raw_idx": wp_idx,
                        "movable": True,
                        "move_type": "water_pump",
                        "stable_id": _js_safe_id(wpump.get("stable_id") or 0),
                        "kind": str(wpump.get("kind") or "pump"),
                        "status": str(wpump.get("status") or ""),
                        "switch_on": bool(wpump.get("switch_on", False)),
                        "flow_m3s": round(float(wpump.get("flow_m3s") or 0.0), 3),
                        "transferred_m3": round(float(wpump.get("transferred_m3") or 0.0), 1),
                        "x": round(pos[0], 2),
                        "y": round(pos[1], 2),
                        "z": round(pos[2], 2),
                        "width_m": w_m,
                        "length_m": l_m,
                        "yaw": yaw,
                    })

                for fm in wt.get("forms") or []:
                    if not isinstance(fm, dict):
                        continue
                    fp = _resolve_footprint(fm, 3.0, 3.0)
                    if not fp:
                        continue
                    cx, cy, cz, w_m, l_m, poly = fp
                    sid = int(fm.get("stable_id") or 0)
                    cured = bool(fm.get("cured", False))
                    stripped = bool(fm.get("stripped", False))
                    vol = round(float(fm.get("concrete_volume_m3") or 0.0), 2)
                    tiers = fm.get("tiers")
                    tiers_str = str(len(tiers)) if isinstance(tiers, (list, tuple)) else str(tiers if tiers is not None else "—")
                    add_structure(
                        category="brick",
                        kind="concrete-form",
                        name="Concrete Form (Cured)" if cured else "Concrete Formwork",
                        x=cx,
                        y=cy,
                        z=cz,
                        yaw=_quat_yaw(fm.get("quaternion_xyzw"), fm.get("yaw", 0.0)),
                        width_m=w_m,
                        length_m=l_m,
                        stable_id=sid,
                        polygon=poly,
                        info=[
                            ["Volume", f"{vol} m³"],
                            ["Tiers", tiers_str],
                            ["Cured", "Yes" if cured else "No"],
                            ["Stripped", "Yes" if stripped else "No"],
                        ],
                    )

                for g_idx, gen in enumerate(wt.get("generators") or []):
                    if not isinstance(gen, dict):
                        continue
                    pos = _extract_pos3(gen)
                    if not pos:
                        continue
                    sid = int(gen.get("stable_id") or 0)
                    dims = gen.get("dimensions_m")
                    w_m = float(dims[0]) if isinstance(dims, (list, tuple)) and len(dims) >= 1 else 1.6
                    l_m = float(dims[2]) if isinstance(dims, (list, tuple)) and len(dims) >= 3 else 2.8
                    gen_info = []
                    if "running" in gen or "switch_on" in gen:
                        on = bool(gen.get("running") if "running" in gen else gen.get("switch_on"))
                        gen_info.append(["Running", "Yes" if on else "No"])
                    kw = gen.get("power_kw") if gen.get("power_kw") is not None else gen.get("output_kw")
                    if kw is not None:
                        gen_info.append(["Output", f"{float(kw):.1f} kW"])
                    if gen.get("fuel_liters") is not None:
                        gen_info.append(["Fuel", f"{float(gen.get('fuel_liters') or 0.0):.1f} L"])
                    elif gen.get("fuel_fraction") is not None:
                        gen_info.append(["Fuel", f"{float(gen.get('fuel_fraction') or 0.0) * 100.0:.0f}%"])
                    add_structure(
                        category="equipment",
                        kind="generator",
                        name=f"Generator #{sid}",
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=_quat_yaw(gen.get("quaternion_xyzw"), gen.get("yaw", 0.0)),
                        width_m=w_m,
                        length_m=l_m,
                        stable_id=sid,
                        info=gen_info,
                        movable=True,
                        move_type="generator",
                        raw_idx=g_idx,
                    )

        if "site_props" in key_spans:
            sp = decode_section_value(f, manifest, meta_idx, "site_props", raw=False)
            if isinstance(sp, dict):
                if isinstance(sp.get("pipes"), dict):
                    pipes = sp["pipes"]
                    for p in pipes.get("pallets") or []:
                        if isinstance(p, dict) and isinstance(p.get("position"), (list, tuple)) and len(p["position"]) == 3:
                            goods = str(p.get("goods") or "unknown")
                            is_pipe = "pipe" in goods.lower()
                            pallets.append({
                                "stable_id": _js_safe_id(p["stable_id"]),
                                "category": "pipe" if is_pipe else "supply",
                                "goods": goods,
                                "label": "Pipe Pallet" if is_pipe else f"Pallet ({goods})",
                                "detail": "strapped" if p.get("strapped") else "empty",
                                "x": round(float(p["position"][0]), 2),
                                "y": round(float(p["position"][1]), 2),
                                "z": round(float(p["position"][2]), 2),
                            })
                    _piece_specs = {
                        "concrete-block-long": (0.8, 1.6, "Concrete Brick Block (8-Pin)"),
                        "concrete-block-square": (0.8, 0.8, "Concrete Brick Block (4-Pin)"),
                        "junction-box": (1.6, 1.6, "Pipe Junction Box"),
                    }
                    for pc_idx, pc in enumerate(pipes.get("pieces") or []):
                        if not isinstance(pc, dict):
                            continue
                        pos = pc.get("position")
                        if not (isinstance(pos, (list, tuple)) and len(pos) == 3):
                            continue
                        pc_kind = str(pc.get("kind") or "pipe")
                        if pc_kind == "pallet-load":
                            load = pc.get("load") if isinstance(pc.get("load"), dict) else {}
                            goods = str(load.get("goods") or "cargo")
                            slots = load.get("slots")
                            is_pipe = "pipe" in goods.lower()
                            pallets.append({
                                "stable_id": _js_safe_id(pc["stable_id"]),
                                "category": "pipe" if is_pipe else "supply",
                                "goods": goods,
                                "label": "Pipe Pallet Load" if is_pipe else f"Pallet Load ({goods})",
                                "detail": f"{slots} slots" if slots is not None else "loaded",
                                "x": round(float(pos[0]), 2),
                                "y": round(float(pos[1]), 2),
                                "z": round(float(pos[2]), 2),
                            })
                        elif pc_kind == "pipe":
                            sid = int(pc.get("stable_id", 0))
                            sid_short = (sid & 0xFFFFFFFF) if (sid >> 32) == 0x50495045 else sid
                            mat = str(pc.get("material") or "concrete").strip().lower()
                            mat_lbl = "Steel" if mat == "steel" else "Concrete"
                            raw_joints = pc.get("joints") or []
                            pipes_list.append({
                                "raw_idx": pc_idx,
                                "movable": True,
                                "move_type": "pipe",
                                "stable_id": _js_safe_id(sid),
                                "name": f"{mat_lbl} Pipe #{sid_short}",
                                "kind": pc_kind,
                                "material": mat,
                                "x": round(float(pos[0]), 2),
                                "y": round(float(pos[1]), 2),
                                "z": round(float(pos[2]), 2),
                                "yaw": round(float(pc.get("yaw", 0.0)), 4),
                                "pitch": round(float(pc.get("pitch", 0.0)), 4),
                                "width_m": 0.8,
                                "length_m": 2.4,
                                "joints_connected": sum(1 for j in raw_joints if j is not None),
                                "joints": [
                                    _js_safe_id(j["piece"]) if isinstance(j, dict) and j.get("piece") is not None else None
                                    for j in raw_joints[:2]
                                ],
                            })
                        else:
                            pw, pl, pname = _piece_specs.get(
                                pc_kind,
                                (1.2, 1.2, pc_kind.replace("-", " ").title() or "Concrete Block"),
                            )
                            joints_conn = sum(1 for j in (pc.get("joints") or []) if j is not None)
                            add_structure(
                                category="brick",
                                kind=pc_kind,
                                name=pname,
                                x=float(pos[0]),
                                y=float(pos[1]),
                                z=float(pos[2]),
                                yaw=float(pc.get("yaw") or 0.0),
                                width_m=pw,
                                length_m=pl,
                                stable_id=int(pc.get("stable_id") or 0),
                                info=[
                                    ["Material", str(pc.get("material") or "concrete")],
                                    ["Joints", str(joints_conn)],
                                ],
                            )
                sb = sp.get("sewer_box")
                if isinstance(sb, dict):
                    sb_pos = _extract_pos3(sb)
                    if sb_pos:
                        add_structure(
                            category="brick",
                            kind="sewer-box",
                            name="Sewer Box",
                            x=sb_pos[0],
                            y=sb_pos[1],
                            z=sb_pos[2],
                            yaw=_quat_yaw(sb.get("quaternion_xyzw"), sb.get("yaw", 0.0)),
                            width_m=2.4,
                            length_m=2.4,
                            stable_id=int(sb.get("stable_id") or 0),
                        )

        if "gold_cleanup" in key_spans:
            gc = decode_section_value(f, manifest, meta_idx, "gold_cleanup", raw=False)
            if isinstance(gc, dict):
                for gp in gc.get("pallets") or []:
                    if isinstance(gp, dict) and isinstance(gp.get("position"), (list, tuple)) and len(gp["position"]) == 3:
                        conc = gp.get("concentrate") if isinstance(gp.get("concentrate"), dict) else {}
                        gold_g = round(float(conc.get("gold_grams", 0.0)), 1)
                        pallets.append({
                            "stable_id": _js_safe_id(gp["stable_id"]),
                            "category": "gold",
                            "goods": "gold-concentrate",
                            "label": "Gold Concentrate Pallet",
                            "detail": f"{gold_g:,.1f} g gold",
                            "gold_grams": gold_g,
                            "x": round(float(gp["position"][0]), 2),
                            "y": round(float(gp["position"][1]), 2),
                            "z": round(float(gp["position"][2]), 2),
                        })
                for r_idx, r in enumerate(gc.get("gold_rooms") or []):
                    if not isinstance(r, dict):
                        continue
                    pos = _extract_pos3(r)
                    if not pos:
                        continue
                    yaw = _quat_yaw(r.get("quaternion_xyzw"), r.get("yaw") if r.get("yaw") is not None else r.get("heading", 0.0))
                    add_structure(
                        category="gold_room",
                        kind="gold-room",
                        name="Gold Room",
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=2.6,
                        length_m=6.2,
                        stable_id=int(r.get("stable_id") or 0),
                        info=[["Sleeping", "Yes" if r.get("sleeping") else "No"]],
                        movable=True,
                        move_type="gold_room",
                        raw_idx=r_idx,
                    )
                for t_idx, t in enumerate(gc.get("tables") or []):
                    if not isinstance(t, dict):
                        continue
                    pos = _extract_pos3(t)
                    if not pos:
                        continue
                    t_kind = str(t.get("kind") or t.get("table_kind") or t.get("type") or "Table")
                    is_tent = "tent" in t_kind.lower()
                    jar = t.get("jar") if isinstance(t.get("jar"), dict) else {}
                    jar_g = round(float(jar.get("gold_grams") or 0.0), 1)
                    yaw = _quat_yaw(t.get("quaternion_xyzw"), t.get("yaw") if t.get("yaw") is not None else t.get("heading", 0.0))
                    add_structure(
                        category="gold_room",
                        kind=f"gold-table-{t_kind.lower()}",
                        name=f"Gold Table ({t_kind})",
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=3.6 if is_tent else 2.2,
                        length_m=3.6 if is_tent else 3.2,
                        stable_id=int(t.get("stable_id") or 0),
                        info=[
                            ["Washing", "Yes" if t.get("washing") else "No"],
                            ["Jar Gold", f"{jar_g:,.1f} g"],
                        ],
                        movable=True,
                        move_type="gold_table",
                        raw_idx=t_idx,
                    )

        if "tracked_conveyors" in key_spans:
            tc = decode_section_value(f, manifest, meta_idx, "tracked_conveyors", raw=False)
            if isinstance(tc, dict):
                _conv_specs = {
                    "stacker": ("Tracked Stacker", 2.6, 11.0),
                    "tracked-stacker": ("Tracked Stacker", 2.6, 11.0),
                    "crusher": ("Rock Crusher", 3.2, 10.5),
                    "rock-crusher": ("Rock Crusher", 3.2, 10.5),
                    "small-conveyor": ("Small Conveyor", 1.8, 6.5),
                    "conveyor": ("Small Conveyor", 1.8, 6.5),
                }
                for c_idx, conv in enumerate(tc.get("conveyors") or []):
                    if not isinstance(conv, dict):
                        continue
                    pos = _extract_pos3(conv)
                    if not pos:
                        continue
                    ckind = str(conv.get("kind") or "conveyor")
                    ckey = ckind.lower()
                    if ckey in _conv_specs:
                        cname, cw, cl = _conv_specs[ckey]
                    elif "crusher" in ckey:
                        cname, cw, cl = ("Rock Crusher", 3.2, 10.5)
                    elif "stacker" in ckey:
                        cname, cw, cl = ("Tracked Stacker", 2.6, 11.0)
                    else:
                        cname, cw, cl = ("Small Conveyor" if "small" in ckey else ckind.replace("-", " ").title(), 1.8, 6.5)
                    yaw = float(conv.get("heading") if conv.get("heading") is not None else _quat_yaw(conv.get("quaternion_xyzw"), conv.get("yaw", 0.0)))
                    boom = (
                        conv.get("boom_lift")
                        if conv.get("boom_lift") is not None
                        else (conv.get("boom_lift_deg") if conv.get("boom_lift_deg") is not None else conv.get("boomLift"))
                    )
                    fb = (
                        conv.get("feed_bank_m3")
                        if conv.get("feed_bank_m3") is not None
                        else (conv.get("feed_bank_volume_m3") if conv.get("feed_bank_volume_m3") is not None else conv.get("feedBankVolumeM3"))
                    )
                    cinfo = [["Running", "Yes" if conv.get("running") else "No"]]
                    if boom is not None:
                        cinfo.append(["Boom Lift", f"{round(float(boom), 2)}"])
                    cinfo.append(["Feed Bank", f"{round(float(fb or 0.0), 1)} m³"])
                    add_structure(
                        category="equipment",
                        kind=ckind,
                        name=cname,
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=cw,
                        length_m=cl,
                        stable_id=int(conv.get("stable_id") or conv.get("stableId") or 0),
                        info=cinfo,
                        movable=True,
                        move_type="conveyor",
                        raw_idx=c_idx,
                    )

        if "feeders" in key_spans:
            fd = decode_section_value(f, manifest, meta_idx, "feeders", raw=False)
            if isinstance(fd, dict):
                for fe_idx, fe in enumerate(fd.get("feeders") or []):
                    if not isinstance(fe, dict):
                        continue
                    pos = _extract_pos3(fe)
                    if not pos:
                        continue
                    fkind = str(fe.get("kind") or "feeder")
                    fname = fkind.replace("-", " ").title() if fkind != "feeder" else "Feeder"
                    yaw = float(fe.get("heading") if fe.get("heading") is not None else _quat_yaw(fe.get("quaternion_xyzw"), fe.get("yaw", 0.0)))
                    finfo = []
                    if fe.get("running") is not None:
                        finfo.append(["Running", "Yes" if fe.get("running") else "No"])
                    hop = fe.get("hopper_m3") if fe.get("hopper_m3") is not None else fe.get("feed_bank_m3")
                    if hop is not None:
                        finfo.append(["Hopper", f"{round(float(hop or 0.0), 1)} m³"])
                    add_structure(
                        category="equipment",
                        kind=fkind,
                        name=fname,
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=2.8,
                        length_m=5.5,
                        stable_id=int(fe.get("stable_id") or 0),
                        info=finfo,
                        movable=True,
                        move_type="feeder",
                        raw_idx=fe_idx,
                    )

        if "mobile_trommels" in key_spans:
            mt = decode_section_value(f, manifest, meta_idx, "mobile_trommels", raw=False)
            if isinstance(mt, dict):
                for tr_idx, tr in enumerate(mt.get("trommels") or []):
                    if not isinstance(tr, dict):
                        continue
                    pos = _extract_pos3(tr)
                    if not pos:
                        continue
                    tkind = str(tr.get("kind") or "mobile-trommel")
                    tname = str(tr.get("display_name") or tr.get("name") or tkind.replace("-", " ").title())
                    yaw = float(tr.get("heading") if tr.get("heading") is not None else _quat_yaw(tr.get("quaternion_xyzw"), tr.get("yaw", 0.0)))
                    tinfo = []
                    if tr.get("mode") is not None:
                        tinfo.append(["Mode", str(tr.get("mode"))])
                    if tr.get("powered") is not None:
                        tinfo.append(["Powered", "Yes" if tr.get("powered") else "No"])
                    if tr.get("recovered_gold_grams") is not None:
                        tinfo.append(["Gold", f"{float(tr.get('recovered_gold_grams') or 0.0):,.1f} g"])
                    add_structure(
                        category="equipment",
                        kind=tkind,
                        name=tname,
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=2.8,
                        length_m=9.5,
                        stable_id=int(tr.get("stable_id") or 0),
                        info=tinfo,
                        movable=True,
                        move_type="trommel",
                        raw_idx=tr_idx,
                    )

        if "low_loaders" in key_spans:
            ll = decode_section_value(f, manifest, meta_idx, "low_loaders", raw=False)
            if isinstance(ll, dict):
                for tl_idx, tl in enumerate(ll.get("trailers") or []):
                    if not isinstance(tl, dict):
                        continue
                    deck_pose = tl.get("deck_pose") if isinstance(tl.get("deck_pose"), dict) else {}
                    pos = _extract_pos3(deck_pose) or _extract_pos3(tl, keys=("authored_translation", "translation", "position"))
                    if not pos:
                        continue
                    tkind = str(tl.get("kind") or "trailer")
                    tname = tkind.replace("-", " ").title()
                    is_small = "generator" in tkind.lower() or "fuel" in tkind.lower()
                    w_m, l_m = (2.5, 5.6) if is_small else (3.0, 12.5)
                    yaw = float(
                        tl.get("heading")
                        if tl.get("heading") is not None
                        else deck_pose.get("heading", _quat_yaw(deck_pose.get("quaternion_xyzw") or tl.get("quaternion_xyzw"), tl.get("yaw", 0.0)))
                    )
                    tl_info = []
                    if tl.get("mode") is not None:
                        tl_info.append(["Mode", str(tl.get("mode"))])
                    fl = (
                        tl.get("fuel_litres")
                        if tl.get("fuel_litres") is not None
                        else (tl.get("fuel_liters") if tl.get("fuel_liters") is not None else tl.get("fuel_l"))
                    )
                    if fl is not None:
                        tl_info.append(["Fuel L", f"{float(fl or 0.0):.1f}"])
                    gval = (
                        tl.get("generator_status")
                        if tl.get("generator_status") is not None
                        else (
                            tl.get("generator_on")
                            if tl.get("generator_on") is not None
                            else (tl.get("generator") if tl.get("generator") is not None else tl.get("has_generator"))
                        )
                    )
                    if isinstance(gval, bool):
                        tl_info.append(["Generator", "Yes" if gval else "No"])
                    elif gval is not None:
                        tl_info.append(["Generator", str(gval)])
                    add_structure(
                        category="equipment",
                        kind=tkind,
                        name=tname,
                        x=pos[0],
                        y=pos[1],
                        z=pos[2],
                        yaw=yaw,
                        width_m=w_m,
                        length_m=l_m,
                        stable_id=int(tl.get("stable_id") or 0),
                        info=tl_info,
                        movable=True,
                        move_type="trailer",
                        raw_idx=tl_idx,
                    )

        if "bridge_components" in key_spans:
            bc = decode_section_value(f, manifest, meta_idx, "bridge_components", raw=False)
            if isinstance(bc, dict):
                for key_name, kind_lbl, disp_lbl, def_w, def_l in (
                    ("beams", "bridge-beam", "Bridge Beam", 0.8, 6.0),
                    ("plates", "bridge-plate", "Bridge Plate", 3.0, 3.0),
                ):
                    for item in bc.get(key_name) or []:
                        if not isinstance(item, dict):
                            continue
                        fp = _resolve_footprint(item, def_w, def_l)
                        if not fp:
                            continue
                        cx, cy, cz, w_m, l_m, poly = fp
                        sid = int(item.get("stable_id") or 0)
                        yaw = _quat_yaw(item.get("quaternion_xyzw"), item.get("yaw") if item.get("yaw") is not None else item.get("heading", 0.0))
                        add_structure(
                            category="brick",
                            kind=kind_lbl,
                            name=f"{disp_lbl} #{sid}" if sid else disp_lbl,
                            x=cx,
                            y=cy,
                            z=cz,
                            yaw=yaw,
                            width_m=w_m,
                            length_m=l_m,
                            stable_id=sid,
                            polygon=poly,
                        )

        if "demolition" in key_spans:
            demo = decode_section_value(f, manifest, meta_idx, "demolition", raw=False)
            if isinstance(demo, dict):
                for bld in demo.get("buildings") or []:
                    if not isinstance(bld, dict):
                        continue
                    fp = _resolve_footprint(bld, 6.0, 6.0)
                    if not fp:
                        continue
                    cx, cy, cz, w_m, l_m, poly = fp
                    sid = int(bld.get("stable_id") or bld.get("id") or 0)
                    bkind = str(bld.get("kind") or bld.get("archetype") or "demolition-building")
                    bname = str(bld.get("name") or bld.get("display_name") or bkind.replace("-", " ").title())
                    yaw = _quat_yaw(bld.get("quaternion_xyzw"), bld.get("yaw") if bld.get("yaw") is not None else bld.get("heading", 0.0))
                    binfo = []
                    if "demolished" in bld:
                        binfo.append(["Demolished", "Yes" if bld.get("demolished") else "No"])
                    if "intact" in bld:
                        binfo.append(["Intact", "Yes" if bld.get("intact") else "No"])
                    add_structure(
                        category="building",
                        kind=bkind,
                        name=bname,
                        x=cx,
                        y=cy,
                        z=cz,
                        yaw=yaw,
                        width_m=w_m,
                        length_m=l_m,
                        stable_id=sid,
                        polygon=poly,
                        info=binfo,
                    )

        water_sources: list[dict] = []
        if "water_v2" in key_spans:
            raw_w2 = decode_section_value(f, manifest, meta_idx, "water_v2", raw=False)
            if isinstance(raw_w2, dict):
                inland_n = 0
                ocean_n = 0
                for idx, src in enumerate(raw_w2.get("sources") or []):
                    if not isinstance(src, dict):
                        continue
                    pos = src.get("position")
                    if not isinstance(pos, (list, tuple)) or len(pos) < 2:
                        continue
                    sx, sz = float(pos[0]), float(pos[1])
                    rad = float(src.get("radiusM") or 0.0)
                    flow = float(src.get("flowM3PerSecond") or 0.0)
                    max_y = float(src.get("maximumSurfaceM") or 0.0)
                    is_ocean = abs(sz) >= 350.0 and max_y <= -1.0 and rad >= 8.0
                    if is_ocean:
                        ocean_n += 1
                        label = f"Ocean Source #{ocean_n}"
                    else:
                        inland_n += 1
                        label = f"Water Source #{inland_n} (Inland)"
                    water_sources.append({
                        "raw_idx": idx,
                        "name": label,
                        "source_kind": "ocean" if is_ocean else "inland",
                        "x": round(sx, 2),
                        "z": round(sz, 2),
                        "radius_m": round(rad, 2),
                        "flow_m3s": round(flow, 4),
                        "max_surface_m": round(max_y, 2),
                        "enabled": flow > 1e-6,
                        "default_flow_m3s": 40.0 if is_ocean else 0.8,
                    })

    meta["_water_sources"] = water_sources
    meta["_structures"] = structures
    meta["_power_cables"] = power_cables
    return (
        meta, map_name, terrain, base_heights, wash_plants, bore_logs,
        vehicles, marker_poles, markings, pipes_list, water_hoses, water_pumps, pallets,
    )


def _max_stable_id_in(obj) -> int:
    best = 0
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("stable_id", "stableId") and isinstance(v, int):
                best = max(best, v)
            else:
                best = max(best, _max_stable_id_in(v))
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            best = max(best, _max_stable_id_in(item))
    return best


def run_save_backup(script_path: Path | None = None) -> dict:
    """Run the optional external PowerShell backup script if configured; otherwise skip cleanly."""
    eff_script = script_path if script_path is not None else ACTIVE_RUNTIME_CONFIG.get("backup_script")
    if eff_script is None:
        return {
            "ok": True,
            "skipped": True,
            "reason": "No external backup script configured (using built-in editor-backups/).",
        }
    eff_script = Path(eff_script)
    if not eff_script.is_file():
        raise RuntimeError(
            f"Backup script not found: {eff_script}. "
            f"Update 'backup_script' in {CONFIG_FILENAME} or leave it blank to use built-in editor-backups/."
        )
    shell_exe = ACTIVE_RUNTIME_CONFIG.get("backup_shell") or detect_default_backup_shell()
    if not shell_exe:
        raise RuntimeError(
            "No PowerShell executable found to run backup_script. "
            f"Set 'backup_shell' in {CONFIG_FILENAME} or leave 'backup_script' blank."
        )
    cmd = [
        shell_exe,
        "-NoProfile",
        "-ExecutionPolicy",
        "Bypass",
        "-File",
        str(eff_script),
    ]
    proc = subprocess.run(cmd, input="\n", text=True, capture_output=True, timeout=180)
    parts = [p.strip() for p in (proc.stdout, proc.stderr) if p and p.strip()]
    output = "\n".join(parts)
    if proc.returncode != 0:
        raise RuntimeError(f"Backup failed (exit {proc.returncode}): {output or 'no output'}")
    if output:
        print(f"[backup] {output}")
    return {"ok": True, "output": output}


def run_pre_write_backups(backup_src: Path, run_backup: bool = True) -> dict:
    """Run optional external backup script plus built-in slots/editor-backups/ snapshot."""
    if not run_backup:
        return {"ok": True, "skipped": True}
    info = run_save_backup()
    ed_bak = se.create_editor_backup(backup_src) if Path(backup_src).is_file() else None
    if ed_bak:
        return {**info, "editor_backup": ed_bak}
    return info


def export_marker_poles_to_save(
    source_save: Path,
    target_save: Path,
    poles_req: list[dict],
    terrain_ctx: dict,
    run_backup: bool = True,
) -> dict:
    """
    Append new slot='pole' entries to world_tools in target_save (in-place or
    to an alternate slot), snapped to live terrain height, preserving all other
    data and sections after running a pre-write backup.
    """
    if not isinstance(poles_req, list) or not (1 <= len(poles_req) <= 500):
        raise ValueError("poles must be a non-empty list of at most 500 pole coordinates.")

    heights = terrain_ctx["heights"]
    width = int(terrain_ctx["width"])
    size_m = float(terrain_ctx["size_m"])
    cell_m = float(terrain_ctx["cell_m"])
    row_major_z = bool(terrain_ctx["row_major_z"])
    half = size_m / 2.0

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = read_latest_commit(f)
        meta_idx = load_metadata_index(f, manifest)
        key_spans = meta_idx["spans"]
        if "world_tools" not in key_spans:
            raise ValueError("world_tools key not found in source save.")
        wt_raw = read_section_raw(f, manifest, meta_idx, "world_tools", verify_hash=True)

    # Locate exact byte spans of revision, next_stable_id, and placed in wt_raw.
    up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    up.feed(wt_raw)
    if up.unpack() != "world_tools":
        raise ValueError("Unexpected chunk key while parsing world_tools.")
    n_fields = up.read_map_header()
    spans = {}
    wt_dict = {}
    for _ in range(n_fields):
        fk = up.unpack()
        vs = up.tell()
        fv = up.unpack()
        ve = up.tell()
        wt_dict[fk] = fv
        if fk in ("revision", "next_stable_id", "placed"):
            spans[fk] = (vs, ve, fv)

    if len(spans) != 3 or not isinstance(spans["placed"][2], list):
        raise ValueError("Missing expected fields (revision, next_stable_id, placed) in world_tools.")

    rev_s, rev_e, rev_val = spans["revision"]
    nsid_s, nsid_e, nsid_val = spans["next_stable_id"]
    pl_s, pl_e, orig_placed = spans["placed"]

    next_id = max(int(nsid_val), _max_stable_id_in(wt_dict) + 1)
    added_poles = []
    new_placed = list(orig_placed)
    for idx, req in enumerate(poles_req):
        if not isinstance(req, dict) or "x" not in req or "z" not in req:
            raise ValueError(f"Invalid pole entry at index {idx}.")
        wx = max(-half, min(half, float(req["x"])))
        wz = max(-half, min(half, float(req["z"])))
        wy = sample_height_bilerp(heights, width, size_m, cell_m, wx, wz, row_major_z)
        heading = float(req.get("heading", 0.0))
        sid = next_id + idx
        pole_entry = {
            "stable_id": sid,
            "slot": "pole",
            "position": [wx, wy, wz],
            "heading": heading,
            "endpoint": None,
            "active": False,
        }
        new_placed.append(pole_entry)
        added_poles.append({
            "stable_id": sid,
            "x": round(wx, 2),
            "y": round(wy, 2),
            "z": round(wz, 2),
            "heading": round(heading, 3),
        })

    new_revision = int(rev_val) + 1
    new_next_stable_id = next_id + len(added_poles)

    # Splice replacements in descending byte offset order to preserve untouched fields bit-exact.
    splices = sorted([
        (rev_s, rev_e, msgpack.packb(new_revision, use_bin_type=True)),
        (nsid_s, nsid_e, msgpack.packb(new_next_stable_id, use_bin_type=True)),
        (pl_s, pl_e, msgpack.packb(new_placed, use_bin_type=True, use_single_float=True)),
    ], key=lambda item: item[0], reverse=True)
    patched_wt = bytearray(wt_raw)
    for s, e, rep in splices:
        patched_wt[s:e] = rep
    new_wt_raw = bytes(patched_wt)

    verify_up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    verify_up.feed(new_wt_raw)
    if verify_up.unpack() != "world_tools":
        raise ValueError("Verification failed on repacked world_tools key.")
    check_wt = verify_up.unpack()
    if verify_up.tell() != len(new_wt_raw) or len(check_wt["placed"]) != len(orig_placed) + len(added_poles):
        raise ValueError("Verification failed on repacked world_tools payload.")

    # Run pre-write save backup before modifying any files on disk.
    backup_info = run_pre_write_backups(target_save if target_save.is_file() else source_save, run_backup=run_backup)

    # Write to tmp_path atomically by appending Zstd chunks, updated manifest, and GWCOMMIT footer.
    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    try:
        shutil.copyfile(source_save, tmp_path)
        with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = out_f.tell()
            cur_off = apply_section_replacements(
                out_f, src_f, manifest, meta_idx, {"world_tools": new_wt_raw}, cctx, cur_off
            )
            new_seq = prev_seq + 1
            write_commit_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        # Self-verify tmp_path on disk before replacing target_save.
        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after export: {v_seq} != {new_seq}")
            v_meta_idx = load_metadata_index(vf, v_man)
            v_raw = read_section_raw(vf, v_man, v_meta_idx, "world_tools", verify_hash=True)
            if v_raw != new_wt_raw:
                raise ValueError("world_tools readback mismatch after export.")

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    total_poles = sum(1 for item in new_placed if isinstance(item, dict) and item.get("slot") == "pole")
    return {
        "ok": True,
        "output_path": str(target_save),
        "added_count": len(added_poles),
        "total_poles": total_poles,
        "commit_seq": new_seq,
        "file_size_bytes": target_save.stat().st_size,
        "added_poles": added_poles,
        "backup": backup_info,
    }


def _pack_msgpack_array_header(n: int) -> bytes:
    """Encode a MessagePack array header for n items without touching element bytes."""
    if n <= 15:
        return bytes([0x90 | n])
    if n <= 0xFFFF:
        return b"\xdc" + struct.pack(">H", n)
    return b"\xdd" + struct.pack(">I", n)


def _filter_msgpack_array_bytes(arr_raw: bytes, keep_fn) -> tuple[bytes, list, list]:
    """Filter a MessagePack array slice while preserving kept elements bit-for-bit."""
    up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    up.feed(arr_raw)
    n = up.read_array_header()
    kept_bytes: list[bytes] = []
    kept_vals: list = []
    removed_vals: list = []
    for _ in range(n):
        s = up.tell()
        val = up.unpack()
        e = up.tell()
        if keep_fn(val):
            kept_bytes.append(arr_raw[s:e])
            kept_vals.append(val)
        else:
            removed_vals.append(val)
    if up.tell() != len(arr_raw):
        raise ValueError("Trailing bytes while filtering msgpack array.")
    return _pack_msgpack_array_header(len(kept_bytes)) + b"".join(kept_bytes), kept_vals, removed_vals


def _read_msgpack_map_spans(buf: bytes, expected_top_key: str | None = None) -> dict[object, tuple[int, int, object]]:
    """Return {field_key: (val_start, val_end, decoded_val)} spans within buf."""
    up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
    up.feed(buf)
    if expected_top_key is not None:
        top_key = up.unpack()
        if top_key != expected_top_key:
            raise ValueError(f"Expected top key {expected_top_key!r}, got {top_key!r}.")
    n = up.read_map_header()
    spans: dict[object, tuple[int, int, object]] = {}
    for _ in range(n):
        fk = up.unpack()
        vs = up.tell()
        fv = up.unpack()
        ve = up.tell()
        spans[fk] = (vs, ve, fv)
    if up.tell() != len(buf):
        raise ValueError("Trailing bytes while reading msgpack map spans.")
    return spans


def _refs_any_id(obj, id_set: set[int]) -> bool:
    """Return True if obj contains any integer id from id_set (excluding bool)."""
    if not id_set:
        return False
    if isinstance(obj, int) and not isinstance(obj, bool):
        return obj in id_set
    if isinstance(obj, dict):
        return any(_refs_any_id(v, id_set) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return any(_refs_any_id(item, id_set) for item in obj)
    return False


def _apply_byte_splices(raw: bytes, splices: list[tuple[int, int, bytes]]) -> bytes:
    """Apply (start, end, replacement) splices to raw in descending offset order."""
    buf = bytearray(raw)
    for s, e, rep in sorted(splices, key=lambda item: item[0], reverse=True):
        buf[s:e] = rep
    return bytes(buf)


def delete_pallets_from_save(
    source_save: Path,
    target_save: Path,
    mode: str,
    run_backup: bool = True,
) -> dict:
    """
    Surgically remove pallets ('pipe', 'supply', or 'all') from a save file,
    preserving untouched float32/float64 MessagePack bytes bit-for-bit.
    """
    if mode not in ("pipe", "supply", "all"):
        raise ValueError("mode must be 'pipe', 'supply', or 'all'.")

    with open(source_save, "rb") as f:
        manifest, _, _, _, prev_seq = read_latest_commit(f)
        meta_idx = load_metadata_index(f, manifest)
        key_spans = meta_idx["spans"]

        deleted_pallet_ids: list[int] = []
        all_removed_ids: set[int] = set()
        key_replacements: dict[str, bytes] = {}

        # A. site_props (pipes.pallets and pipes.pieces)
        if "site_props" in key_spans:
            sp_raw = read_section_raw(f, manifest, meta_idx, "site_props", verify_hash=True)
            sp_spans = _read_msgpack_map_spans(sp_raw, "site_props")
            if "pipes" in sp_spans and isinstance(sp_spans["pipes"][2], dict):
                pipes_s, pipes_e, _ = sp_spans["pipes"]
                pipes_spans = _read_msgpack_map_spans(sp_raw[pipes_s:pipes_e])
                sp_splices: list[tuple[int, int, bytes]] = []

                if "pallets" in pipes_spans:
                    pal_rel_s, pal_rel_e, _ = pipes_spans["pallets"]
                    pal_abs_s, pal_abs_e = pipes_s + pal_rel_s, pipes_s + pal_rel_e
                    new_pals_bytes, _, removed_pals = _filter_msgpack_array_bytes(
                        sp_raw[pal_abs_s:pal_abs_e],
                        lambda p: not (
                            isinstance(p, dict)
                            and (mode in ("supply", "all") or "pipe" in str(p.get("goods", "")).lower())
                        ),
                    )
                    if removed_pals:
                        for p in removed_pals:
                            sid = int(p["stable_id"])
                            deleted_pallet_ids.append(sid)
                            all_removed_ids.add(sid)
                        sp_splices.append((pal_abs_s, pal_abs_e, new_pals_bytes))

                if "pieces" in pipes_spans:
                    pc_rel_s, pc_rel_e, _ = pipes_spans["pieces"]
                    pc_abs_s, pc_abs_e = pipes_s + pc_rel_s, pipes_s + pc_rel_e

                    def _keep_piece(pc) -> bool:
                        if not isinstance(pc, dict):
                            return True
                        mounted_on_deleted = _refs_any_id(pc.get("pallet"), all_removed_ids)
                        load_goods = str(
                            (pc.get("load") or {}).get("goods", "")
                            if isinstance(pc.get("load"), dict)
                            else ""
                        ).lower()
                        is_matching_load = (
                            pc.get("kind") == "pallet-load"
                            and (mode in ("supply", "all") or "pipe" in load_goods)
                        )
                        return not (mounted_on_deleted or is_matching_load)

                    new_pcs_bytes, _, removed_pcs = _filter_msgpack_array_bytes(
                        sp_raw[pc_abs_s:pc_abs_e],
                        _keep_piece,
                    )
                    if removed_pcs:
                        for pc in removed_pcs:
                            sid = int(pc["stable_id"])
                            all_removed_ids.add(sid)
                            if pc.get("kind") == "pallet-load":
                                deleted_pallet_ids.append(sid)
                        sp_splices.append((pc_abs_s, pc_abs_e, new_pcs_bytes))

                if sp_splices:
                    new_sp_raw = _apply_byte_splices(sp_raw, sp_splices)
                    _read_msgpack_map_spans(new_sp_raw, "site_props")
                    key_replacements["site_props"] = new_sp_raw

        # B. gold_cleanup (ONLY if mode == "all")
        if mode == "all" and "gold_cleanup" in key_spans:
            gc_raw = read_section_raw(f, manifest, meta_idx, "gold_cleanup", verify_hash=True)
            gc_spans = _read_msgpack_map_spans(gc_raw, "gold_cleanup")
            gc_splices: list[tuple[int, int, bytes]] = []

            if "pallets" in gc_spans:
                gp_s, gp_e, _ = gc_spans["pallets"]
                new_gp_bytes, _, removed_gp = _filter_msgpack_array_bytes(gc_raw[gp_s:gp_e], lambda _: False)
                if removed_gp:
                    for gp in removed_gp:
                        sid = int(gp["stable_id"])
                        deleted_pallet_ids.append(sid)
                        all_removed_ids.add(sid)
                    gc_splices.append((gp_s, gp_e, new_gp_bytes))

            if "carried_pallet" in gc_spans and gc_spans["carried_pallet"][2] is not None:
                cp_s, cp_e, cp_val = gc_spans["carried_pallet"]
                if isinstance(cp_val, dict) and "stable_id" in cp_val:
                    sid = int(cp_val["stable_id"])
                    deleted_pallet_ids.append(sid)
                    all_removed_ids.add(sid)
                gc_splices.append((cp_s, cp_e, b"\xc0"))

            if "tables" in gc_spans and isinstance(gc_spans["tables"][2], list):
                tb_s, tb_e, tb_list = gc_spans["tables"]
                if any(isinstance(t, dict) and t.get("loaded_pallet") is not None for t in tb_list):
                    tb_up = msgpack.Unpacker(raw=False, use_list=True, strict_map_key=False, max_buffer_size=0)
                    tb_up.feed(gc_raw[tb_s:tb_e])
                    n_tables = tb_up.read_array_header()
                    for _ in range(n_tables):
                        es = tb_up.tell()
                        t_val = tb_up.unpack()
                        ee = tb_up.tell()
                        if isinstance(t_val, dict) and t_val.get("loaded_pallet") is not None:
                            t_spans = _read_msgpack_map_spans(gc_raw[tb_s + es : tb_s + ee])
                            if "loaded_pallet" in t_spans:
                                lps, lpe, lpv = t_spans["loaded_pallet"]
                                if isinstance(lpv, dict) and "stable_id" in lpv:
                                    sid = int(lpv["stable_id"])
                                    deleted_pallet_ids.append(sid)
                                    all_removed_ids.add(sid)
                                gc_splices.append((tb_s + es + lps, tb_s + es + lpe, b"\xc0"))
                            if "washing" in t_spans and t_spans["washing"][2]:
                                ws, we, _ = t_spans["washing"]
                                gc_splices.append((tb_s + es + ws, tb_s + es + we, b"\xc2"))

            if gc_splices:
                new_gc_raw = _apply_byte_splices(gc_raw, gc_splices)
                _read_msgpack_map_spans(new_gc_raw, "gold_cleanup")
                key_replacements["gold_cleanup"] = new_gc_raw

        # C. Clean up dangling references in rigging and operators
        if all_removed_ids and "rigging" in key_spans:
            rg_raw = read_section_raw(f, manifest, meta_idx, "rigging", verify_hash=True)
            rg_spans = _read_msgpack_map_spans(rg_raw, "rigging")
            if "attached_tool_id" in rg_spans and _refs_any_id(rg_spans["attached_tool_id"][2], all_removed_ids):
                at_s, at_e, _ = rg_spans["attached_tool_id"]
                new_rg_raw = _apply_byte_splices(rg_raw, [(at_s, at_e, b"\xc0")])
                _read_msgpack_map_spans(new_rg_raw, "rigging")
                key_replacements["rigging"] = new_rg_raw

        if (all_removed_ids or mode == "all") and "operators" in key_spans:
            op_raw = read_section_raw(f, manifest, meta_idx, "operators", verify_hash=True)
            op_spans = _read_msgpack_map_spans(op_raw, "operators")
            op_splices: list[tuple[int, int, bytes]] = []
            for op_s, op_e, op_val in op_spans.values():
                if not isinstance(op_val, dict):
                    continue
                entry_spans = _read_msgpack_map_spans(op_raw[op_s:op_e])
                if mode == "all" and "carried_pallet" in entry_spans and entry_spans["carried_pallet"][2] is not None:
                    cp_s, cp_e, _ = entry_spans["carried_pallet"]
                    op_splices.append((op_s + cp_s, op_s + cp_e, b"\xc0"))
                if all_removed_ids and "rigging" in entry_spans and isinstance(entry_spans["rigging"][2], dict):
                    org_s, org_e, _ = entry_spans["rigging"]
                    org_spans = _read_msgpack_map_spans(op_raw[op_s + org_s : op_s + org_e])
                    if "attached_tool_id" in org_spans and _refs_any_id(org_spans["attached_tool_id"][2], all_removed_ids):
                        at_s, at_e, _ = org_spans["attached_tool_id"]
                        op_splices.append((op_s + org_s + at_s, op_s + org_s + at_e, b"\xc0"))
            if op_splices:
                new_op_raw = _apply_byte_splices(op_raw, op_splices)
                _read_msgpack_map_spans(new_op_raw, "operators")
                key_replacements["operators"] = new_op_raw

    if not key_replacements:
        return {
            "ok": True,
            "output_path": str(target_save),
            "target_name": target_save.name,
            "deleted_count": 0,
            "deleted_ids": [],
            "commit_seq": prev_seq,
            "backup": None,
        }

    backup_info = run_pre_write_backups(target_save if target_save.is_file() else source_save, run_backup=run_backup)

    target_save.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_save.with_name(target_save.name + ".tmp")
    cctx = zstandard.ZstdCompressor(level=3, write_content_size=False)
    try:
        shutil.copyfile(source_save, tmp_path)
        with open(source_save, "rb") as src_f, open(tmp_path, "r+b") as out_f:
            out_f.seek(0, os.SEEK_END)
            cur_off = out_f.tell()
            cur_off = apply_section_replacements(
                out_f, src_f, manifest, meta_idx, key_replacements, cctx, cur_off
            )
            new_seq = prev_seq + 1
            write_commit_manifest_and_footer(out_f, manifest, cur_off, new_seq)

        with open(tmp_path, "rb") as vf:
            v_man, _, _, _, v_seq = read_latest_commit(vf)
            if v_seq != new_seq:
                raise ValueError(f"Commit sequence mismatch after pallet delete: {v_seq} != {new_seq}")
            v_meta_idx = load_metadata_index(vf, v_man)
            for kname, expected_raw in key_replacements.items():
                v_raw = read_section_raw(vf, v_man, v_meta_idx, kname, verify_hash=True)
                if v_raw != expected_raw:
                    raise ValueError(f"{kname} readback mismatch after pallet delete.")

        os.replace(tmp_path, target_save)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise

    return {
        "ok": True,
        "output_path": str(target_save),
        "target_name": target_save.name,
        "deleted_count": len(deleted_pallet_ids),
        "deleted_ids": deleted_pallet_ids,
        "commit_seq": new_seq,
        "file_size_bytes": target_save.stat().st_size,
        "backup": backup_info,
    }


def detect_axis_order(width: int, size_m: float, cell_m: float, heights, bore_logs) -> bool:
    """
    Verify whether flat grid indexing is z*width + x (row_major_z=True)
    or x*width + z (row_major_z=False) by comparing borehole collar_ground_y
    against heights[idx].
    """
    half = size_m / 2.0
    err_z_major = 0.0
    err_x_major = 0.0
    tested = 0
    for b in bore_logs:
        gx = int(round((b["x"] + half) / cell_m))
        gz = int(round((b["z"] + half) / cell_m))
        if 0 <= gx < width and 0 <= gz < width:
            iz = gz * width + gx
            ix = gx * width + gz
            if iz < len(heights) and ix < len(heights):
                err_z_major += abs(heights[iz] - b["y"])
                err_x_major += abs(heights[ix] - b["y"])
                tested += 1
    if tested >= 3 and err_x_major + 1.0 < err_z_major:
        return False
    return True


def build_payload(save_path: Path):
    show_commits = bool(ACTIVE_RUNTIME_CONFIG.get("show_commit_ids", False))
    if show_commits:
        print(f"[1/3] Reading latest commit from {save_path.name}...")
    else:
        print(f"[1/3] Reading save file {save_path.name}...")
    (
        meta, map_name, terrain, base_heights,
        wash_plants, bore_logs, vehicles, marker_poles, markings,
        pipes, water_hoses, water_pumps, pallets,
    ) = read_live_save(save_path)

    print("[2/3] Processing live terrain, gold, water, entities & marker poles...")
    width = int(terrain["width"])
    size_m = float(terrain["size_m"])
    cell_m = float(terrain["cell_size_m"])
    n_cells = width * width
    heights = terrain["heights"]
    if base_heights is None or len(base_heights) != n_cells:
        base_heights = heights

    water_depth = terrain["water_depth"]
    gold_richness = terrain["gold_richness"]
    seam_top = terrain["gold_seam_top_m"]
    seam_thk = terrain["gold_seam_thickness_m"]
    tool_contact = terrain.get("direct_tool_contact")
    disturbance = terrain.get("disturbance")
    placed_gold = terrain.get("placed_gold_layers", {})

    ref_heights = base_heights if base_heights is not heights else heights
    row_major_z = detect_axis_order(width, size_m, cell_m, ref_heights, bore_logs)
    commit_suffix = (
        f" | Commit #{meta.get('commit_seq', 0)} ({meta.get('patch_frames_applied', 0)} delta blocks)"
        if show_commits else ""
    )
    print(f"      Grid: {width}x{width} ({n_cells:,} cells, {cell_m:g} m/cell) | "
          f"Axis: {'z*W+x' if row_major_z else 'x*W+z'} | "
          f"Format v{meta.get('save_format_version', 0)}{commit_suffix}")

    # Build lookup sets for stockpiled paydirt vs washed tailings
    cell_area = cell_m * cell_m
    stockpile_cells = set()
    tailings_cells = set()
    tailings_info: dict[int, dict] = {}
    total_tailings_m3 = 0.0
    if isinstance(placed_gold, dict):
        for raw_idx, layers in placed_gold.items():
            try:
                ci = int(decode_key(raw_idx))
            except ValueError:
                continue
            if not isinstance(layers, (list, tuple)):
                continue
            for layer in layers:
                if not isinstance(layer, dict):
                    continue
                is_tail = bool(layer.get(b"washed_tailings", layer.get("washed_tailings", False)))
                pf = float(layer.get(b"pay_fraction", layer.get("pay_fraction", 0.0)))
                thk = float(layer.get(b"thickness_m", layer.get("thickness_m", 0.0)))
                if thk <= 0.001:
                    continue
                if is_tail:
                    t_entry = tailings_info.get(ci)
                    if t_entry is None:
                        tailings_info[ci] = {"layers": 1, "thickness_m": thk}
                    else:
                        t_entry["layers"] += 1
                        t_entry["thickness_m"] += thk
                    total_tailings_m3 += thk * cell_area
                    if thk > 0.01:
                        tailings_cells.add(ci)
                elif pf > 0.001:
                    stockpile_cells.add(ci)

    # Pack into compact quantized typed arrays (cm precision)
    cur_h = array.array("h", [0] * n_cells)
    bas_h = array.array("h", [0] * n_cells)
    s_top = array.array("h", [0] * n_cells)
    s_thk = array.array("H", [0] * n_cells)
    wat_d = array.array("H", [0] * n_cells)
    tail_d = array.array("H", [0] * n_cells)
    grade = bytearray(n_cells)
    flags = bytearray(n_cells)
    mat_ids_raw = terrain.get("material_ids")
    mat_grid = bytearray(n_cells)

    def clamp_i16(v: float) -> int:
        iv = int(round(v * 100.0))
        if iv < -32768:
            return -32768
        if iv > 32767:
            return 32767
        return iv

    def clamp_u16(v: float) -> int:
        iv = int(round(v * 100.0))
        if iv < 0:
            return 0
        if iv > 65535:
            return 65535
        return iv

    total_cut_m3 = 0.0
    total_fill_m3 = 0.0
    dug_cells = 0

    for gz in range(width):
        row_off = gz * width
        for gx in range(width):
            dst = row_off + gx
            src = dst if row_major_z else (gx * width + gz)

            ch = heights[src]
            bh = base_heights[src]
            cur_h[dst] = clamp_i16(ch)
            bas_h[dst] = clamp_i16(bh)
            s_top[dst] = clamp_i16(seam_top[src])
            s_thk[dst] = clamp_u16(seam_thk[src])
            wat_d[dst] = clamp_u16(water_depth[src])

            t_info = tailings_info.get(src)
            tail_d[dst] = clamp_u16(t_info["thickness_m"]) if t_info else 0

            g = int(gold_richness[src])
            grade[dst] = g if 0 <= g <= 8 else 0

            mv = int(mat_ids_raw[src]) if (mat_ids_raw is not None and src < len(mat_ids_raw) and mat_ids_raw[src] is not None) else 255
            mat_grid[dst] = mv if 0 <= mv <= 255 else 255

            fl = 0
            if (tool_contact and tool_contact[src]) or (disturbance and disturbance[src] > 0.05):
                fl |= 1
            if src in stockpile_cells:
                fl |= 2
            if src in tailings_cells:
                fl |= 4
            flags[dst] = fl

            diff = ch - bh
            if diff < -0.10:
                total_cut_m3 += (-diff) * cell_area
                dug_cells += 1
            elif diff > 0.10:
                total_fill_m3 += diff * cell_area

    raw_blob = (
        cur_h.tobytes()
        + bas_h.tobytes()
        + s_top.tobytes()
        + s_thk.tobytes()
        + wat_d.tobytes()
        + tail_d.tobytes()
        + bytes(grade)
        + bytes(flags)
        + bytes(mat_grid)
    )
    print(f"[3/3] Compressing {len(raw_blob) / 1e6:.2f} MB grid payload...")
    compressed = zlib.compress(raw_blob, level=6)
    b64_blob = base64.b64encode(compressed).decode("ascii")
    print(f"      Compressed payload: {len(compressed) / 1e6:.2f} MB | "
          f"Dug area: {dug_cells:,} m2 | Cut: {total_cut_m3:,.0f} m3 | Fill: {total_fill_m3:,.0f} m3")

    diff_info = meta.get("session_difficulty", {})
    diff_level = diff_info.get("level", "Normal") if isinstance(diff_info, dict) else "Normal"
    structures = meta.pop("_structures", [])
    power_cables = meta.pop("_power_cables", [])
    struct_counts = {
        "gold_room": 0,
        "sheet_piling": 0,
        "brick": 0,
        "equipment": 0,
        "building": 0,
    }
    for st in structures:
        cat = st.get("category")
        if cat in struct_counts:
            struct_counts[cat] += 1

    water_sources = meta.get("_water_sources") or []
    header_json = {
        "save_name": save_path.name,
        "map_name": map_name,
        "save_format_version": int(meta.get("save_format_version", 0)),
        "save_format_label": str(meta.get("save_format_label", "")),
        "difficulty": diff_level,
        "gold_multiplier": float(terrain.get("gold_abundance_multiplier", 1.0)),
        "elapsed_hours": round(float(meta.get("elapsed_simulation_seconds", 0.0)) / 3600.0, 2),
        "commit_seq": int(meta.get("commit_seq", 0)),
        "width": width,
        "size_m": size_m,
        "cell_m": cell_m,
        "stats": {
            "dug_cells": dug_cells,
            "total_cut_m3": round(total_cut_m3, 1),
            "total_fill_m3": round(total_fill_m3, 1),
            "stockpile_cells": len(stockpile_cells),
            "tailings_cells": len(tailings_cells),
            "tailings_m3": round(total_tailings_m3, 1),
            "boreholes": len(bore_logs),
            "wash_plants": len(wash_plants),
            "vehicles": len(vehicles),
            "marker_poles": len(marker_poles),
            "markings": len(markings),
            "pipes": len(pipes),
            "water_hoses": len(water_hoses),
            "water_pumps": len(water_pumps),
            "water_sources": len(water_sources),
            "water_sources_active": sum(1 for ws in water_sources if ws.get("enabled")),
            "pallets": len(pallets),
            "structures_gold_room": struct_counts["gold_room"],
            "structures_sheet_piling": struct_counts["sheet_piling"],
            "structures_brick": struct_counts["brick"],
            "structures_equipment": struct_counts["equipment"],
            "structures_building": struct_counts["building"],
            "power_cables": len(power_cables),
        },
        "wash_plants": wash_plants,
        "bore_logs": bore_logs,
        "vehicles": vehicles,
        "marker_poles": marker_poles,
        "markings": markings,
        "pipes": pipes,
        "water_hoses": water_hoses,
        "water_pumps": water_pumps,
        "water_sources": water_sources,
        "pallets": pallets,
        "structures": structures,
        "power_cables": power_cables,
    }
    soil_state = {}
    for k in (
        "loose_depth", "moisture", "compaction", "mud_plus_depth_remaining",
        "disturbance", "fracture", "cut_face_strength", "rut_depth",
    ):
        val = terrain.get(k)
        if isinstance(val, (list, tuple)) and len(val) == n_cells:
            soil_state[k] = array.array("f", val)
    for k in ("turf", "material_ids"):
        val = terrain.get(k)
        if isinstance(val, (list, tuple, bytes, bytearray)) and len(val) == n_cells:
            soil_state[k] = bytearray(max(0, min(255, int(v))) for v in val)

    buried_layers_norm: dict[int, list[dict]] = {}
    raw_buried = terrain.get("buried_surface_layers")
    if isinstance(raw_buried, dict):
        for raw_idx, layers in raw_buried.items():
            try:
                ci = int(decode_key(raw_idx))
            except (ValueError, TypeError):
                continue
            if not isinstance(layers, (list, tuple)):
                continue
            norm_list: list[dict] = []
            for l in layers:
                if not isinstance(l, dict):
                    continue
                try:
                    depth_m = float(l.get(b"depth_m", l.get("depth_m", 0.0)))
                    mk = b"material_id" if b"material_id" in l else ("material_id" if "material_id" in l else None)
                    ck = b"color_rgb" if b"color_rgb" in l else ("color_rgb" if "color_rgb" in l else None)
                    mat_id = int(l[mk]) if mk is not None and l[mk] is not None else None
                    col_rgb = int(l[ck]) if ck is not None and l[ck] is not None else None
                except (ValueError, TypeError):
                    continue
                norm_list.append({
                    "depth_m": depth_m,
                    "material_id": mat_id,
                    "color_rgb": col_rgb,
                })
            if norm_list:
                buried_layers_norm[ci] = norm_list
    soil_state["buried_surface_layers"] = buried_layers_norm
    soil_state["tailings_layers"] = tailings_info

    terrain_ctx = {
        "heights": heights,
        "base_heights": base_heights,
        "width": width,
        "size_m": size_m,
        "cell_m": cell_m,
        "row_major_z": row_major_z,
        "soil_state": soil_state,
    }
    return header_json, b64_blob, terrain_ctx


# ---------------------------------------------------------------------------
# Self-Contained Interactive HTML Map Template
# ---------------------------------------------------------------------------

HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>Groundwork Mine Manager</title>
<style>
  :root {
    --bg: #0f1318;
    --panel: #161c24;
    --panel2: #1d2530;
    --border: #2a3442;
    --text: #e6edf5;
    --muted: #8b98a8;
    --accent: #f0c832;
    --cyan: #56b4e9;
    --orange: #e69f00;
    --ok: #56b4e9;
    --vermilion: #d55e00;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  body {
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    background: var(--bg);
    color: var(--text);
    height: 100vh;
    display: flex;
    flex-direction: column;
    overflow: hidden;
    font-size: 13px;
  }
  #topbar {
    height: 42px;
    min-height: 42px;
    background: var(--panel);
    border-bottom: 1px solid var(--border);
    display: flex;
    align-items: center;
    justify-content: space-between;
    padding: 0 14px;
    gap: 12px;
    flex-shrink: 0;
  }
  .topbar-left, .topbar-right { display: flex; align-items: center; gap: 8px; min-width: 0; }
  .brand {
    font-size: 12px; font-weight: 800; letter-spacing: 1px; color: var(--accent);
    margin-right: 6px; white-space: nowrap;
  }
  .tab-btn {
    background: transparent; border: 1px solid transparent; color: var(--muted);
    padding: 5px 11px; font-size: 12px; font-weight: 600; border-radius: 6px;
  }
  .tab-btn:hover { color: var(--text); border-color: var(--border); }
  .tab-btn.active {
    background: rgba(240, 200, 50, 0.14); border-color: var(--accent); color: var(--accent);
  }
  .pill {
    display: inline-flex; align-items: center; gap: 6px;
    background: var(--bg); border: 1px solid var(--border); border-radius: 999px;
    padding: 3px 10px; font-size: 11px; color: var(--text); white-space: nowrap;
  }
  .pill.dirty { border-color: var(--orange); color: var(--accent); }
  .topbar-slot {
    display: inline-flex; align-items: center; gap: 5px;
    background: var(--bg); border: 1px solid var(--border); border-radius: 999px;
    padding: 2px 6px 2px 8px;
  }
  .topbar-slot select {
    background: transparent; border: none; color: var(--text);
    font-size: 11px; max-width: 190px; padding: 2px 2px; outline: none;
  }
  .topbar-slot select option { background: var(--panel); color: var(--text); }
  .topbar-slot button { padding: 1px 6px; font-size: 11px; border-radius: 999px; }
  .topbar-commit { font-size: 10px; color: var(--muted); white-space: nowrap; padding-right: 4px; }
  .status-dot { width: 8px; height: 8px; border-radius: 50%; display: inline-block; flex-shrink: 0; }
  .status-dot.ok { background: var(--cyan); box-shadow: 0 0 6px rgba(86, 180, 233, 0.7); }
  .status-dot.warn { background: var(--vermilion); box-shadow: 0 0 6px rgba(213, 94, 0, 0.8); }
  .status-dot.dirty { background: var(--orange); }
  .app-view { display: none; }
  .app-view.active { flex: 1; min-height: 0; display: flex; overflow: hidden; }
  #sidebar {
    width: 315px;
    min-width: 315px;
    background: var(--panel);
    border-right: 1px solid var(--border);
    display: flex;
    flex-direction: column;
    overflow-y: auto;
    padding: 12px 14px;
    gap: 10px;
  }
  .sidebar-hdr h1 { font-size: 14px; font-weight: 700; color: var(--accent); letter-spacing: 0.2px; }
  .sidebar-hdr .subtitle { font-size: 10.5px; color: var(--muted); margin-top: 1px; }
  .sidebar-tabs {
    display: grid; grid-template-columns: repeat(3, 1fr); gap: 4px;
    background: var(--bg); padding: 3px; border: 1px solid var(--border);
    border-radius: 7px; flex-shrink: 0;
  }
  .stab-btn {
    background: transparent; border: 1px solid transparent; color: var(--muted);
    padding: 5px 6px; font-size: 11px; font-weight: 600; border-radius: 5px;
  }
  .stab-btn:hover { color: var(--text); border-color: var(--border); }
  .stab-btn.active {
    background: rgba(240, 200, 50, 0.14); border-color: var(--accent); color: var(--accent);
  }
  .sidebar-pane { display: none; flex-direction: column; gap: 10px; }
  .sidebar-pane.active { display: flex; }
  .layer-group-hdr, .section-subhdr {
    font-size: 10px; text-transform: uppercase; letter-spacing: 0.6px;
    color: var(--muted); margin: 8px 0 3px; padding-top: 6px; border-top: 1px solid var(--border);
  }
  .layer-group-hdr:first-of-type, .section-subhdr:first-of-type {
    margin-top: 2px; padding-top: 0; border-top: none;
  }
  .adv-details {
    margin-top: 6px; border: 1px solid var(--border); border-radius: 6px;
    background: rgba(11, 14, 18, 0.45);
  }
  .adv-details > summary {
    cursor: pointer; list-style: none; padding: 5px 8px;
    font-size: 11px; font-weight: 600; color: var(--muted);
    display: flex; justify-content: space-between; align-items: center;
    user-select: none;
  }
  .adv-details > summary::-webkit-details-marker { display: none; }
  .adv-details > summary::after { content: "▸"; font-size: 10px; opacity: 0.85; }
  .adv-details[open] > summary::after { content: "▾"; }
  .adv-details > summary:hover { color: var(--text); }
  .adv-body {
    padding: 6px 8px 8px; border-top: 1px solid var(--border);
    display: flex; flex-direction: column; gap: 5px;
  }
  h1 { font-size: 16px; font-weight: 700; color: var(--accent); letter-spacing: 0.2px; }
  .subtitle { font-size: 11px; color: var(--muted); margin-top: 2px; }
  .card {
    background: var(--panel2);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 10px 12px;
  }
  .card h2 {
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.7px;
    color: var(--muted);
    margin-bottom: 8px;
  }
  .kpi-grid {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 6px;
  }
  .kpi {
    background: var(--bg);
    border: 1px solid var(--border);
    border-radius: 6px;
    padding: 6px 8px;
  }
  .kpi .v { font-size: 14px; font-weight: 700; color: var(--text); }
  .kpi .l { font-size: 10px; color: var(--muted); }
  .mode-bar { display: grid; grid-template-columns: repeat(3, 1fr); gap: 5px; }
  .mode-bar button { padding: 5px 6px; font-size: 11px; }
  button {
    background: var(--bg);
    color: var(--text);
    border: 1px solid var(--border);
    border-radius: 6px;
    padding: 7px 8px;
    font-size: 12px;
    cursor: pointer;
    transition: 0.15s;
  }
  button:hover { border-color: var(--accent); }
  button.active {
    background: rgba(245, 185, 56, 0.16);
    border-color: var(--accent);
    color: var(--accent);
    font-weight: 600;
  }
  .toggle-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    padding: 3px 0;
  }
  .toggle-row label { display: flex; align-items: center; gap: 7px; cursor: pointer; }
  .swatch {
    width: 11px; height: 11px; border-radius: 2px; display: inline-block; flex-shrink: 0;
  }
  .swatch-gold { background: linear-gradient(90deg, #345284, #be9e5e, #ffec62); }
  .swatch-cut {
    background: repeating-linear-gradient(135deg, #4cd4ff 0 2px, #a8f0ff 2px 3.5px);
    border: 1px solid #4cd4ff;
  }
  .swatch-fill {
    background: repeating-linear-gradient(45deg, #d55e00 0 2px, #8a3800 2px 3.5px);
    border: 1px solid #e69f00;
  }
  .swatch-water { background: #125ceb; border: 1px solid #3486ff; }
  .swatch-stock {
    background: radial-gradient(#8e80c6 1px, #eee8ff 1px);
    background-size: 4px 4px;
    border: 1px solid #eee8ff;
  }
  .swatch-tailings {
    background: repeating-linear-gradient(135deg, #e882c4 0 2px, #9c3e7e 2px 3.5px);
    border: 1px solid #f5b8e0;
  }
  .swatch-mat {
    background: linear-gradient(90deg, #eed280 0 25%, #8a6648 25% 50%, #d55e00 50% 75%, #0072b2 75% 100%);
    border: 1px solid #8b98a8;
  }
  .mat-filter-hdr {
    display: flex; justify-content: space-between; align-items: center; gap: 6px;
    font-size: 11px; color: var(--muted); margin-bottom: 5px;
  }
  .mat-filter-hdr button { padding: 2px 6px; font-size: 10px; }
  .mat-filter-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 3px 6px; }
  .mat-filter-chip {
    display: flex; align-items: center; gap: 5px; font-size: 11px; cursor: pointer; min-width: 0;
  }
  .mat-filter-chip span { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .swatch-bore { background: #56b4e9; border: 1.5px solid #ffffff; border-radius: 50%; }
  .swatch-wp { background: #ff9f43; border: 1.5px solid #ffffff; }
  .swatch-veh { background: #d55e00; border: 1.5px solid #ffffff; }
  .swatch-pole { background: #ffea00; border: 1px solid #0b0e12; }
  .swatch-pallet { background: #cc79a7; border: 1.5px solid #ffffff; }
  .swatch-mark { background: #ffffff; border: 1.5px solid #0b0e12; border-radius: 50%; }
  .swatch-pipe { background: #38bdf8; border: 1.5px solid #cbd5e1; }
  .swatch-water-src { background: rgba(0, 180, 216, 0.35); border: 2px solid #56b4e9; border-radius: 50%; }
  .swatch-gold-room { background: #ffd166; border: 1.5px solid #f59e0b; }
  .swatch-sheet-piling { background: #94a3b8; border: 1.5px solid #ffffff; }
  .swatch-bricks { background: #e2e8f0; border: 1.5px solid #64748b; }
  .swatch-equip { background: #a78bfa; border: 1.5px solid #ffffff; }
  .swatch-buildings { background: #fb7185; border: 1.5px solid #ffffff; }
  .swatch-topo {
    background: repeating-radial-gradient(circle at 75% 75%, #fff0c3 0 1px, #2b4c5e 1px 3px, #588157 3px 5px);
    border: 1px solid #fff0c3;
  }
  .slider-row { margin-top: 6px; }
  .slider-row .hdr { display: flex; justify-content: space-between; font-size: 12px; margin-bottom: 3px; }
  input[type=range] { width: 100%; accent-color: var(--accent); }
  .coord-row { display: flex; gap: 6px; margin-top: 4px; }
  .coord-row input {
    width: 100%;
    background: var(--bg);
    border: 1px solid var(--border);
    color: var(--text);
    border-radius: 5px;
    padding: 5px 7px;
    font-size: 12px;
  }
  .kv { display: flex; justify-content: space-between; padding: 2px 0; border-bottom: 1px solid rgba(255,255,255,0.04); }
  .kv:last-child { border-bottom: none; }
  .kv .k { color: var(--muted); }
  .kv .v { font-weight: 600; font-variant-numeric: tabular-nums; }
  .spot-list { max-height: 150px; overflow-y: auto; margin-top: 6px; display: flex; flex-direction: column; gap: 4px; }
  .spot-item {
    display: flex; justify-content: space-between; align-items: center;
    background: var(--bg); border: 1px solid var(--border); border-radius: 5px;
    padding: 5px 8px; cursor: pointer; font-size: 11px;
  }
  .spot-item:hover { border-color: var(--accent); }
  .slot-row { display: flex; gap: 6px; align-items: center; }
  .slot-row select {
    flex: 1; min-width: 0; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 5px; padding: 5px 6px; font-size: 12px;
  }
  .slot-row button { padding: 4px 8px; font-size: 12px; flex-shrink: 0; }
  .plan-dims {
    display: grid; grid-template-columns: 1fr 1fr; gap: 6px;
    margin-top: 8px; padding-top: 8px; border-top: 1px solid var(--border);
  }
  .plan-dim { display: flex; flex-direction: column; gap: 2px; font-size: 11px; color: var(--muted); }
  .plan-dim input {
    width: 100%; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 5px; padding: 4px 6px; font-size: 12px;
  }
  .plan-angle-row {
    display: flex; align-items: center; gap: 6px;
    margin-top: 6px; font-size: 11px; color: var(--muted);
  }
  .plan-angle-row input[type="range"] { flex: 1; min-width: 0; accent-color: var(--cyan); }
  .plan-angle-row input[type="number"] {
    width: 60px; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 5px; padding: 4px 5px; font-size: 12px;
  }
  .plan-angle-row button { padding: 4px 6px; font-size: 11px; flex-shrink: 0; }
  .export-box { margin-top: 8px; padding-top: 8px; border-top: 1px solid var(--border); display: flex; flex-direction: column; gap: 6px; }
  .export-row { display: flex; justify-content: space-between; align-items: center; gap: 8px; font-size: 12px; }
  .export-row select {
    background: var(--bg); color: var(--text); border: 1px solid var(--border);
    border-radius: 5px; padding: 4px 6px; font-size: 12px;
  }
  .export-btn {
    width: 100%; background: rgba(245, 185, 56, 0.16); border-color: var(--accent);
    color: var(--accent); font-weight: 600;
  }
  .export-btn:hover { background: rgba(245, 185, 56, 0.26); }
  .export-btn:disabled { opacity: 0.5; cursor: not-allowed; }
  .danger-btn {
    width: 100%; background: rgba(213, 94, 0, 0.16); border-color: var(--vermilion);
    color: #ffad75; font-weight: 600;
  }
  .danger-btn:hover { background: rgba(213, 94, 0, 0.28); border-color: var(--vermilion); }
  .danger-btn:disabled { opacity: 0.5; cursor: not-allowed; }
  .cyan-btn {
    width: 100%; background: rgba(86, 180, 233, 0.16); border-color: var(--cyan);
    color: #a6dcfa; font-weight: 600;
  }
  .cyan-btn:hover { background: rgba(86, 180, 233, 0.28); border-color: var(--cyan); }
  .cyan-btn:disabled { opacity: 0.5; cursor: not-allowed; }
  .amber-btn {
    background: rgba(240, 200, 50, 0.18); border-color: var(--accent);
    color: var(--accent); font-weight: 600; padding: 6px 12px; white-space: nowrap; flex-shrink: 0;
  }
  .amber-btn:hover { background: rgba(240, 200, 50, 0.28); }
  .amber-btn:disabled { opacity: 0.5; cursor: not-allowed; }
  .export-meta { font-size: 11px; color: var(--muted); word-break: break-word; }
  .soil-box {
    margin-top: 8px; padding-top: 8px; border-top: 1px solid var(--border);
    display: flex; flex-direction: column; gap: 6px;
  }
  .soil-stats-tbl {
    width: 100%; border-collapse: collapse; font-size: 11px;
    font-variant-numeric: tabular-nums; background: var(--bg);
    border: 1px solid var(--border); border-radius: 5px; overflow: hidden;
  }
  .soil-stats-tbl th, .soil-stats-tbl td {
    padding: 3px 6px; border-bottom: 1px solid rgba(255,255,255,0.05); text-align: left;
  }
  .soil-stats-tbl th {
    color: var(--muted); font-weight: 600; font-size: 10px; text-transform: uppercase; letter-spacing: 0.4px;
  }
  .soil-stats-tbl th:nth-child(2), .soil-stats-tbl th:nth-child(3),
  .soil-stats-tbl td:nth-child(2), .soil-stats-tbl td:nth-child(3) { text-align: right; }
  .soil-stats-tbl tr:last-child td { border-bottom: none; }
  .soil-presets {
    display: flex; flex-wrap: wrap; align-items: center; gap: 4px;
    font-size: 11px; color: var(--muted);
  }
  .soil-presets button {
    padding: 3px 7px; font-size: 10px; border-color: var(--border);
    background: var(--bg); color: var(--text);
  }
  .soil-presets button:hover { border-color: var(--cyan); color: var(--cyan); }
  .soil-edit-row {
    display: grid; grid-template-columns: 1fr 70px 30px; align-items: center; gap: 5px;
    font-size: 11px;
  }
  .soil-edit-row label {
    display: flex; align-items: center; gap: 5px; color: var(--text); cursor: pointer; min-width: 0;
  }
  .soil-edit-row label span { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .soil-edit-row input[type="number"] {
    width: 100%; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 4px; padding: 3px 5px;
    font-size: 11px; font-variant-numeric: tabular-nums;
  }
  .soil-edit-row input[type="number"]:focus { outline: none; border-color: var(--accent); }
  .soil-edit-row select {
    width: 100%; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 4px; padding: 3px 4px;
    font-size: 11px; min-width: 0;
  }
  .soil-edit-row select:focus { outline: none; border-color: var(--accent); }
  .soil-edit-row .unit { color: var(--muted); font-size: 10px; text-align: left; }
  /* Save Editor Layout */
  #view-editor { flex-direction: column; background: var(--bg); }
  #ed-static-notice {
    margin: 36px auto; max-width: 560px; background: var(--panel2); border: 1px solid var(--border);
    border-radius: 10px; padding: 20px 24px; color: var(--text); text-align: center; line-height: 1.5;
  }
  #editor-shell { flex: 1; min-height: 0; display: flex; overflow: hidden; }
  #ed-nav {
    width: 185px; min-width: 185px; background: var(--panel); border-right: 1px solid var(--border);
    padding: 12px; display: flex; flex-direction: column; gap: 6px; overflow-y: auto;
  }
  .ed-nav-btn {
    text-align: left; padding: 8px 11px; background: transparent; border: 1px solid transparent;
    color: var(--muted); border-radius: 6px; font-size: 12px; font-weight: 600;
  }
  .ed-nav-btn:hover { color: var(--text); background: var(--panel2); border-color: var(--border); }
  .ed-nav-btn.active {
    background: rgba(240, 200, 50, 0.14); border-color: var(--accent); color: var(--accent);
  }
  #ed-main { flex: 1; min-width: 0; min-height: 0; display: flex; flex-direction: column; overflow: hidden; }
  #ed-bar {
    height: 48px; min-height: 48px; padding: 0 18px; background: var(--panel);
    border-bottom: 1px solid var(--border); display: flex; align-items: center; justify-content: space-between; gap: 12px;
  }
  #ed-bar-left { display: flex; align-items: center; gap: 10px; min-width: 0; }
  #ed-page-title { font-size: 15px; font-weight: 700; color: var(--text); white-space: nowrap; }
  #ed-bar-right { display: flex; align-items: center; gap: 8px; min-width: 0; }
  #ed-status { font-size: 12px; color: var(--muted); max-width: 420px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  #ed-content { flex: 1; min-height: 0; overflow-y: auto; padding: 16px 20px; }
  .ed-page { display: none; max-width: 1240px; }
  .ed-page.active { display: flex; flex-direction: column; gap: 14px; }
  .ed-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(360px, 1fr)); gap: 14px; }
  .ed-card {
    background: var(--panel2); border: 1px solid var(--border); border-radius: 8px; padding: 14px 16px;
    display: flex; flex-direction: column; gap: 10px;
  }
  .ed-card h2 {
    font-size: 11px; text-transform: uppercase; letter-spacing: 0.7px; color: var(--muted); margin: 0;
  }
  .hero-balance { font-size: 28px; font-weight: 800; color: var(--accent); font-variant-numeric: tabular-nums; }
  .ed-form-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 8px; }
  .ed-field { display: flex; flex-direction: column; gap: 3px; font-size: 11px; color: var(--muted); }
  .ed-field input, .ed-field select, .ed-input {
    width: 100%; background: var(--bg); color: var(--text); border: 1px solid var(--border);
    border-radius: 5px; padding: 5px 8px; font-size: 12px;
  }
  .ed-field input:focus, .ed-field select:focus, .ed-input:focus { outline: none; border-color: var(--cyan); }
  .ed-check { display: inline-flex; align-items: center; gap: 6px; font-size: 12px; color: var(--text); cursor: pointer; }
  .ed-btn-row { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
  .ed-table-wrap {
    max-height: 280px; overflow: auto; border: 1px solid var(--border); border-radius: 6px; background: var(--bg);
  }
  table.ed-table { width: 100%; border-collapse: collapse; font-size: 12px; font-variant-numeric: tabular-nums; }
  table.ed-table th {
    position: sticky; top: 0; background: var(--panel); color: var(--muted); text-align: left;
    padding: 6px 8px; border-bottom: 1px solid var(--border); font-size: 11px; font-weight: 600;
  }
  table.ed-table td { padding: 5px 8px; border-bottom: 1px solid rgba(255,255,255,0.04); }
  table.ed-table tbody tr { cursor: pointer; }
  table.ed-table tbody tr:hover { background: rgba(255,255,255,0.04); }
  table.ed-table tbody tr.selected { background: rgba(86, 180, 233, 0.16); }
  .raw-split {
    display: grid; grid-template-columns: minmax(320px, 1.15fr) minmax(320px, 1fr); gap: 14px;
    height: calc(100vh - 134px); min-height: 400px;
  }
  .raw-pane {
    background: var(--panel2); border: 1px solid var(--border); border-radius: 8px; padding: 12px;
    display: flex; flex-direction: column; gap: 10px; min-height: 0; overflow: hidden;
  }
  .raw-tree {
    flex: 1; min-height: 0; overflow: auto; background: var(--bg); border: 1px solid var(--border);
    border-radius: 6px; padding: 6px; font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 12px;
  }
  .raw-row {
    display: flex; align-items: center; gap: 6px; padding: 3px 6px; border-radius: 4px; cursor: pointer;
    white-space: nowrap;
  }
  .raw-row:hover { background: rgba(255,255,255,0.05); }
  .raw-row.selected { background: rgba(86, 180, 233, 0.2); }
  .raw-toggle { width: 16px; text-align: center; color: var(--cyan); flex-shrink: 0; user-select: none; }
  .raw-key { color: var(--accent); font-weight: 600; }
  .raw-type { color: var(--muted); font-size: 10px; }
  .raw-val { color: var(--text); overflow: hidden; text-overflow: ellipsis; }
  .raw-hits {
    flex: 1; min-height: 120px; overflow: auto; border: 1px solid var(--border); border-radius: 6px;
    background: var(--bg); padding: 4px;
  }
  .raw-hit {
    padding: 5px 8px; border-bottom: 1px solid rgba(255,255,255,0.04); cursor: pointer; font-size: 11px;
  }
  .raw-hit:hover { background: rgba(86, 180, 233, 0.14); }
  @media (max-width: 920px) {
    .raw-split { grid-template-columns: 1fr; height: auto; }
    .raw-tree, .raw-hits { max-height: 280px; }
  }
  #main {
    flex: 1;
    min-width: 0;
    min-height: 0;
    display: flex;
    flex-direction: column;
    position: relative;
    overflow: hidden;
  }
  #map-wrap {
    flex: 1;
    min-height: 0;
    position: relative;
    overflow: hidden;
    background: #0b0e12;
  }
  canvas#map { position: absolute; inset: 0; display: block; width: 100%; height: 100%; cursor: crosshair; }
  #hud {
    position: absolute;
    top: 10px;
    left: 10px;
    display: flex;
    gap: 8px;
    align-items: center;
    background: rgba(15, 19, 24, 0.88);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 6px 10px;
    font-size: 12px;
    pointer-events: auto;
  }
  #hud-coords { font-variant-numeric: tabular-nums; min-width: 135px; }
  #legend {
    position: absolute;
    bottom: 10px;
    right: 10px;
    background: rgba(15, 19, 24, 0.9);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 7px 10px;
    font-size: 11px;
    display: flex;
    flex-wrap: wrap;
    max-width: calc(100% - 20px);
    gap: 8px;
    align-items: center;
  }
  .g-bar { display: flex; gap: 2px; align-items: center; }
  .g-chip { width: 15px; height: 13px; border-radius: 2px; text-align: center; font-size: 9px; font-weight: 700; line-height: 13px; }
  #slice-panel {
    flex: 0 0 240px;
    max-height: 45vh;
    min-height: 0;
    background: var(--panel);
    border-top: 1px solid var(--border);
    padding: 8px 14px;
    display: none;
    flex-direction: column;
  }
  #slice-panel.open { display: flex; }
  .slice-hdr { display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 6px; margin-bottom: 6px; flex-shrink: 0; }
  #slice-scale, #slice-ymode {
    background: var(--bg); color: var(--text); border: 1px solid var(--border);
    border-radius: 5px; padding: 3px 6px; font-size: 11px;
  }
  #slice-wrap {
    flex: 1;
    min-height: 0;
    overflow-x: auto;
    overflow-y: hidden;
    background: var(--bg);
    border: 1px solid var(--border);
    border-radius: 6px;
  }
  canvas#slice-canvas { display: block; height: 100%; }
  #save-banner {
    position: fixed;
    top: 54px;
    left: 50%;
    transform: translateX(-50%);
    z-index: 95;
    display: none;
    align-items: center;
    gap: 10px;
    max-width: min(680px, calc(100vw - 24px));
    padding: 8px 12px 8px 14px;
    border-radius: 8px;
    border: 1px solid var(--border);
    background: rgba(22, 28, 36, 0.96);
    box-shadow: 0 8px 24px rgba(0, 0, 0, 0.55);
    font-size: 12px;
    font-weight: 600;
    color: var(--text);
    backdrop-filter: blur(6px);
  }
  #save-banner.visible { display: flex; }
  #save-banner.saving { border-color: var(--accent); color: var(--accent); }
  #save-banner.done { border-color: #2ecc71; background: rgba(16, 42, 28, 0.96); color: #8ff0b4; }
  #save-banner.error { border-color: var(--vermilion); background: rgba(48, 20, 12, 0.96); color: #ffb291; }
  #save-banner-icon { display: inline-flex; align-items: center; justify-content: center; width: 16px; height: 16px; flex-shrink: 0; font-size: 13px; }
  .save-spinner {
    width: 14px; height: 14px; border-radius: 50%;
    border: 2px solid rgba(240, 200, 50, 0.25);
    border-top-color: var(--accent);
    animation: save-spin 0.8s linear infinite;
  }
  @keyframes save-spin { to { transform: rotate(360deg); } }
  #save-banner-text { overflow-wrap: anywhere; line-height: 1.35; }
  #save-banner-close {
    margin-left: 4px; background: transparent; border: none; color: inherit;
    opacity: 0.75; font-size: 16px; line-height: 1; padding: 0 4px; cursor: pointer; flex-shrink: 0;
  }
  #save-banner-close:hover { opacity: 1; }
  .road-machine-list {
    max-height: 128px; overflow-y: auto; background: var(--bg);
    border: 1px solid var(--border); border-radius: 5px; padding: 4px 6px;
    display: flex; flex-direction: column; gap: 3px;
  }
  .road-machine-item {
    display: flex; align-items: center; justify-content: space-between; gap: 6px;
    font-size: 11px; cursor: pointer;
  }
  .road-machine-item label { display: flex; align-items: center; gap: 5px; cursor: pointer; min-width: 0; flex: 1; }
  .road-machine-item span.name { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .road-badge {
    display: inline-block; padding: 1px 6px; border-radius: 999px; font-size: 10px; font-weight: 700;
  }
  .road-badge.easy { background: rgba(46, 204, 113, 0.16); color: #8ff0b4; border: 1px solid rgba(46, 204, 113, 0.45); }
  .road-badge.mod { background: rgba(230, 159, 0, 0.18); color: #ffd180; border: 1px solid rgba(230, 159, 0, 0.5); }
  .road-badge.steep { background: rgba(213, 94, 0, 0.22); color: #ffad75; border: 1px solid rgba(213, 94, 0, 0.6); }
  .road-waypoints-list {
    max-height: 150px; overflow-y: auto; background: var(--bg);
    border: 1px solid var(--border); border-radius: 5px; padding: 4px 6px;
    display: flex; flex-direction: column; gap: 4px; margin-top: 6px;
  }
  .road-wp-row {
    display: grid; grid-template-columns: 20px 1fr 1fr auto 20px; align-items: center; gap: 4px;
    font-size: 11px;
  }
  .road-wp-badge {
    width: 18px; height: 18px; border-radius: 50%; display: inline-flex;
    align-items: center; justify-content: center; font-size: 10px; font-weight: 700;
    color: #0b0e12; background: #f8fafc; flex-shrink: 0;
  }
  .road-wp-badge.start { background: #ffea00; }
  .road-wp-badge.end { background: #56b4e9; }
  .road-wp-row input[type="number"] {
    width: 100%; min-width: 0; background: var(--panel); color: var(--text);
    border: 1px solid var(--border); border-radius: 4px; padding: 2px 4px;
    font-size: 11px; font-variant-numeric: tabular-nums;
  }
  .road-wp-row input[type="number"]:focus { outline: none; border-color: var(--accent); }
  .road-wp-elev {
    color: var(--muted); font-size: 10px; font-variant-numeric: tabular-nums; white-space: nowrap;
  }
  .road-wp-del {
    padding: 1px 4px; font-size: 11px; line-height: 1.1; color: var(--muted);
    background: transparent; border-color: transparent;
  }
  .road-wp-del:hover { color: #ffad75; border-color: var(--vermilion); }
  .road-hint { font-size: 10px; color: var(--muted); line-height: 1.35; margin-top: 4px; }
  .road-branches-bar {
    display: flex; flex-wrap: wrap; gap: 4px; align-items: center;
    margin: 5px 0 4px; padding: 4px; background: var(--bg);
    border: 1px solid var(--border); border-radius: 5px;
  }
  .road-branch-pill {
    display: inline-flex; align-items: center; gap: 4px;
    padding: 2px 7px; font-size: 10px; font-weight: 600; border-radius: 999px;
    background: var(--panel); color: var(--muted); border: 1px solid var(--border);
    cursor: pointer; white-space: nowrap;
  }
  .road-branch-pill:hover { border-color: var(--cyan); color: var(--text); }
  .road-branch-pill.active {
    background: rgba(86, 180, 233, 0.2); border-color: var(--cyan); color: #e6f4fc;
  }
  .road-branch-pill .br-del {
    background: transparent; border: none; color: inherit; opacity: 0.7;
    padding: 0 1px; font-size: 11px; line-height: 1; cursor: pointer;
  }
  .road-branch-pill .br-del:hover { opacity: 1; color: #ffad75; }
  .road-branch-add {
    padding: 2px 7px; font-size: 10px; font-weight: 600; border-radius: 999px;
    background: rgba(230, 159, 0, 0.14); border: 1px dashed rgba(230, 159, 0, 0.6);
    color: #ffd180; cursor: pointer;
  }
  .road-branch-add:hover { background: rgba(230, 159, 0, 0.24); border-color: #ffea00; }
  .road-branch-add:disabled { opacity: 0.4; cursor: not-allowed; }
  .action-pair { display: grid; grid-template-columns: 74px 1fr; gap: 5px; align-items: stretch; }
  .queue-add-btn {
    padding: 6px 6px; font-size: 11px; font-weight: 600;
    background: rgba(86, 180, 233, 0.12); border-color: rgba(86, 180, 233, 0.55); color: #9ad4f5;
    white-space: nowrap;
  }
  .queue-add-btn:hover { background: rgba(86, 180, 233, 0.24); border-color: var(--cyan); }
  .queue-add-btn:disabled { opacity: 0.45; cursor: not-allowed; }
  .queue-list {
    max-height: 180px; overflow-y: auto; display: flex; flex-direction: column; gap: 4px;
    background: var(--bg); border: 1px solid var(--border); border-radius: 5px; padding: 5px;
  }
  .queue-item {
    display: flex; align-items: center; justify-content: space-between; gap: 6px;
    padding: 4px 6px; border-radius: 4px; background: var(--panel); border: 1px solid var(--border);
    font-size: 11px; line-height: 1.3;
  }
  .queue-item-txt { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .queue-item-idx { color: var(--accent); font-weight: 700; margin-right: 4px; }
  .move-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 5px; margin-top: 6px; }
  .move-dim { display: flex; flex-direction: column; gap: 2px; font-size: 10px; color: var(--muted); }
  .move-dim input {
    width: 100%; background: var(--bg); color: var(--text);
    border: 1px solid var(--border); border-radius: 4px; padding: 3px 5px; font-size: 11px;
  }
  #loading {
    position: fixed; inset: 0; background: var(--bg); z-index: 99;
    display: flex; align-items: center; justify-content: center; font-size: 15px; color: var(--accent);
  }
</style>
</head>
<body>
<div id="loading">Decompressing live terrain &amp; gold grid...</div>

<header id="topbar">
  <div class="topbar-left">
    <span class="brand">GROUNDWORK MINE MANAGER</span>
    <button id="tab-btn-map" class="tab-btn active" onclick="switchTab('map')">Live Map</button>
    <button id="tab-btn-editor" class="tab-btn" onclick="switchTab('editor')">Save Editor</button>
  </div>
  <div class="topbar-right">
    <span id="top-queue-pill" class="pill dirty" style="display:none;cursor:pointer" onclick="scrollToQueueCard()" title="Click to jump to Queued Edits"><span class="status-dot dirty"></span><span id="top-queue-text">Queued (0)</span></span>
    <span class="topbar-slot">
      <select id="slot-select" onchange="switchSlot(this.value)" title="Select save slot"></select>
      <button id="btn-reload-slot" type="button" onclick="switchSlot(document.getElementById('slot-select').value)" title="Reload current slot from disk">↻</button>
      <span id="slot-status" class="topbar-commit"></span>
    </span>
    <span id="top-dirty-pill" class="pill dirty" style="display:none"><span class="status-dot dirty"></span>Unsaved changes</span>
    <span id="game-status-pill" class="pill"><span class="status-dot ok"></span>Checking game...</span>
  </div>
</header>

<div id="save-banner" role="status" aria-live="polite">
  <span id="save-banner-icon"></span>
  <span id="save-banner-text"></span>
  <button id="save-banner-close" type="button" title="Dismiss" onclick="hideSaveBanner()">&times;</button>
</div>

<div id="view-map" class="app-view active">
<aside id="sidebar">
  <div class="sidebar-hdr">
    <h1 id="title">Groundwork Mine Manager</h1>
    <div class="subtitle" id="subtitle">Loading save metadata...</div>
  </div>

  <nav class="sidebar-tabs" aria-label="Sidebar sections">
    <button id="stab-btn-tools" type="button" class="stab-btn active" onclick="switchSidebarTab('tools')">Tools</button>
    <button id="stab-btn-layers" type="button" class="stab-btn" onclick="switchSidebarTab('layers')">Layers</button>
    <button id="stab-btn-utils" type="button" class="stab-btn" onclick="switchSidebarTab('utils')">Utilities</button>
  </nav>

  <div class="card" id="queue-card" style="display:none;border-color:rgba(240,200,50,0.45)">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:6px">
      <h2 style="margin:0;color:var(--accent)">Queued Edits (<span id="queue-count">0</span>)</h2>
      <button type="button" style="padding:2px 6px;font-size:10px" onclick="clearEditQueue()">Clear</button>
    </div>
    <div id="queue-list" class="queue-list"></div>
    <button id="btn-apply-queue" class="export-btn" onclick="applyQueuedEdits()" style="margin-top:6px">Apply All Queued (0)</button>
    <div class="export-meta" id="queue-status" style="margin-top:4px"></div>
  </div>

  <div id="stab-tools" class="sidebar-pane active">
    <div class="card">
      <h2>Tool Mode</h2>
      <div class="mode-bar">
        <button id="btn-inspect" class="active" onclick="setMode('inspect')">Inspect</button>
        <button id="btn-slice" onclick="setMode('slice')">Draw Slice</button>
        <button id="btn-plan" onclick="setMode('plan')">Plan Dig</button>
        <button id="btn-road" onclick="setMode('road')">Build Road</button>
        <button id="btn-pipe" onclick="setMode('pipe')">Add Pipe</button>
        <button id="btn-wash_plant" onclick="setMode('wash_plant')">Wash Plant</button>
      </div>
      <div style="font-size:11px;color:var(--muted);margin-top:6px" id="mode-hint">
        Click any cell or marker to inspect live depth &amp; cut/fill. Drag to pan, scroll to zoom.
      </div>
    </div>

    <div class="card" id="planner-card" style="display:none">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:4px">
        <h2 style="margin:0">Dig Planner</h2>
        <div style="display:flex;gap:4px">
          <button id="btn-plan-undo" type="button" style="padding:2px 6px;font-size:11px" onclick="undoPlanPoint()" title="Remove last point">Undo</button>
          <button id="btn-plan-convert" type="button" style="padding:2px 6px;font-size:11px;display:none" onclick="convertBoxToPlanPoints()" title="Convert rectangle corners to editable polygon points">→ Pts</button>
          <button type="button" style="padding:2px 6px;font-size:11px" onclick="clearPlan()">Clear</button>
        </div>
      </div>
      <div class="soil-edit-row" style="grid-template-columns:80px 1fr;margin-bottom:6px">
        <span style="color:var(--muted)">Area Shape</span>
        <select id="plan-shape-mode" onchange="onPlanShapeModeChange()">
          <option value="poly_straight" selected>Multi-point (straight edges)</option>
          <option value="poly_smooth">Multi-point (smooth curve)</option>
          <option value="box">Box (rotated rectangle)</option>
        </select>
      </div>
      <div id="planner-body"></div>
      <div id="plan-poly-controls">
        <div id="plan-waypoints-list" class="road-waypoints-list">
          <div style="font-size:11px;color:var(--muted);padding:2px">Click map to add dig boundary points (3+ needed).</div>
        </div>
        <div class="road-hint">Click map to add · drag pins · click edge to insert · right-click to delete.</div>
      </div>
      <div id="plan-box-controls" style="display:none">
        <div class="plan-dims">
          <label class="plan-dim"><span>Center X (m)</span><input type="number" id="plan-cx" step="1" oninput="applyPlanInputs()" /></label>
          <label class="plan-dim"><span>Center Z (m)</span><input type="number" id="plan-cz" step="1" oninput="applyPlanInputs()" /></label>
          <label class="plan-dim"><span>Width (m)</span><input type="number" id="plan-w" min="1" step="1" oninput="applyPlanInputs()" /></label>
          <label class="plan-dim"><span>Length (m)</span><input type="number" id="plan-h" min="1" step="1" oninput="applyPlanInputs()" /></label>
        </div>
        <div class="plan-angle-row">
          <span>Angle (°)</span>
          <input type="range" id="plan-angle-slider" min="-180" max="180" step="1" value="0" oninput="setPlanAngleDeg(parseFloat(this.value))" />
          <input type="number" id="plan-angle" min="-180" max="180" step="1" value="0" oninput="applyPlanInputs()" />
          <button onclick="setPlanAngleDeg(0)" title="Reset angle to 0°">0°</button>
        </div>
      </div>
      <div class="soil-box" id="plan-slice-box">
        <div class="section-subhdr" style="display:flex;justify-content:space-between;align-items:center">
          <span>Cross-Section Sweep</span>
          <label style="display:inline-flex;align-items:center;gap:4px;font-weight:500;text-transform:none;letter-spacing:0;cursor:pointer;color:var(--text)">
            <input type="checkbox" id="plan-slice-enable" onchange="onPlanSliceToggle()" disabled /> Live Slice
          </label>
        </div>
        <div class="soil-edit-row" style="grid-template-columns:46px 1fr">
          <span style="color:var(--muted)">Axis</span>
          <select id="plan-slice-axis" onchange="onPlanSliceControlChange()" disabled>
            <option value="u" id="plan-slice-opt-u">West → East (sweep N–S)</option>
            <option value="v" id="plan-slice-opt-v">North → South (sweep W–E)</option>
          </select>
        </div>
        <div class="soil-edit-row" style="grid-template-columns:46px 1fr 34px;align-items:center">
          <span style="color:var(--muted)">Sweep</span>
          <input type="range" id="plan-slice-pos" min="0" max="100" step="1" value="50" oninput="onPlanSliceControlChange(true)" disabled />
          <span class="unit" id="plan-slice-pos-lbl" style="text-align:right">50%</span>
        </div>
        <div id="plan-slice-meta" style="font-size:10px;color:var(--muted)">Place a dig area to sweep a cross-section.</div>
      </div>
      <div class="soil-box">
        <div class="section-subhdr">Terrain &amp; Soil</div>
        <div class="soil-presets">
          <span>Soil Presets:</span>
          <button type="button" onclick="applySoilPreset('firm_road')">Firm Road</button>
          <button type="button" onclick="applySoilPreset('pre_rip')">Pre-Rip</button>
          <button type="button" onclick="applySoilPreset('dry_mud')">Dry Mud</button>
          <button type="button" onclick="applySoilPreset('restore_grass')">Restore Grass</button>
        </div>
        <div id="soil-material-field"></div>
        <div style="display:flex;flex-direction:column;gap:4px">
          <div class="soil-edit-row" style="grid-template-columns:86px 1fr">
            <span style="color:var(--muted)">Terrain Grade</span>
            <select id="soil-grade-mode" onchange="onGradeModeChange()">
              <option value="none">None (keep height)</option>
              <option value="slope_fit">Natural slope (match edges)</option>
              <option value="slope_ramp">Planned directional slope</option>
              <option value="level_high">Level flat to highest point</option>
            </select>
          </div>
          <div id="soil-slope-controls" style="display:none;flex-direction:column;gap:4px">
            <div class="soil-edit-row" style="grid-template-columns:86px 1fr">
              <span style="color:var(--muted)">Slope Dir</span>
              <select id="soil-slope-dir" onchange="onSlopeControlsChange()">
                <option value="north_south">North → South (high to low)</option>
                <option value="south_north">South → North (high to low)</option>
                <option value="west_east">West → East (high to low)</option>
                <option value="east_west">East → West (high to low)</option>
              </select>
            </div>
            <div class="soil-edit-row" style="grid-template-columns:86px 1fr">
              <span style="color:var(--muted)">Anchor</span>
              <select id="soil-slope-anchor" onchange="onSlopeControlsChange()">
                <option value="match_ends">Match high→low edges</option>
                <option value="high">Anchor high edge</option>
                <option value="low">Anchor low edge</option>
                <option value="center">Anchor box center</option>
              </select>
            </div>
            <div class="soil-edit-row" style="grid-template-columns:86px 62px 1fr">
              <span style="color:var(--muted)">Slope Angle</span>
              <input type="number" id="soil-slope-angle" min="0" max="30" step="0.5" value="6" disabled oninput="onSlopeControlsChange()" />
              <span class="unit" id="soil-slope-pct">10.5% grade</span>
            </div>
          </div>
          <div id="soil-level-info" style="font-size:10px;color:var(--muted)"></div>
        </div>
        <details class="adv-details">
          <summary>Advanced Soil Settings</summary>
          <div class="adv-body">
            <div id="plan-soil-stats" style="font-size:11px;color:var(--muted)">Inspecting area...</div>
            <div id="soil-edit-fields" style="display:flex;flex-direction:column;gap:4px"></div>
            <div id="soil-blend-row" class="soil-edit-row" style="display:none;grid-template-columns:1fr 62px 24px">
              <span style="color:var(--muted)">Edge Blend Skirt</span>
              <input type="number" id="soil-edge-blend" min="0" max="15" step="0.5" value="3" oninput="drawOverlay()" />
              <span class="unit">m</span>
            </div>
            <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer;margin-top:2px">
              <input type="checkbox" id="soil-clear-buried" onchange="updateSoilApplyBtn()" />
              <span>Clear buried surface layers in box (<span id="soil-buried-cnt">0</span>)</span>
            </label>
          </div>
        </details>
        <div class="action-pair" style="margin-top:4px">
          <button id="btn-queue-soil" type="button" class="queue-add-btn" onclick="queueSoilEdit()" disabled>+ Queue</button>
          <button id="btn-apply-soil" class="export-btn" onclick="applySoilEditsInBox()" disabled>Apply Soil Edits to Area</button>
        </div>
        <div class="export-meta" id="soil-edit-status"></div>
      </div>
      <div class="export-box">
        <div class="section-subhdr">Water &amp; Tailings</div>
        <div class="action-pair">
          <button id="btn-queue-drain" type="button" class="queue-add-btn" onclick="queueDrainWater()" disabled>+ Queue</button>
          <button id="btn-drain-water" class="cyan-btn" onclick="drainWaterInBox()">Drain Water in Area (0)</button>
        </div>
        <div class="export-meta" id="drain-status"></div>
        <div class="action-pair" style="margin-top:2px">
          <button id="btn-queue-tailings" type="button" class="queue-add-btn" onclick="queueClearTailings()" disabled>+ Queue</button>
          <button id="btn-clear-tailings" class="danger-btn" onclick="clearTailingsInBox()" disabled>Clear &amp; Flatten Tailings (0)</button>
        </div>
        <div class="export-meta" id="tailings-status"></div>
        <div class="section-subhdr">Marker Poles</div>
        <div class="export-row">
          <span style="color:var(--muted)">Pole Spacing</span>
          <select id="pole-spacing" onchange="updatePlanPreview()">
            <option value="0">Corners only</option>
            <option value="2">Every 2 m</option>
            <option value="5" selected>Every 5 m</option>
            <option value="10">Every 10 m</option>
          </select>
        </div>
        <div class="action-pair">
          <button id="btn-queue-poles" type="button" class="queue-add-btn" onclick="queueMarkerPoles()" disabled>+ Queue</button>
          <button id="btn-export-poles" class="export-btn" onclick="exportMarkerPoles()">Export Marker Poles (0)</button>
        </div>
        <span id="export-target" style="display:none"></span>
        <div class="export-meta" id="export-status"></div>
      </div>
    </div>

    <div class="card" id="road-card" style="display:none">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:4px">
        <h2 style="margin:0">Road Builder</h2>
        <div style="display:flex;gap:4px">
          <button type="button" style="padding:2px 6px;font-size:11px" onclick="undoRoadPoint()" title="Remove last waypoint">Undo</button>
          <button type="button" style="padding:2px 6px;font-size:11px" onclick="reverseRoadPoints()" title="Reverse waypoint order">Reverse</button>
          <button type="button" style="padding:2px 6px;font-size:11px" onclick="clearRoad()">Clear</button>
        </div>
      </div>
      <div id="road-branches-bar" class="road-branches-bar"></div>
      <div class="soil-edit-row" style="grid-template-columns:80px 1fr;margin-top:4px">
        <span style="color:var(--muted)">Path Shape</span>
        <select id="road-curve-mode" onchange="onRoadBranchControlChange()">
          <option value="smooth" selected>Smooth curve (Catmull-Rom)</option>
          <option value="segmented">Straight segments (polyline)</option>
        </select>
      </div>
      <div id="road-waypoints-list" class="road-waypoints-list">
        <div style="font-size:11px;color:var(--muted);padding:2px">No waypoints yet.</div>
      </div>
      <div class="road-hint">Click to add · drag pins · right-click pin to delete · Shift-click road to loop.</div>
      <div style="margin-top:8px;padding-top:8px;border-top:1px solid var(--border);display:flex;flex-direction:column;gap:5px">
        <div class="soil-edit-row" style="grid-template-columns:1fr 62px 24px">
          <span style="color:var(--muted)">Road Width</span>
          <input type="number" id="road-width" min="3" max="40" step="0.5" value="7" oninput="onRoadWidthManualInput()" />
          <span class="unit">m</span>
        </div>
        <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
          <span style="color:var(--muted)">Elevation Profile</span>
          <select id="road-mode" onchange="onRoadProfileChange()">
            <option value="constant_grade">Smooth ramp (Start → End)</option>
            <option value="waypoint_grades">Follow waypoint elevations (smooth)</option>
            <option value="level_flat">As level as possible (max ramp slope)</option>
            <option value="planned_slope">Planned constant grade (° from Start)</option>
          </select>
        </div>
        <div id="road-level-controls" style="display:none;flex-direction:column;gap:4px">
          <div class="soil-edit-row" style="grid-template-columns:96px 62px 24px">
            <span style="color:var(--muted)">Max Ramp Slope</span>
            <input type="number" id="road-max-slope" min="1" max="20" step="0.5" value="6" oninput="updateRoadPreview()" />
            <span class="unit">°</span>
          </div>
          <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
            <span style="color:var(--muted)">Level Anchor</span>
            <select id="road-level-anchor" onchange="updateRoadPreview()">
              <option value="high">Anchor high end</option>
              <option value="avg">Anchor average elevation</option>
            </select>
          </div>
        </div>
        <div id="road-planned-controls" style="display:none;flex-direction:column;gap:4px">
          <div class="soil-edit-row" style="grid-template-columns:96px 62px 24px">
            <span style="color:var(--muted)">Grade from Start</span>
            <input type="number" id="road-planned-slope" min="-20" max="20" step="0.5" value="0" oninput="updateRoadPreview()" />
            <span class="unit">°</span>
          </div>
        </div>
        <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
          <span style="color:var(--muted)">Surface Material</span>
          <select id="road-material" onchange="updateRoadPreview()">
            <option value="-1">Keep existing soil</option>
            <option value="0">Sand (0)</option>
            <option value="1">Loam (1)</option>
            <option value="2">Clay (2)</option>
            <option value="3">Mud (3)</option>
            <option value="4" selected>Gravel (4)</option>
            <option value="5">Rocks (5)</option>
            <option value="6">Coarse Rocks (6)</option>
          </select>
        </div>
        <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
          <input type="checkbox" id="road-firm" checked onchange="updateRoadPreview()" />
          <span>Firm compacted road surface</span>
        </label>
        <details class="adv-details">
          <summary>Advanced Road Options</summary>
          <div class="adv-body">
            <div style="display:flex;justify-content:space-between;align-items:center;gap:4px">
              <span style="font-size:11px;color:var(--muted)">Machines Using Road</span>
              <span style="display:flex;gap:3px">
                <button type="button" style="padding:2px 5px;font-size:10px" onclick="selectRoadMachines('all')">All</button>
                <button type="button" style="padding:2px 5px;font-size:10px" onclick="selectRoadMachines('widest')">Widest</button>
                <button type="button" style="padding:2px 5px;font-size:10px" onclick="selectRoadMachines('none')">Clear</button>
              </span>
            </div>
            <div id="road-machine-list" class="road-machine-list"></div>
            <div class="soil-edit-row" style="grid-template-columns:1fr 62px 24px">
              <span style="color:var(--muted)">Side Clearance</span>
              <input type="number" id="road-clearance" min="0" max="10" step="0.5" value="1.5" oninput="onRoadClearanceOrMachinesChange()" />
              <span class="unit">m</span>
            </div>
            <div class="soil-edit-row" style="grid-template-columns:1fr 62px 24px">
              <span style="color:var(--muted)">Edge &amp; End Blend Skirt</span>
              <input type="number" id="road-blend" min="0" max="15" step="0.5" value="4" oninput="updateRoadPreview()" />
              <span class="unit">m</span>
            </div>
            <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
              <input type="checkbox" id="road-clear-buried" />
              <span>Clear buried surface layers</span>
            </label>
          </div>
        </details>
      </div>
      <div id="road-summary" style="margin-top:8px;padding-top:8px;border-top:1px solid var(--border);font-size:11px;color:var(--muted)">
        Click two or more waypoints on the map to lay out a road.
      </div>
      <div class="action-pair" style="margin-top:8px">
        <button id="btn-queue-road" type="button" class="queue-add-btn" onclick="queueBuildRoad()" disabled>+ Queue</button>
        <button id="btn-build-road" class="export-btn" onclick="buildRoadInSave()" disabled>Build Road in Save</button>
      </div>
      <div class="export-meta" id="road-status"></div>
    </div>

    <div class="card" id="pipe-card" style="display:none">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:4px">
        <h2 style="margin:0">Place Pipes (2.4 m)</h2>
        <button type="button" style="padding:2px 6px;font-size:11px" onclick="clearPipeDraft()">Clear</button>
      </div>
      <div style="display:flex;flex-direction:column;gap:5px">
        <div class="soil-edit-row" style="grid-template-columns:92px 1fr">
          <span style="color:var(--muted)">Material</span>
          <select id="pipe-add-material" onchange="updatePipeAddPreview()">
            <option value="concrete" selected>Concrete</option>
            <option value="steel">Steel</option>
          </select>
        </div>
        <div class="soil-edit-row" style="grid-template-columns:92px 62px 1fr">
          <span style="color:var(--muted)">Pipe Count</span>
          <input type="number" id="pipe-add-count" min="1" max="40" step="1" value="1" oninput="updatePipeAddPreview()" />
          <span class="unit">× 2.4 m</span>
        </div>
        <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
          <input type="checkbox" id="pipe-add-autoconnect" checked onchange="updatePipeAddPreview()" />
          <span>Auto-connect joints</span>
        </label>
        <div class="move-grid">
          <label class="move-dim"><span>Start X (m)</span><input type="number" id="pipe-add-x" step="0.5" oninput="onPipeDraftInput()" /></label>
          <label class="move-dim"><span>Start Z (m)</span><input type="number" id="pipe-add-z" step="0.5" oninput="onPipeDraftInput()" /></label>
        </div>
        <div class="plan-angle-row" style="margin-top:2px">
          <span>Yaw (°)</span>
          <input type="range" id="pipe-add-yaw-slider" min="-180" max="180" step="1" value="0" oninput="setPipeDraftYawDeg(parseFloat(this.value))" />
          <input type="number" id="pipe-add-yaw" min="-180" max="180" step="1" value="0" oninput="onPipeDraftInput()" style="width:54px" />
        </div>
        <div style="display:flex;gap:4px">
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgePipeDraftYaw(-90)">-90°</button>
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgePipeDraftYaw(90)">+90°</button>
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgePipeDraftYaw(180)">180°</button>
        </div>
        <div class="road-hint" style="margin-top:0">Shift-click a second point to aim &amp; span count.</div>
        <details class="adv-details">
          <summary>Advanced Pipe Options</summary>
          <div class="adv-body">
            <div class="soil-edit-row" style="grid-template-columns:92px 62px 24px">
              <span style="color:var(--muted)">Pitch</span>
              <input type="number" id="pipe-add-pitch" min="-45" max="45" step="0.5" value="0" oninput="updatePipeAddPreview()" />
              <span class="unit">°</span>
            </div>
            <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
              <input type="checkbox" id="pipe-add-follow-slope" onchange="updatePipeAddPreview()" />
              <span>Follow terrain slope (multi-pipe)</span>
            </label>
            <div class="soil-edit-row" style="grid-template-columns:92px 62px 24px" title="Positive rests above ground; negative buries underground">
              <span style="color:var(--muted)">Ground Offset</span>
              <input type="number" id="pipe-add-yoffset" min="-3" max="5" step="0.05" value="0.30" oninput="updatePipeAddPreview()" />
              <span class="unit">m</span>
            </div>
          </div>
        </details>
      </div>
      <div id="pipe-add-summary" style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);font-size:11px;color:var(--muted)">
        Click on the map to place a pipe start point.
      </div>
      <div class="action-pair" style="margin-top:8px">
        <button id="btn-queue-pipe" type="button" class="queue-add-btn" onclick="queueAddPipes()" disabled>+ Queue</button>
        <button id="btn-add-pipe" class="export-btn" onclick="addPipesInSave()" disabled>Add Pipe(s) to Save</button>
      </div>
      <div class="export-meta" id="pipe-add-status"></div>
    </div>

    <div class="card" id="wp-add-card" style="display:none">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;gap:4px">
        <h2 style="margin:0">Wash Plant &amp; Pad</h2>
        <button type="button" style="padding:2px 6px;font-size:11px" onclick="clearWashPlantDraft()">Clear</button>
      </div>
      <div style="display:flex;flex-direction:column;gap:5px">
        <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
          <span style="color:var(--muted)">Wash Plant</span>
          <select id="wp-target-select" onchange="onWpTargetSelectChange()"></select>
        </div>
        <div id="wp-target-hint" class="road-hint" style="margin-top:0"></div>
        <div class="move-grid">
          <label class="move-dim"><span>Center X (m)</span><input type="number" id="wp-add-x" step="0.5" oninput="onWpDraftInput()" /></label>
          <label class="move-dim"><span>Center Z (m)</span><input type="number" id="wp-add-z" step="0.5" oninput="onWpDraftInput()" /></label>
        </div>
        <div class="plan-angle-row" style="margin-top:2px">
          <span>Yaw (°)</span>
          <input type="range" id="wp-add-yaw-slider" min="-180" max="180" step="1" value="0" oninput="setWpDraftYawDeg(parseFloat(this.value))" />
          <input type="number" id="wp-add-yaw" min="-180" max="180" step="1" value="0" oninput="onWpDraftInput()" style="width:54px" />
        </div>
        <div style="display:flex;gap:4px">
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeWpDraftYaw(-90)">-90°</button>
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeWpDraftYaw(90)">+90°</button>
          <button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeWpDraftYaw(180)">180°</button>
        </div>
        <div id="wp-add-state-row" class="soil-edit-row" style="grid-template-columns:96px 1fr">
          <span style="color:var(--muted)">Placement State</span>
          <select id="wp-add-state" onchange="updateWashPlantAddPreview()">
            <option value="stowed" selected>Stowed (Transport)</option>
            <option value="set-up">Set Up (Deployed)</option>
          </select>
        </div>
      </div>
      <div style="margin-top:8px;padding-top:8px;border-top:1px solid var(--border);display:flex;flex-direction:column;gap:5px">
        <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
          <input type="checkbox" id="wp-fix-ground" checked onchange="updateWashPlantAddPreview()" />
          <span>Fix ground under wash plant</span>
        </label>
        <div id="wp-pad-controls" style="display:flex;flex-direction:column;gap:5px">
          <div class="soil-presets">
            <span>Pad Presets:</span>
            <button type="button" onclick="setWpPadPreset(0)">0m (Under)</button>
            <button type="button" onclick="setWpPadPreset(3)">3m</button>
            <button type="button" onclick="setWpPadPreset(5)">5m</button>
            <button type="button" onclick="setWpPadPreset(8)">8m</button>
          </div>
          <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
            <span style="color:var(--muted)">Pad Elevation</span>
            <select id="wp-pad-height-mode" onchange="updateWashPlantAddPreview()">
              <option value="level_avg" selected>Average ground (balanced)</option>
              <option value="level_high">Highest point (fill / dry)</option>
              <option value="level_center">Ground at plant center</option>
              <option value="custom">Custom elevation (m)</option>
            </select>
          </div>
          <div id="wp-pad-custom-row" class="soil-edit-row" style="display:none;grid-template-columns:96px 1fr 24px">
            <span style="color:var(--muted)">Target Elev</span>
            <input type="number" id="wp-pad-custom-y" step="0.1" value="0" oninput="updateWashPlantAddPreview()" />
            <span class="unit">m</span>
          </div>
          <div class="soil-edit-row" style="grid-template-columns:96px 1fr">
            <span style="color:var(--muted)">Surface Material</span>
            <select id="wp-pad-material" onchange="updateWashPlantAddPreview()">
              <option value="-1">Keep existing soil</option>
              <option value="0">Sand (0)</option>
              <option value="1">Loam (1)</option>
              <option value="2">Clay (2)</option>
              <option value="3">Mud (3)</option>
              <option value="4" selected>Gravel (4)</option>
              <option value="5">Rocks (5)</option>
              <option value="6">Coarse Rocks (6)</option>
            </select>
          </div>
          <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
            <input type="checkbox" id="wp-pad-firm" checked onchange="updateWashPlantAddPreview()" />
            <span>Firm compacted pad surface</span>
          </label>
          <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
            <input type="checkbox" id="wp-dry-area" checked onchange="updateWashPlantAddPreview()" />
            <span>Dry up water around pad</span>
          </label>
          <div style="margin-top:4px;padding-top:6px;border-top:1px solid var(--border);display:flex;flex-direction:column;gap:5px">
            <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
              <input type="checkbox" id="wp-hopper-ground" onchange="onWpHopperGroundToggle()" />
              <span>Ground-level hopper (dump truck bay)</span>
            </label>
            <div id="wp-hopper-controls" style="display:none;flex-direction:column;gap:4px;padding-left:16px">
              <div class="soil-edit-row" style="grid-template-columns:96px 1fr 24px">
                <span style="color:var(--muted)">Hopper Drop</span>
                <input type="number" id="wp-hopper-drop" min="1" max="5" step="0.25" value="3.0" oninput="updateWashPlantAddPreview()" />
                <span class="unit">m</span>
              </div>
              <div style="font-size:10px;color:var(--muted)">Recesses plant bay below pad so dump trucks back up flush to the hopper lip.</div>
            </div>
          </div>
          <div style="margin-top:2px;padding-top:6px;border-top:1px solid var(--border);display:flex;flex-direction:column;gap:5px">
            <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
              <input type="checkbox" id="wp-water-pit" onchange="updateWashPlantAddPreview()" />
              <span>Water capture pit (sluice runoff)</span>
            </label>
            <div id="wp-pit-controls" style="display:none;flex-direction:column;gap:5px;padding-left:16px">
              <div class="soil-edit-row" style="grid-template-columns:82px 1fr">
                <span style="color:var(--muted)">Pit Layout</span>
                <select id="wp-pit-layout" onchange="updateWashPlantAddPreview()">
                  <option value="split" selected>Two Separate Front Runoff Pools (L &amp; R)</option>
                  <option value="single">Single Front Runoff Pool</option>
                </select>
              </div>
              <div class="move-grid" style="grid-template-columns:repeat(3,1fr)">
                <label class="move-dim"><span>Depth m</span><input type="number" id="wp-pit-depth" min="1.2" max="4.5" step="0.25" value="2.0" oninput="updateWashPlantAddPreview()" /></label>
                <label class="move-dim"><span>Width m</span><input type="number" id="wp-pit-width" min="3" max="24" step="0.5" value="12.0" oninput="updateWashPlantAddPreview()" /></label>
                <label class="move-dim"><span>Front L m</span><input type="number" id="wp-pit-length" min="3" max="20" step="0.5" value="6.0" oninput="updateWashPlantAddPreview()" /></label>
              </div>
              <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
                <input type="checkbox" id="wp-drain-pipes" onchange="updateWashPlantAddPreview()" />
                <span>Buried drain pipes (driveable pad)</span>
              </label>
              <div id="wp-drain-controls" style="display:none;flex-direction:column;gap:5px;padding-left:14px">
                <div class="soil-edit-row" style="grid-template-columns:82px 1fr">
                  <span style="color:var(--muted)">Material</span>
                  <select id="wp-drain-material" onchange="updateWashPlantAddPreview()">
                    <option value="concrete" selected>Concrete</option>
                    <option value="steel">Steel</option>
                  </select>
                </div>
                <div class="soil-edit-row" style="grid-template-columns:82px 1fr">
                  <span style="color:var(--muted)">Direction</span>
                  <select id="wp-drain-dir" onchange="updateWashPlantAddPreview()">
                    <option value="both" selected>Both Sides</option>
                    <option value="right">Right Side</option>
                    <option value="left">Left Side</option>
                    <option value="rear">Rear</option>
                  </select>
                </div>
                <div class="move-grid">
                  <label class="move-dim"><span>Min Run m</span><input type="number" id="wp-drain-length" min="4.8" max="60" step="2.4" value="14.4" oninput="updateWashPlantAddPreview()" /></label>
                  <label class="move-dim"><span>Slope %</span><input type="number" id="wp-drain-slope" min="0.5" max="15" step="0.5" value="2.5" oninput="updateWashPlantAddPreview()" /></label>
                </div>
                <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
                  <input type="checkbox" id="wp-drain-outfall" checked onchange="updateWashPlantAddPreview()" />
                  <span>Excavate outfall settling pit</span>
                </label>
                <div id="wp-drain-outfall-size-row" class="soil-edit-row" style="grid-template-columns:82px 1fr 24px">
                  <span style="color:var(--muted)">Outfall Size</span>
                  <input type="number" id="wp-drain-outfall-size" min="4" max="16" step="0.5" value="6.0" oninput="updateWashPlantAddPreview()" />
                  <span class="unit">m</span>
                </div>
              </div>
            </div>
          </div>
          <details class="adv-details">
            <summary>Advanced Pad Options</summary>
            <div class="adv-body">
              <label id="wp-pad-deployed-row" style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
                <input type="checkbox" id="wp-pad-deployed" checked onchange="updateWashPlantAddPreview()" />
                <span>Size pad for deployed footprint (6.4 × 20.7 m)</span>
              </label>
              <div class="move-grid">
                <label class="move-dim"><span>Front (Hopper) m</span><input type="number" id="wp-pad-front" min="0" max="40" step="0.5" value="4" oninput="updateWashPlantAddPreview()" /></label>
                <label class="move-dim"><span>Rear (Tailings) m</span><input type="number" id="wp-pad-rear" min="0" max="40" step="0.5" value="4" oninput="updateWashPlantAddPreview()" /></label>
                <label class="move-dim"><span>Left Side m</span><input type="number" id="wp-pad-left" min="0" max="40" step="0.5" value="4" oninput="updateWashPlantAddPreview()" /></label>
                <label class="move-dim"><span>Right Side m</span><input type="number" id="wp-pad-right" min="0" max="40" step="0.5" value="4" oninput="updateWashPlantAddPreview()" /></label>
              </div>
              <div class="soil-edit-row" style="grid-template-columns:1fr 62px 24px">
                <span style="color:var(--muted)">Edge Blend Skirt</span>
                <input type="number" id="wp-pad-blend" min="0" max="15" step="0.5" value="4" oninput="updateWashPlantAddPreview()" />
                <span class="unit">m</span>
              </div>
              <label style="display:flex;align-items:center;gap:6px;font-size:11px;color:var(--text);cursor:pointer">
                <input type="checkbox" id="wp-pad-clear-buried" />
                <span>Clear buried surface layers</span>
              </label>
            </div>
          </details>
        </div>
      </div>
      <div id="wp-add-summary" style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);font-size:11px;color:var(--muted)">
        Click on the map to place a wash plant and adjustable pad.
      </div>
      <div class="action-pair" style="margin-top:8px">
        <button id="btn-queue-wp" type="button" class="queue-add-btn" onclick="queueAddWashPlant()" disabled>+ Queue</button>
        <button id="btn-add-wp" class="export-btn" onclick="addWashPlantInSave()" disabled>Add Wash Plant to Save</button>
      </div>
      <div class="export-meta" id="wp-add-status"></div>
    </div>

    <div class="card" id="inspector-card">
      <h2>Point Inspector</h2>
      <div id="inspector-body" style="color:var(--muted)">Click anywhere on the map.</div>
    </div>
  </div>

  <div id="stab-layers" class="sidebar-pane">
    <div class="card">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px">
        <h2 style="margin:0">Map Layers</h2>
        <button type="button" id="btn-reset-prefs" style="padding:2px 6px;font-size:10px" onclick="resetUiPrefs()" title="Reset saved layer and tool settings to defaults">Reset</button>
      </div>

      <div class="layer-group-hdr">Terrain &amp; Gold</div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-topo" onchange="toggleTopoPanel(); renderBase()"> <span class="swatch swatch-topo"></span> Topography (Contours)</label></div>
      <div id="topo-panel" style="display:none;margin:4px 0 6px;padding:6px 8px;background:var(--bg);border:1px solid var(--border);border-radius:6px">
        <div class="soil-edit-row" style="grid-template-columns:72px 1fr;margin-bottom:4px">
          <span style="color:var(--muted)">Interval</span>
          <select id="topo-interval" onchange="invalidateTopoCache(); updateTopoMeta(); drawOverlay()">
            <option value="0.5">0.5 m (fine)</option>
            <option value="1" selected>1 m</option>
            <option value="2">2 m</option>
            <option value="5">5 m</option>
            <option value="10">10 m</option>
          </select>
        </div>
        <div class="toggle-row" style="padding:2px 0"><label><input type="checkbox" id="topo-tint" checked onchange="renderBase()"> Elevation shading</label></div>
        <div class="toggle-row" style="padding:2px 0"><label><input type="checkbox" id="topo-labels" checked onchange="drawOverlay()"> Contour labels</label></div>
        <div id="topo-range-meta" style="font-size:10px;color:var(--muted);margin-top:3px"></div>
      </div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-gold" checked onchange="renderBase()"> <span class="swatch swatch-gold"></span> Gold Seams (1–8)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-digs" checked onchange="renderBase()"> <span class="swatch swatch-cut"></span> Your Digs (Cut / Fill)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-stock" checked onchange="renderBase()"> <span class="swatch swatch-stock"></span> Stockpiled Paydirt</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-tailings" checked onchange="renderBase()"> <span class="swatch swatch-tailings"></span> Washed Tailings (<span id="cnt-tailings">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-materials" onchange="toggleMaterialFilterPanel(); renderBase()"> <span class="swatch swatch-mat"></span> Material Type (Soil)</label></div>
      <div id="mat-filter-panel" style="display:none;margin:4px 0 6px;padding:6px 8px;background:var(--bg);border:1px solid var(--border);border-radius:6px"></div>

      <div class="layer-group-hdr">Water</div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-water" checked onchange="renderBase()"> <span class="swatch swatch-water"></span> Live Water / Pits</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-water-sources" checked onchange="drawOverlay()"> <span class="swatch swatch-water-src"></span> Water Sources (<span id="cnt-water-sources">0</span>)</label></div>

      <div class="layer-group-hdr">Equipment &amp; Site</div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-wp" checked onchange="drawOverlay()"> <span class="swatch swatch-wp"></span> Wash Plants (<span id="cnt-wp">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-gold-room" checked onchange="drawOverlay()"> <span class="swatch swatch-gold-room"></span> Gold Room &amp; Tables (<span id="cnt-gold-room">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-veh" checked onchange="drawOverlay()"> <span class="swatch swatch-veh"></span> Vehicles (<span id="cnt-veh">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-equip" checked onchange="drawOverlay()"> <span class="swatch swatch-equip"></span> Conveyors &amp; Trailers (<span id="cnt-equip">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-pipes" checked onchange="drawOverlay()"> <span class="swatch swatch-pipe"></span> Pipes &amp; Hoses (<span id="cnt-pipes">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-bore" checked onchange="drawOverlay()"> <span class="swatch swatch-bore"></span> Boreholes (<span id="cnt-bore">0</span>)</label></div>
      <div class="toggle-row"><label><input type="checkbox" id="ly-poles" checked onchange="drawOverlay()"> <span class="swatch swatch-pole"></span> Marker Poles (<span id="cnt-poles">0</span>)</label></div>

      <details class="adv-details">
        <summary>More Layers</summary>
        <div class="adv-body">
          <div class="toggle-row"><label><input type="checkbox" id="ly-sheet-piling" checked onchange="drawOverlay()"> <span class="swatch swatch-sheet-piling"></span> Sheet Pilings (<span id="cnt-sheet-piling">0</span>)</label></div>
          <div class="toggle-row"><label><input type="checkbox" id="ly-bricks" checked onchange="drawOverlay()"> <span class="swatch swatch-bricks"></span> Bricks &amp; Concrete (<span id="cnt-bricks">0</span>)</label></div>
          <div class="toggle-row"><label><input type="checkbox" id="ly-buildings" checked onchange="drawOverlay()"> <span class="swatch swatch-buildings"></span> Placed Buildings (<span id="cnt-buildings">0</span>)</label></div>
          <div class="toggle-row"><label><input type="checkbox" id="ly-pallets" checked onchange="drawOverlay()"> <span class="swatch swatch-pallet"></span> Pallets (<span id="cnt-pallets">0</span>)</label></div>
          <div class="toggle-row"><label><input type="checkbox" id="ly-marks" checked onchange="drawOverlay()"> <span class="swatch swatch-mark"></span> Spray Markings (<span id="cnt-marks">0</span>)</label></div>
        </div>
      </details>
    </div>

    <div class="card">
      <h2>Gold Filters</h2>
      <div class="slider-row" style="margin-top:0">
        <div class="hdr"><span>Min Gold Grade</span><strong id="lbl-min-grade">1</strong></div>
        <input type="range" id="fl-min-grade" min="1" max="8" value="1" oninput="document.getElementById('lbl-min-grade').textContent=this.value; renderBase();" />
      </div>
      <div class="slider-row">
        <div class="hdr"><span>Max Live Dig Depth</span><strong id="lbl-max-depth">All</strong></div>
        <input type="range" id="fl-max-depth" min="0" max="30" step="0.5" value="30" oninput="document.getElementById('lbl-max-depth').textContent=this.value>=30?'All':this.value+' m'; renderBase();" />
      </div>
      <div class="toggle-row" style="margin-top:4px">
        <label><input type="checkbox" id="fl-dry" onchange="renderBase()"> Dry ground only</label>
      </div>
    </div>
  </div>

  <div id="stab-utils" class="sidebar-pane">
    <div class="card">
      <h2>Live Save Summary</h2>
      <div class="kpi-grid" id="kpis"></div>
    </div>

    <div class="card">
      <h2>Find Shallow Gold (Live)</h2>
      <button style="width:100%" onclick="findShallowSpots()">Scan Current Surface</button>
      <div class="spot-list" id="spot-list"></div>
    </div>

    <div class="card">
      <h2>Jump to Coordinates</h2>
      <div class="coord-row">
        <input type="number" id="jump-x" placeholder="X" />
        <input type="number" id="jump-z" placeholder="Z" />
        <button onclick="jumpToInput()">Go</button>
      </div>
    </div>

    <div class="card" id="pallet-card">
      <h2>Pallet Cleanup</h2>
      <div id="pallet-summary" style="font-size:11px;color:var(--muted);margin-bottom:6px"></div>
      <div class="export-row" style="margin-bottom:6px">
        <span style="color:var(--muted)">Scope</span>
        <select id="pallet-delete-mode" onchange="updatePalletCleanupUI()" style="flex:1;min-width:0">
          <option value="pipe">Pipe pallets only</option>
          <option value="supply">All supply pallets (excl. gold)</option>
          <option value="all">All pallets (incl. gold)</option>
        </select>
      </div>
      <div class="action-pair">
        <button id="btn-queue-pallets" type="button" class="queue-add-btn" onclick="queueDeletePallets()">+ Queue</button>
        <button id="btn-delete-pallets" class="danger-btn" onclick="deletePallets()">Delete Pipe Pallets (0)</button>
      </div>
      <div class="export-meta" id="pallet-delete-status" style="margin-top:4px"></div>
    </div>
  </div>
</aside>

<main id="main">
  <div id="map-wrap">
    <canvas id="map"></canvas>
    <div id="hud">
      <span id="hud-coords">X —  Z —</span>
      <button onclick="fitMap()">Fit Map</button>
      <button onclick="zoomBy(1.35)">+</button>
      <button onclick="zoomBy(1/1.35)">−</button>
    </div>
    <div id="legend">
      <span>Grade:</span>
      <div class="g-bar" id="grade-legend"></div>
      <span style="margin-left:6px;display:inline-flex;align-items:center;gap:4px"><span class="swatch swatch-cut"></span> Cut</span>
      <span style="display:inline-flex;align-items:center;gap:4px"><span class="swatch swatch-fill"></span> Fill</span>
      <span style="display:inline-flex;align-items:center;gap:4px"><span class="swatch swatch-tailings"></span> Tailings</span>
      <span id="mat-legend-items" style="display:none;align-items:center;gap:6px;flex-wrap:wrap"></span>
      <span id="topo-legend-item" style="display:none;align-items:center;gap:4px"><span class="swatch swatch-topo"></span> <span id="topo-legend-text">Topo (1m)</span></span>
    </div>
  </div>

  <section id="slice-panel">
    <div class="slice-hdr">
      <div><strong style="color:var(--accent)">Cross-Section Profile</strong> <span id="slice-info" style="color:var(--muted);margin-left:8px"></span></div>
      <div style="display:flex;gap:8px;align-items:center">
        <span id="slice-hover" style="font-size:11px;color:var(--text);font-variant-numeric:tabular-nums"></span>
        <select id="slice-ymode" onchange="drawSliceChart(-1)" title="Vertical axis mode">
          <option value="elev" selected>Elevation (m)</option>
          <option value="depth">Depth Below Surface (m)</option>
        </select>
        <select id="slice-scale" onchange="drawSliceChart(-1)" title="Horizontal profile scale">
          <option value="0" selected>Fit</option>
          <option value="4">4 px/m</option>
          <option value="8">8 px/m</option>
          <option value="16">16 px/m</option>
        </select>
        <button style="padding:3px 8px;font-size:11px" onclick="clearSlice()">Close</button>
      </div>
    </div>
    <div id="slice-wrap"><canvas id="slice-canvas"></canvas></div>
  </section>
</main>
</div>

<div id="view-editor" class="app-view">
  <div id="ed-static-notice" style="display:none">
    <h2 style="color:var(--accent);margin-bottom:8px">Interactive Save Editor Unavailable</h2>
    <p>Start via <code>python mine_manager.py --serve</code> to use the interactive Save Editor.</p>
  </div>
  <div id="editor-shell">
    <nav id="ed-nav">
      <button class="ed-nav-btn active" data-page="money" onclick="switchEditorPage('money')">Money</button>
      <button class="ed-nav-btn" data-page="fleet" onclick="switchEditorPage('fleet')">Fleet</button>
      <button class="ed-nav-btn" data-page="world" onclick="switchEditorPage('world')">Player &amp; World</button>
      <button class="ed-nav-btn" data-page="gold" onclick="switchEditorPage('gold')">Gold</button>
      <button class="ed-nav-btn" data-page="raw" onclick="switchEditorPage('raw')">Raw Editor</button>
      <button class="ed-nav-btn" data-page="info" onclick="switchEditorPage('info')">Save Info</button>
    </nav>
    <div id="ed-main">
      <div id="ed-bar">
        <div id="ed-bar-left">
          <span id="ed-page-title">Money</span>
          <span id="ed-dirty-badge" class="pill dirty" style="display:none"><span class="status-dot dirty"></span>Dirty</span>
        </div>
        <div id="ed-bar-right">
          <span id="ed-status"></span>
          <button id="btn-ed-discard" onclick="discardEditorChanges()">Discard</button>
          <button id="btn-ed-save" class="amber-btn" onclick="saveEditorChanges()">Save Changes</button>
        </div>
      </div>
      <div id="ed-content">
        <section id="ed-page-money" class="ed-page active"></section>
        <section id="ed-page-fleet" class="ed-page"></section>
        <section id="ed-page-world" class="ed-page"></section>
        <section id="ed-page-gold" class="ed-page"></section>
        <section id="ed-page-raw" class="ed-page"></section>
        <section id="ed-page-info" class="ed-page"></section>
      </div>
    </div>
  </div>
</div>

<script>
let META = __META_JSON__;
const APP_CONFIG = __APP_CONFIG_JSON__;
const BLOB_B64 = "__BLOB_B64__";

// Cividis-inspired perceptually uniform 8-step scale (deuteranomaly-safe)
const GRADE_COLORS = [
  [0, 0, 0],
  [28, 56, 114],
  [52, 82, 132],
  [82, 108, 134],
  [116, 132, 132],
  [152, 156, 118],
  [190, 178, 94],
  [228, 202, 62],
  [255, 236, 98]
];

let W = META.width, HALF = META.size_m / 2, CELL = META.cell_m;
let curH, baseH, seamTop, seamThk, waterD, tailD, gradeArr, flagsArr, matArr;
let offCanvas, offCtx, imgData;
let mapCanvas, ctx;
let camX = W / 2, camY = W / 2, zoom = 1;
let mode = "inspect";
let isDragging = false, dragStart = null, didDrag = false, dragButton = 0;
let pin = null, sliceA = null, sliceB = null, sliceSamples = [], sliceWaypoints = [], sliceSource = null;
let planA = null, planBox = null, planDrag = null, exportedPoles = [], lastPlanWetCells = 0, lastPlanTailingsCells = 0, lastPlanTailingsM3 = 0, lastPlanMinH = null, lastPlanMaxH = null;
let planShapeMode = "poly_straight"; // "poly_straight" | "poly_smooth" | "box"
let planPoints = [], planPointDragIdx = null;
let selectedEntity = null; // null | { kind: "vehicle" | "wash_plant" | "water_pump" | "pipe" | "structure", idx: number }
let entityDrag = null; // null | { kind, idx, entityKey, mode: "move" | "rotate", startGrid, origX, origZ, origYaw, moveInterior }
let entityOriginals = new Map(); // entityKey -> { kind, idx, x, z, yaw, interior? }
let editQueue = []; // [{ id, type, label, summary, entityKey?, payload }]
let nextQueueOpId = 1;
let pipeDraft = null; // null | { x, z, yaw }
let pipeDraftDrag = null; // null | { mode: "move" | "rotate", startGrid, origX, origZ, origYaw }
let wpDraft = null; // null | { x, z, yaw }
let wpDraftDrag = null; // null | { mode: "move" | "rotate" | "front" | "rear" | "left" | "right", startGrid, origX, origZ, origYaw, origMargins }
let roadBranches = [{
  name: "Main",
  waypoints: [],
  parentBranch: null,
  attachStart: false,
  endParentBranch: null,
  attachEnd: false,
  roadWidthM: 7,
  curveMode: "smooth",
  roadMode: "constant_grade",
  maxSlopeDeg: 6,
  plannedSlopeDeg: 0,
  levelAnchor: "high",
}];
let activeRoadIdx = 0;
let roadPoints = roadBranches[0].waypoints, roadDragIdx = null;
let roadMaskCanvas = null;
let roadSelectedVehicles = new Set();
let roadWidthManual = false;
let saveBannerTimer = null;
let soilPointReqId = 0;
let soilBoxTimer = null, soilBoxReqId = 0;
let elevMinM = 0, elevMaxM = 40;
let topoCache = null; // { intervalM, minorPath, majorPath, labels }
let suppressPrefsSave = false;
let uiPrefDefaults = null;
let savedRoadMachineKeys = null;
const UI_PREF_STORAGE_KEY = "groundwork_live_map_prefs_v1";

function hideSaveBanner() {
  if (saveBannerTimer) { clearTimeout(saveBannerTimer); saveBannerTimer = null; }
  const el = document.getElementById("save-banner");
  if (el) el.className = "";
}

function showSaveBanner(state, text) {
  const el = document.getElementById("save-banner");
  const iconEl = document.getElementById("save-banner-icon");
  const textEl = document.getElementById("save-banner-text");
  if (!el || !iconEl || !textEl) return;
  if (saveBannerTimer) { clearTimeout(saveBannerTimer); saveBannerTimer = null; }
  el.className = `visible ${state}`;
  if (state === "saving") {
    iconEl.innerHTML = `<span class="save-spinner"></span>`;
  } else if (state === "done") {
    iconEl.textContent = "✓";
    saveBannerTimer = setTimeout(() => { hideSaveBanner(); }, 8000);
  } else if (state === "error") {
    iconEl.textContent = "✕";
  } else {
    iconEl.textContent = "";
  }
  textEl.textContent = text;
}

function showCommitIds() {
  return Boolean(APP_CONFIG && APP_CONFIG.show_commit_ids);
}

function commitTag(commitSeq) {
  return (showCommitIds() && commitSeq != null) ? ` (commit #${commitSeq})` : "";
}

function syncCommitIndicators(commitSeq) {
  if (commitSeq == null) return;
  META.commit_seq = commitSeq;
  const showIds = showCommitIds();
  const slotStatusEl = document.getElementById("slot-status");
  if (slotStatusEl) slotStatusEl.textContent = showIds ? `#${commitSeq}` : "";
  const topSlotEl = document.getElementById("top-slot-pill");
  if (topSlotEl) topSlotEl.textContent = showIds ? `${APP_CONFIG.source_save || "save"} · #${commitSeq}` : (APP_CONFIG.source_save || "save");
}

function switchSidebarTab(tab) {
  const valid = (tab === "layers" || tab === "utils") ? tab : "tools";
  for (const k of ["tools", "layers", "utils"]) {
    const btn = document.getElementById("stab-btn-" + k);
    const pane = document.getElementById("stab-" + k);
    if (btn) btn.classList.toggle("active", k === valid);
    if (pane) pane.classList.toggle("active", k === valid);
  }
}
const SOIL_MATERIALS = [
  { id: 0, name: "Sand",         rgb: [238, 210, 128], hex: "#eed280" },
  { id: 1, name: "Loam",         rgb: [138, 102,  72], hex: "#8a6648" },
  { id: 2, name: "Clay",         rgb: [213,  94,   0], hex: "#d55e00" },
  { id: 3, name: "Mud",          rgb: [  0, 114, 178], hex: "#0072b2" },
  { id: 4, name: "Gravel",       rgb: [186, 194, 204], hex: "#bac2cc" },
  { id: 5, name: "Rocks",        rgb: [156, 112, 184], hex: "#9c70b8" },
  { id: 6, name: "Coarse Rocks", rgb: [204, 121, 167], hex: "#cc79a7" },
];
const SOIL_MATERIAL_BY_ID = Object.fromEntries(SOIL_MATERIALS.map(m => [m.id, m]));
function formatMaterialName(id) {
  if (id === null || id === undefined || id === "" || Number(id) === 255) return "—";
  const num = Number(id);
  if (!Number.isFinite(num)) return String(id);
  const info = SOIL_MATERIAL_BY_ID[num];
  return info ? `${info.name} (${num})` : `#${num}`;
}
const SOIL_EDIT_META = [
  { key: "loose_depth",              label: "Loose Depth",       unit: "m",     min: 0,   max: 20,  step: 0.05, digits: 3, isInt: false },
  { key: "moisture",                 label: "Moisture",          unit: "0–1",   min: 0,   max: 1,   step: 0.05, digits: 2, isInt: false },
  { key: "compaction",               label: "Compaction",        unit: "0–1",   min: 0,   max: 1,   step: 0.05, digits: 2, isInt: false },
  { key: "turf",                     label: "Turf (Grass)",      unit: "0–255", min: 0,   max: 255, step: 5,    digits: 0, isInt: true  },
  { key: "mud_plus_depth_remaining", label: "Mud Depth",         unit: "m",     min: 0,   max: 2,   step: 0.05, digits: 3, isInt: false },
  { key: "disturbance",              label: "Disturbance",       unit: "0–1",   min: 0,   max: 1,   step: 0.05, digits: 2, isInt: false },
  { key: "fracture",                 label: "Fracture",          unit: "0–1",   min: 0,   max: 1,   step: 0.05, digits: 2, isInt: false },
  { key: "cut_face_strength",        label: "Cut Face Strength", unit: "0.2–1", min: 0.2, max: 1,   step: 0.05, digits: 2, isInt: false },
  { key: "rut_depth",                label: "Rut Depth",         unit: "m",     min: 0,   max: 2,   step: 0.05, digits: 3, isInt: false },
];
const SOIL_PRESETS = {
  firm_road:     { compaction: 1.0, loose_depth: 0, mud_plus_depth_remaining: 0, moisture: 0.15, rut_depth: 0 },
  pre_rip:       { fracture: 1.0, disturbance: 1.0, compaction: 0.2, cut_face_strength: 0.2 },
  dry_mud:       { mud_plus_depth_remaining: 0, moisture: 0.15 },
  restore_grass: { turf: 255, disturbance: 0, mud_plus_depth_remaining: 0, rut_depth: 0 },
};
let activeTab = "map";
let activeEditorPage = "money";
let editorLoaded = false;
let editorData = null;
let selectedLedgerIdx = null;
let selectedMachineIdx = null;
let selectedPalletIdx = null;
let selectedWashPlantIdx = null;
let selectedTrommelIdx = null;
let selectedGoldLedgerIdx = null;
let selectedBackupName = null;
let rawNodeStore = [];
let rawNodeByKey = new Map();
let rawExpandedKeys = new Set();
let rawSelected = null;
let rawSearchResults = [];

async function decompressBlob(b64) {
  const binStr = atob(b64);
  const bytes = new Uint8Array(binStr.length);
  for (let i = 0; i < binStr.length; i++) bytes[i] = binStr.charCodeAt(i);
  const ds = new DecompressionStream("deflate");
  const writer = ds.writable.getWriter();
  writer.write(bytes);
  writer.close();
  const ab = await new Response(ds.readable).arrayBuffer();
  return ab;
}

function worldToGrid(wx, wz) {
  return [(wx + HALF) / CELL, (wz + HALF) / CELL];
}
function gridToWorld(gx, gz) {
  return [gx * CELL - HALF, gz * CELL - HALF];
}
function screenToGrid(sx, sy) {
  const rect = mapCanvas.getBoundingClientRect();
  const cx = sx - rect.left, cy = sy - rect.top;
  return [(cx - mapCanvas.width / 2) / zoom + camX, (cy - mapCanvas.height / 2) / zoom + camY];
}
function gridToScreen(gx, gz) {
  return [(gx - camX) * zoom + mapCanvas.width / 2, (gz - camY) * zoom + mapCanvas.height / 2];
}

function cellInfo(gx, gz) {
  const ix = Math.max(0, Math.min(W - 1, Math.round(gx)));
  const iz = Math.max(0, Math.min(W - 1, Math.round(gz)));
  const i = iz * W + ix;
  const ch = curH[i] / 100;
  const bh = baseH[i] / 100;
  const st = seamTop[i] / 100;
  const thk = seamThk[i] / 100;
  const wd = waterD[i] / 100;
  const g = gradeArr[i];
  const fl = flagsArr[i];
  const mat = matArr ? matArr[i] : 255;
  const tail = tailD ? tailD[i] / 100 : 0;
  const hasSeam = g > 0 && thk > 0.02;
  const remTop = hasSeam ? Math.min(ch, st) : null;
  const remBot = hasSeam ? (st - thk) : null;
  const remThk = hasSeam ? Math.max(0, remTop - remBot) : 0;
  const seamDugOut = hasSeam && remThk <= 0.005;
  const digDepth = hasSeam && !seamDugOut ? Math.max(0, ch - st) : null;
  const botDepth = hasSeam && !seamDugOut ? Math.max(0, ch - remBot) : null;
  const [wx, wz] = gridToWorld(ix, iz);
  return { ix, iz, wx, wz, ch, bh, delta: ch - bh, st, thk, remThk, seamDugOut, wd, g, fl, digDepth, botDepth, mat, tail };
}

function initMaterialFilterUI() {
  const panel = document.getElementById("mat-filter-panel");
  if (!panel) return;
  panel.innerHTML =
    `<div class="mat-filter-hdr">` +
      `<span>Filter Materials</span>` +
      `<span style="display:flex;gap:4px">` +
        `<button type="button" onclick="setAllMaterialFilters(true)">All</button>` +
        `<button type="button" onclick="setAllMaterialFilters(false)">None</button>` +
      `</span>` +
    `</div>` +
    `<div class="mat-filter-grid">` +
      SOIL_MATERIALS.map(m =>
        `<label class="mat-filter-chip" title="${m.name} (${m.id})">` +
          `<input type="checkbox" id="fl-mat-${m.id}" checked onchange="updateMaterialLegend(); renderBase();">` +
          `<span class="swatch" style="background:${m.hex};border:1px solid rgba(255,255,255,0.28)"></span>` +
          `<span>${m.name} (${m.id})</span>` +
        `</label>`
      ).join("") +
    `</div>`;
  updateMaterialLegend();
}

function updateMaterialLegend() {
  const legEl = document.getElementById("mat-legend-items");
  if (!legEl) return;
  const show = Boolean(document.getElementById("ly-materials")?.checked);
  if (!show) {
    legEl.style.display = "none";
    legEl.innerHTML = "";
    return;
  }
  const items = SOIL_MATERIALS.filter(m => Boolean(document.getElementById("fl-mat-" + m.id)?.checked ?? true));
  legEl.style.display = "inline-flex";
  legEl.innerHTML = `<span style="color:var(--muted)">|</span>` + (items.length
    ? items.map(m =>
        `<span style="display:inline-flex;align-items:center;gap:3px">` +
          `<span class="swatch" style="background:${m.hex};border:1px solid rgba(255,255,255,0.28)"></span>${m.name}` +
        `</span>`
      ).join("")
    : `<span style="color:var(--muted)">No materials selected</span>`);
}

function toggleMaterialFilterPanel() {
  const panel = document.getElementById("mat-filter-panel");
  const show = Boolean(document.getElementById("ly-materials")?.checked);
  if (panel) panel.style.display = show ? "block" : "none";
  updateMaterialLegend();
  saveUiPrefs();
}

function setAllMaterialFilters(val) {
  for (const m of SOIL_MATERIALS) {
    const chk = document.getElementById("fl-mat-" + m.id);
    if (chk) chk.checked = Boolean(val);
  }
  updateMaterialLegend();
  saveUiPrefs();
  renderBase();
}

function formatTopoElev(m) {
  return Math.abs(m - Math.round(m)) < 1e-3 ? Math.round(m) + "m" : Number(m.toFixed(1)) + "m";
}

function updateTopoMeta() {
  const interval = parseFloat(document.getElementById("topo-interval")?.value || "1") || 1;
  const major = interval * 5;
  const majorStr = Math.abs(major - Math.round(major)) < 1e-3 ? String(Math.round(major)) : String(Number(major.toFixed(1)));
  const metaEl = document.getElementById("topo-range-meta");
  if (metaEl) {
    metaEl.textContent = `Elev ${elevMinM.toFixed(1)} to ${elevMaxM.toFixed(1)} m · Major every ${majorStr} m`;
  }
  const legItem = document.getElementById("topo-legend-item");
  if (legItem) {
    legItem.style.display = document.getElementById("ly-topo")?.checked ? "inline-flex" : "none";
  }
  const legText = document.getElementById("topo-legend-text");
  if (legText) {
    legText.textContent = `Topo (${interval}m / ${majorStr}m)`;
  }
}

function toggleTopoPanel() {
  const panel = document.getElementById("topo-panel");
  const show = Boolean(document.getElementById("ly-topo")?.checked);
  if (panel) panel.style.display = show ? "block" : "none";
  updateTopoMeta();
  saveUiPrefs();
}

function invalidateTopoCache() {
  topoCache = null;
}

const TOPO_HYPSO_STOPS = [
  [0.00, [38, 66, 92]],
  [0.25, [58, 96, 86]],
  [0.50, [106, 128, 86]],
  [0.75, [168, 146, 98]],
  [1.00, [212, 198, 174]],
];

function topoHypsometricRGB(t) {
  const u = t <= 0 ? 0 : (t >= 1 ? 1 : t);
  for (let s = 0; s < TOPO_HYPSO_STOPS.length - 1; s++) {
    const [t0, c0] = TOPO_HYPSO_STOPS[s];
    const [t1, c1] = TOPO_HYPSO_STOPS[s + 1];
    if (u <= t1) {
      const f = (u - t0) / (t1 - t0);
      return [
        c0[0] + (c1[0] - c0[0]) * f,
        c0[1] + (c1[1] - c0[1]) * f,
        c0[2] + (c1[2] - c0[2]) * f,
      ];
    }
  }
  return TOPO_HYPSO_STOPS[TOPO_HYPSO_STOPS.length - 1][1];
}

const TOPO_MS_TABLE = [
  null,
  [[3, 0]],
  [[0, 1]],
  [[3, 1]],
  [[1, 2]],
  null,
  [[0, 2]],
  [[3, 2]],
  [[3, 2]],
  [[0, 2]],
  null,
  [[1, 2]],
  [[3, 1]],
  [[0, 1]],
  [[3, 0]],
  null,
];

function buildTopoCache(intervalM) {
  if (!curH || !W || typeof Path2D === "undefined") return null;
  const stepCm = Math.max(10, Math.round(intervalM * 100));
  const minorPath = new Path2D();
  const majorPath = new Path2D();
  const labels = [];
  const labelBuckets = new Set();
  const clamp01 = v => (v < 0 ? 0 : (v > 1 ? 1 : v));

  for (let z = 0; z < W - 1; z++) {
    const r0 = z * W;
    const r1 = (z + 1) * W;
    for (let x = 0; x < W - 1; x++) {
      const v0 = curH[r0 + x];
      const v1 = curH[r0 + x + 1];
      const v2 = curH[r1 + x + 1];
      const v3 = curH[r1 + x];
      const cMin = Math.min(v0, v1, v2, v3);
      const cMax = Math.max(v0, v1, v2, v3);
      const kStart = Math.floor(cMin / stepCm) + 1;
      const kEnd = Math.floor(cMax / stepCm);
      if (kStart > kEnd) continue;

      const avg = (v0 + v1 + v2 + v3) * 0.25;
      for (let k = kStart; k <= kEnd; k++) {
        const lvl = k * stepCm;
        const mask = (v0 >= lvl ? 1 : 0) | (v1 >= lvl ? 2 : 0) | (v2 >= lvl ? 4 : 0) | (v3 >= lvl ? 8 : 0);
        if (mask === 0 || mask === 15) continue;

        let segs;
        if (mask === 5) {
          segs = avg >= lvl ? [[3, 2], [0, 1]] : [[3, 0], [1, 2]];
        } else if (mask === 10) {
          segs = avg >= lvl ? [[3, 0], [1, 2]] : [[3, 2], [0, 1]];
        } else {
          segs = TOPO_MS_TABLE[mask];
        }
        if (!segs) continue;

        const edgePt = edge => {
          if (edge === 0) {
            const f = v1 === v0 ? 0.5 : clamp01((lvl - v0) / (v1 - v0));
            return [x + f, z];
          }
          if (edge === 1) {
            const f = v2 === v1 ? 0.5 : clamp01((lvl - v1) / (v2 - v1));
            return [x + 1, z + f];
          }
          if (edge === 2) {
            const f = v2 === v3 ? 0.5 : clamp01((lvl - v3) / (v2 - v3));
            return [x + f, z + 1];
          }
          const f = v3 === v0 ? 0.5 : clamp01((lvl - v0) / (v3 - v0));
          return [x, z + f];
        };

        const isMajor = (k % 5 === 0);
        const path = isMajor ? majorPath : minorPath;
        for (const [eA, eB] of segs) {
          const [ax, az] = edgePt(eA);
          const [bx, bz] = edgePt(eB);
          path.moveTo(ax, az);
          path.lineTo(bx, bz);
          if (isMajor) {
            const mx = (ax + bx) * 0.5;
            const mz = (az + bz) * 0.5;
            const bKey = ((Math.floor(mx / 10) & 0xfff) << 12) | (Math.floor(mz / 10) & 0xfff);
            if (!labelBuckets.has(bKey)) {
              labelBuckets.add(bKey);
              labels.push({ gx: mx, gz: mz, text: formatTopoElev(lvl * 0.01) });
            }
          }
        }
      }
    }
  }
  topoCache = { intervalM, minorPath, majorPath, labels };
  return topoCache;
}

function drawTopoOverlay(sx0, sy0) {
  if (!document.getElementById("ly-topo")?.checked || !curH) return;
  const intervalM = parseFloat(document.getElementById("topo-interval")?.value || "1") || 1;
  if (!topoCache || topoCache.intervalM !== intervalM) {
    buildTopoCache(intervalM);
  }
  if (!topoCache) return;

  const minMinorZoom = intervalM <= 0.5 ? 1.2 : (intervalM <= 1 ? 0.75 : 0.45);
  ctx.save();
  ctx.translate(sx0, sy0);
  ctx.scale(zoom, zoom);
  ctx.lineCap = "round";
  ctx.lineJoin = "round";
  if (zoom >= minMinorZoom) {
    ctx.strokeStyle = "rgba(245, 236, 210, 0.30)";
    ctx.lineWidth = Math.max(0.65, Math.min(1.1, zoom * 0.28)) / zoom;
    ctx.stroke(topoCache.minorPath);
  }
  ctx.strokeStyle = "rgba(11, 14, 18, 0.58)";
  ctx.lineWidth = 2.6 / zoom;
  ctx.stroke(topoCache.majorPath);
  ctx.strokeStyle = "rgba(255, 240, 195, 0.85)";
  ctx.lineWidth = 1.35 / zoom;
  ctx.stroke(topoCache.majorPath);
  ctx.restore();

  if (document.getElementById("topo-labels")?.checked && zoom >= 1.1) {
    ctx.save();
    ctx.font = "bold 10px monospace";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    const usedCells = new Set();
    const maxX = mapCanvas.width - 16;
    const maxY = mapCanvas.height - 16;
    for (const lbl of topoCache.labels) {
      const [sx, sy] = gridToScreen(lbl.gx, lbl.gz);
      if (sx < 16 || sx > maxX || sy < 16 || sy > maxY) continue;
      const cellKey = `${Math.floor(sx / 78)},${Math.floor(sy / 34)}`;
      if (usedCells.has(cellKey)) continue;
      usedCells.add(cellKey);
      drawLabel(lbl.text, sx, sy, "#fff0c3");
    }
    ctx.restore();
  }
}

function getUiPrefCheckIds() {
  return [
    "ly-topo", "topo-tint", "topo-labels",
    "ly-gold", "ly-digs", "ly-water", "ly-water-sources", "ly-stock", "ly-tailings", "ly-materials",
    "ly-bore", "ly-wp", "ly-gold-room", "ly-veh", "ly-equip", "ly-pipes",
    "ly-sheet-piling", "ly-bricks", "ly-buildings", "ly-poles", "ly-pallets", "ly-marks",
    "fl-dry",
    ...SOIL_MATERIALS.map(m => "fl-mat-" + m.id),
    "soil-clear-buried",
    "soil-chk-material_id",
    ...SOIL_EDIT_META.map(m => "soil-chk-" + m.key),
    "road-firm", "road-clear-buried",
    "pipe-add-autoconnect", "pipe-add-follow-slope",
    "wp-fix-ground", "wp-pad-deployed", "wp-pad-firm", "wp-pad-clear-buried",
    "wp-dry-area", "wp-hopper-ground", "wp-water-pit", "wp-drain-pipes", "wp-drain-outfall"
  ];
}

function getUiPrefValueIds() {
  return [
    "topo-interval", "fl-min-grade", "fl-max-depth", "pallet-delete-mode", "pole-spacing",
    "plan-shape-mode",
    "soil-grade-mode", "soil-slope-dir", "soil-slope-anchor", "soil-slope-angle", "soil-edge-blend",
    "soil-val-material_id",
    ...SOIL_EDIT_META.map(m => "soil-val-" + m.key),
    "road-curve-mode", "road-clearance", "road-width", "road-mode", "road-max-slope",
    "road-level-anchor", "road-planned-slope", "road-blend", "road-material",
    "pipe-add-material", "pipe-add-count", "pipe-add-pitch", "pipe-add-yoffset",
    "wp-add-state", "wp-pad-front", "wp-pad-rear", "wp-pad-left", "wp-pad-right",
    "wp-pad-blend", "wp-pad-height-mode", "wp-pad-custom-y", "wp-pad-material",
    "wp-hopper-drop", "wp-pit-layout", "wp-pit-depth", "wp-pit-width", "wp-pit-length",
    "wp-drain-material", "wp-drain-dir", "wp-drain-length", "wp-drain-slope", "wp-drain-outfall-size",
    "plan-slice-axis",
    "slice-ymode",
    "slice-scale"
  ];
}

function getVehiclePrefKey(v, idx) {
  return `${idx}|${v?.model || ""}|${v?.name || ""}`;
}

function getVehicleModelNameKey(v) {
  return `${v?.model || ""}|${v?.name || ""}`;
}

function captureUiPrefDefaults() {
  const checks = {};
  for (const id of getUiPrefCheckIds()) {
    const el = document.getElementById(id);
    if (el) checks[id] = Boolean(el.checked);
  }
  const values = {};
  for (const id of getUiPrefValueIds()) {
    const el = document.getElementById(id);
    if (el) values[id] = el.value;
  }
  uiPrefDefaults = { checks, values };
}

function collectUiPrefs() {
  const checks = {};
  for (const id of getUiPrefCheckIds()) {
    const el = document.getElementById(id);
    if (el) checks[id] = Boolean(el.checked);
  }
  const values = {};
  for (const id of getUiPrefValueIds()) {
    const el = document.getElementById(id);
    if (!el) continue;
    if (id.startsWith("soil-val-") && id !== "soil-val-material_id") {
      const key = id.slice("soil-val-".length);
      const chk = document.getElementById("soil-chk-" + key);
      if (chk && chk.checked && el.value !== "") {
        values[id] = el.value;
      }
    } else {
      values[id] = el.value;
    }
  }
  let roadMachines = null;
  if (savedRoadMachineKeys !== null) {
    roadMachines = savedRoadMachineKeys.slice();
  } else if (typeof META !== "undefined" && META && Array.isArray(META.vehicles)) {
    roadMachines = Array.from(roadSelectedVehicles)
      .sort((a, b) => a - b)
      .filter(i => META.vehicles[i])
      .map(i => getVehiclePrefKey(META.vehicles[i], i));
  }
  return {
    v: 1,
    checks,
    values,
    mode,
    roadWidthManual: Boolean(roadWidthManual),
    roadMachines,
  };
}

function saveUiPrefs() {
  if (suppressPrefsSave) return;
  try {
    localStorage.setItem(UI_PREF_STORAGE_KEY, JSON.stringify(collectUiPrefs()));
  } catch (_) {}
}

function applyUiPrefsObject(prefs) {
  suppressPrefsSave = true;
  try {
    const checks = (prefs && typeof prefs.checks === "object" && prefs.checks) ? prefs.checks : {};
    for (const id of getUiPrefCheckIds()) {
      if (!Object.prototype.hasOwnProperty.call(checks, id)) continue;
      const el = document.getElementById(id);
      if (el) el.checked = Boolean(checks[id]);
    }
    const values = (prefs && typeof prefs.values === "object" && prefs.values) ? prefs.values : {};
    for (const id of getUiPrefValueIds()) {
      if (!Object.prototype.hasOwnProperty.call(values, id)) continue;
      const el = document.getElementById(id);
      if (!el || values[id] === undefined || values[id] === null) continue;
      const strVal = String(values[id]);
      if (el.tagName === "SELECT") {
        if (Array.from(el.options).some(o => o.value === strVal)) {
          el.value = strVal;
        }
      } else {
        el.value = strVal;
      }
    }
    const minGradeEl = document.getElementById("fl-min-grade");
    const lblMinGrade = document.getElementById("lbl-min-grade");
    if (minGradeEl && lblMinGrade) lblMinGrade.textContent = minGradeEl.value;
    const maxDepthEl = document.getElementById("fl-max-depth");
    const lblMaxDepth = document.getElementById("lbl-max-depth");
    if (maxDepthEl && lblMaxDepth) {
      const v = parseFloat(maxDepthEl.value);
      lblMaxDepth.textContent = v >= 30 ? "All" : `${v} m`;
    }
    roadWidthManual = Boolean(prefs && prefs.roadWidthManual);
    savedRoadMachineKeys = (prefs && Array.isArray(prefs.roadMachines)) ? prefs.roadMachines.slice() : null;

    toggleMaterialFilterPanel();
    toggleTopoPanel();
    const psm = document.getElementById("plan-shape-mode");
    if (psm && ["poly_straight", "poly_smooth", "box"].includes(psm.value)) {
      planShapeMode = psm.value;
    }
    updatePlanShapeUi();
    onGradeModeChange();
    onRoadProfileChange();
    if (prefs && ["inspect", "slice", "plan", "road"].includes(prefs.mode)) {
      setMode(prefs.mode);
    }
  } finally {
    suppressPrefsSave = false;
  }
}

function loadUiPrefs() {
  let prefs = null;
  try {
    const raw = localStorage.getItem(UI_PREF_STORAGE_KEY);
    if (raw) {
      const parsed = JSON.parse(raw);
      if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
        prefs = parsed;
      }
    }
  } catch (_) {}
  if (prefs) {
    applyUiPrefsObject(prefs);
  } else {
    onRoadProfileChange();
  }
}

function resetUiPrefs() {
  try {
    localStorage.removeItem(UI_PREF_STORAGE_KEY);
  } catch (_) {}
  savedRoadMachineKeys = null;
  roadWidthManual = false;
  if (uiPrefDefaults) {
    applyUiPrefsObject({
      checks: uiPrefDefaults.checks,
      values: uiPrefDefaults.values,
      mode: "inspect",
      roadWidthManual: false,
      roadMachines: null,
    });
  }
  populateRoadMachineList(true);
  renderRoadBranchesBar();
  invalidateTopoCache();
  updateTopoMeta();
  updatePalletCleanupUI();
  renderBase();
  updateRoadPreview();
}

function bindUiPrefsListeners() {
  const ignoredIds = new Set([
    "plan-cx", "plan-cz", "plan-w", "plan-h",
    "plan-angle", "plan-angle-slider",
    "plan-slice-pos", "plan-slice-enable",
    "jump-x", "jump-z", "slot-select"
  ]);
  const handleSidebarPrefEvent = e => {
    const t = e.target;
    if (!t) return;
    if (t.id && ignoredIds.has(t.id)) return;
    if (t.classList && (t.classList.contains("road-wp-x") || t.classList.contains("road-wp-z"))) return;
    if (t.closest && (t.closest("#road-waypoints-list") || t.closest("#plan-waypoints-list") || t.closest("#inspector-card") || t.closest("#queue-card"))) return;
    saveUiPrefs();
  };
  const sidebar = document.getElementById("sidebar");
  if (sidebar) {
    sidebar.addEventListener("change", handleSidebarPrefEvent);
    sidebar.addEventListener("input", handleSidebarPrefEvent);
  }
  const sliceYMode = document.getElementById("slice-ymode");
  if (sliceYMode) {
    sliceYMode.addEventListener("change", saveUiPrefs);
  }
  const sliceScale = document.getElementById("slice-scale");
  if (sliceScale) {
    sliceScale.addEventListener("change", saveUiPrefs);
  }
}

function renderBase() {
  if (!curH || !imgData) return;
  const showTopo = Boolean(document.getElementById("ly-topo")?.checked);
  const showTopoTint = showTopo && Boolean(document.getElementById("topo-tint")?.checked);
  const elevSpan = Math.max(1, elevMaxM - elevMinM);
  const showGold = document.getElementById("ly-gold").checked;
  const showDigs = document.getElementById("ly-digs").checked;
  const showWater = document.getElementById("ly-water").checked;
  const showStock = document.getElementById("ly-stock").checked;
  const showTailings = Boolean(document.getElementById("ly-tailings")?.checked);
  const showMaterials = Boolean(document.getElementById("ly-materials")?.checked);
  const matEnabled = SOIL_MATERIALS.map(m => Boolean(document.getElementById("fl-mat-" + m.id)?.checked ?? true));
  const minGrade = parseInt(document.getElementById("fl-min-grade").value, 10);
  const maxDepthVal = parseFloat(document.getElementById("fl-max-depth").value);
  const maxDepth = maxDepthVal >= 30 ? 1e9 : maxDepthVal;
  const dryOnly = document.getElementById("fl-dry").checked;

  const d = imgData.data;
  for (let z = 0; z < W; z++) {
    const row = z * W;
    const zNext = z < W - 1 ? z + 1 : z;
    for (let x = 0; x < W; x++) {
      const i = row + x;
      const xNext = x < W - 1 ? x + 1 : x;
      const h = curH[i] * 0.01;
      const dx = (curH[row + xNext] - curH[i]) * 0.01;
      const dz = (curH[zNext * W + x] - curH[i]) * 0.01;
      const shade = Math.max(0.45, Math.min(1.25, 0.86 - dx * 0.22 - dz * 0.22));

      let r, g, b;
      if (showTopoTint) {
        const tc = topoHypsometricRGB((h - elevMinM) / elevSpan);
        const ts = shade * 0.88;
        r = tc[0] * ts;
        g = tc[1] * ts;
        b = tc[2] * ts;
      } else {
        // Neutral cool charcoal hillshade (no red/green base cast)
        const elevNorm = Math.max(0, Math.min(1, (h + 10) / 55));
        const base = (34 + elevNorm * 48) * shade;
        r = base * 0.96;
        g = base * 0.99;
        b = base * 1.05;
      }

      // Material Type overlay
      if (showMaterials && matArr) {
        const mid = matArr[i];
        if (mid < SOIL_MATERIALS.length && matEnabled[mid]) {
          const mc = SOIL_MATERIALS[mid].rgb;
          const ma = 0.78;
          r = r * (1 - ma) + mc[0] * shade * ma;
          g = g * (1 - ma) + mc[1] * shade * ma;
          b = b * (1 - ma) + mc[2] * shade * ma;
        }
      }

      // Water overlay (deep cobalt blue + subtle horizontal ripple)
      const wd = waterD[i] * 0.01;
      if (showWater && wd > 0.05) {
        const a = Math.min(0.88, 0.42 + wd * 0.14);
        const ripple = (z & 3) === 0;
        const wr = ripple ? 52 : 18, wg = ripple ? 134 : 92, wb = ripple ? 255 : 235;
        r = r * (1 - a) + wr * a;
        g = g * (1 - a) + wg * a;
        b = b * (1 - a) + wb * a;
      }

      // Gold seam overlay (Cividis grade scale, filtered by live surface dig depth)
      const gr = gradeArr[i];
      const thk = seamThk[i] * 0.01;
      if (showGold && gr >= minGrade && thk > 0.02) {
        const digD = Math.max(0, h - seamTop[i] * 0.01);
        if (digD <= maxDepth && (!dryOnly || wd <= 0.05)) {
          const c = GRADE_COLORS[gr];
          const a = gr >= 7 ? 0.84 : 0.68;
          r = r * (1 - a) + c[0] * a;
          g = g * (1 - a) + c[1] * a;
          b = b * (1 - a) + c[2] * a;
        }
      }

      // Live Cut / Fill overlay with directional hatching
      if (showDigs) {
        const delta = (curH[i] - baseH[i]) * 0.01;
        if (delta < -0.15) {
          const hatch = ((x + z) & 3) === 0;
          const a = Math.min(0.84, (hatch ? 0.40 : 0.28) + Math.min(4, -delta) * 0.13);
          const cr = hatch ? 168 : 76, cg = hatch ? 240 : 212, cb = 255;
          r = r * (1 - a) + cr * a;
          g = g * (1 - a) + cg * a;
          b = b * (1 - a) + cb * a;
        } else if (delta > 0.15) {
          const hatch = ((x - z) & 3) === 0;
          const a = Math.min(0.84, (hatch ? 0.42 : 0.28) + Math.min(4, delta) * 0.13);
          const fr = hatch ? 138 : 213, fg = hatch ? 56 : 94, fb = 0;
          r = r * (1 - a) + fr * a;
          g = g * (1 - a) + fg * a;
          b = b * (1 - a) + fb * a;
        }
      }

      // Stockpiled paydirt overlay (high-luminance icy lavender + 2x2 stipple)
      if (showStock && (flagsArr[i] & 2)) {
        const dot = (x & 1) === 0 && (z & 1) === 0;
        const sr = dot ? 142 : 238, sg = dot ? 128 : 232, sb = dot ? 198 : 255;
        r = r * 0.22 + sr * 0.78;
        g = g * 0.22 + sg * 0.78;
        b = b * 0.22 + sb * 0.78;
      }

      // Washed tailings overlay (magenta/orchid diagonal hatch)
      if (showTailings && ((tailD && tailD[i] > 0) || (flagsArr[i] & 4))) {
        const td = tailD ? tailD[i] * 0.01 : 0.25;
        const hatch = ((x + z) & 2) === 0;
        const a = Math.min(0.86, 0.56 + Math.min(4, td) * 0.08);
        const tr = hatch ? 156 : 232, tg = hatch ? 62 : 130, tb = hatch ? 126 : 196;
        r = r * (1 - a) + tr * a;
        g = g * (1 - a) + tg * a;
        b = b * (1 - a) + tb * a;
      }

      const p = i * 4;
      d[p] = r; d[p + 1] = g; d[p + 2] = b; d[p + 3] = 255;
    }
  }
  offCtx.putImageData(imgData, 0, 0);
  drawOverlay();
}

function drawLabel(text, x, y, fillColor) {
  ctx.strokeStyle = "rgba(11, 14, 18, 0.92)";
  ctx.lineWidth = 3;
  ctx.lineJoin = "round";
  ctx.strokeText(text, x, y);
  ctx.fillStyle = fillColor;
  ctx.fillText(text, x, y);
}

function isEntitySelected(kind, idx) {
  return Boolean(selectedEntity && selectedEntity.kind === kind && selectedEntity.idx === idx);
}

const STRUCT_STYLE = {
  brick: {
    layerId: "ly-bricks",
    label: "Brick / Concrete",
    fill: "rgba(226, 232, 240, 0.45)",
    stroke: "#e2e8f0",
    lineWidth: 1.5,
    minWpx: 4,
    minLpx: 4,
    labelColor: "#e2e8f0",
    labelMinZoom: 6.0,
  },
  sheet_piling: {
    layerId: "ly-sheet-piling",
    label: "Sheet Piling",
    fill: "rgba(148, 163, 184, 0.65)",
    stroke: "#f8fafc",
    lineWidth: 1.2,
    minWpx: 4,
    minLpx: 3,
    labelColor: "#cbd5e1",
    labelMinZoom: 8.0,
  },
  building: {
    layerId: "ly-buildings",
    label: "Placed Building",
    fill: "rgba(251, 113, 133, 0.35)",
    stroke: "#fb7185",
    lineWidth: 1.7,
    minWpx: 6,
    minLpx: 6,
    badgeType: "building",
    labelColor: "#fda4af",
    labelMinZoom: 4.0,
  },
  gold_room: {
    layerId: "ly-gold-room",
    label: "Gold Room / Table",
    fill: "rgba(255, 209, 102, 0.38)",
    stroke: "#f59e0b",
    lineWidth: 1.9,
    minWpx: 8,
    minLpx: 8,
    badgeType: "gold_room",
    labelColor: "#ffd166",
    labelMinZoom: 3.0,
  },
  equipment: {
    layerId: "ly-equip",
    label: "Equipment",
    fill: "rgba(167, 139, 250, 0.38)",
    stroke: "#ffffff",
    lineWidth: 1.6,
    minWpx: 7,
    minLpx: 10,
    badgeType: "equipment",
    labelColor: "#ddd6fe",
    labelMinZoom: 3.5,
  },
};

function drawPolylinePath(pts, col, widthBase, dash = [6, 4]) {
  if (!pts || pts.length < 2) return;
  const spts = pts.map(([wx, wz]) => {
    const [gx, gz] = worldToGrid(wx, wz);
    return gridToScreen(gx, gz);
  });
  ctx.save();
  ctx.lineCap = "round";
  ctx.lineJoin = "round";
  ctx.setLineDash(dash);
  ctx.strokeStyle = "#0b0e12";
  ctx.lineWidth = widthBase + 2;
  ctx.beginPath();
  spts.forEach(([sx, sy], i) => i === 0 ? ctx.moveTo(sx, sy) : ctx.lineTo(sx, sy));
  ctx.stroke();
  ctx.strokeStyle = col;
  ctx.lineWidth = widthBase;
  ctx.stroke();
  ctx.setLineDash([]);
  for (const [ex, ey] of [spts[0], spts[spts.length - 1]]) {
    ctx.beginPath();
    ctx.arc(ex, ey, 2.8, 0, Math.PI * 2);
    ctx.fillStyle = col;
    ctx.fill();
    ctx.strokeStyle = "#0b0e12";
    ctx.lineWidth = 1.1;
    ctx.stroke();
  }
  ctx.restore();
}

function getWashPlantDeployProgress(wp) {
  if (!wp) return 0;
  if (wp.setup_progress != null && Number.isFinite(Number(wp.setup_progress))) {
    return Math.max(0, Math.min(1, Number(wp.setup_progress)));
  }
  return (wp.mode === "set-up" || wp.deployed) ? 1 : 0;
}

function drawOrientedFootprint(obj, opts) {
  const [gx, gz] = worldToGrid(obj.x, obj.z);
  const [sx, sy] = gridToScreen(gx, gz);
  const pxPerM = zoom / CELL;
  const wPx = Math.max(opts.minWpx ?? 6, ((obj.width_m || 2.0) / CELL) * zoom);
  const lPx = Math.max(opts.minLpx ?? 6, ((obj.length_m || 2.0) / CELL) * zoom);
  const ang = obj.yaw ?? obj.heading ?? 0;

  ctx.save();
  ctx.translate(sx, sy);
  ctx.rotate(-ang);
  if (opts.ghost) ctx.setLineDash([4, 3]);

  const badge = opts.badgeType;
  const wpProg = badge === "wash_plant" ? getWashPlantDeployProgress(obj) : 0;
  const isWpDeployed = badge === "wash_plant" && wpProg > 0.05;
  const isWpTw2x = isWpDeployed && isTw2xWashPlant("wash_plant", obj.kind);

  if (opts.selected || opts.inRoad) {
    ctx.save();
    ctx.strokeStyle = opts.selected ? "#ffea00" : "#56b4e9";
    ctx.shadowColor = opts.selected ? "rgba(255, 234, 0, 0.9)" : "rgba(86, 180, 233, 0.85)";
    ctx.shadowBlur = opts.selected ? 10 : 8;
    ctx.lineWidth = opts.selected ? 2.8 : 2.4;
    if (isWpDeployed) {
      const depW = isWpTw2x ? Math.max(wPx, (4.2 + 7.4 * wpProg) * pxPerM) : wPx;
      const fwdY = (isWpTw2x ? (8.5 + 3.5 * wpProg) : (5.75 + 0.85 * wpProg)) * pxPerM;
      const rearY = -(5.75 + 8.05 * wpProg) * pxPerM;
      ctx.strokeRect(-depW / 2 - 3, rearY - 3, depW + 6, (fwdY - rearY) + 6);
    } else {
      ctx.strokeRect(-wPx / 2 - 3, -lPx / 2 - 3, wPx + 6, lPx + 6);
    }
    ctx.restore();
  }

  // Deployed Wash Plant extensions (hopper/stairs apron at +y, TW2X L/R side-mounted sluice boxes, rear tailings conveyor at -y)
  if (isWpDeployed) {
    const hopperExt = (isWpTw2x ? (2.75 + 3.5 * wpProg) : (0.85 * wpProg)) * pxPerM;
    const hopperW = Math.max(wPx * 0.78, 3.4 * pxPerM);
    const sideReach = 3.7 * wpProg * pxPerM;
    const sluiceBoxLen = 3.4 * pxPerM;
    const sluicePositions = [-2.8 * pxPerM, 1.7 * pxPerM]; // rear & front sluice box centers along trommel
    const chuteW = Math.max(wPx * 0.56, 2.4 * pxPerM);
    const chuteLen = (8.0 * wpProg) * pxPerM;
    const chuteBotY = -lPx / 2 - chuteLen;

    ctx.save();
    ctx.fillStyle = opts.ghost ? "rgba(148, 163, 184, 0.12)" : "rgba(255, 180, 70, 0.24)";
    ctx.strokeStyle = opts.ghost ? "rgba(148, 163, 184, 0.55)" : "#ffb74d";
    ctx.lineWidth = 1.5;
    ctx.setLineDash([4, 3]);
    // Forward hopper apron
    ctx.fillRect(-hopperW / 2, lPx / 2, hopperW, hopperExt);
    ctx.strokeRect(-hopperW / 2, lPx / 2, hopperW, hopperExt);
    if (isWpTw2x) {
      // Left & Right side-mounted sluice runs (two boxes per side)
      for (const syMid of sluicePositions) {
        const y0 = syMid - sluiceBoxLen / 2;
        // Left sluice box (-x)
        ctx.fillRect(-wPx / 2 - sideReach, y0, sideReach, sluiceBoxLen);
        ctx.strokeRect(-wPx / 2 - sideReach, y0, sideReach, sluiceBoxLen);
        // Right sluice box (+x)
        ctx.fillRect(wPx / 2, y0, sideReach, sluiceBoxLen);
        ctx.strokeRect(wPx / 2, y0, sideReach, sluiceBoxLen);
      }
    }
    // Rear tailings stacker conveyor
    ctx.fillRect(-chuteW / 2, chuteBotY, chuteW, chuteLen);
    ctx.strokeRect(-chuteW / 2, chuteBotY, chuteW, chuteLen);
    ctx.setLineDash([]);

    if (isWpTw2x) {
      // Internal sluice riffle divider lines
      ctx.strokeStyle = opts.ghost ? "rgba(148, 163, 184, 0.4)" : "rgba(255, 255, 255, 0.55)";
      ctx.lineWidth = 1.0;
      ctx.beginPath();
      for (const syMid of sluicePositions) {
        ctx.moveTo(-wPx / 2 - sideReach + 1, syMid);
        ctx.lineTo(-wPx / 2, syMid);
        ctx.moveTo(wPx / 2, syMid);
        ctx.lineTo(wPx / 2 + sideReach - 1, syMid);
      }
      ctx.stroke();
    }

    // Flow arrow from hopper (+y) toward rear tailings conveyor (-y)
    ctx.beginPath();
    ctx.moveTo(0, lPx * 0.48);
    ctx.lineTo(0, chuteBotY + 2);
    ctx.moveTo(-3.2, chuteBotY + 7);
    ctx.lineTo(0, chuteBotY + 2);
    ctx.lineTo(3.2, chuteBotY + 7);
    ctx.strokeStyle = obj.powered ? "#8ff0b4" : "#ffea00";
    ctx.lineWidth = 1.5;
    ctx.stroke();
    ctx.restore();
  }

  ctx.fillStyle = opts.fill || "rgba(255,255,255,0.35)";
  ctx.strokeStyle = opts.stroke || "#ffffff";
  ctx.lineWidth = opts.lineWidth ?? 1.6;
  ctx.fillRect(-wPx / 2, -lPx / 2, wPx, lPx);
  ctx.strokeRect(-wPx / 2, -lPx / 2, wPx, lPx);

  if (badge === "vehicle") {
    ctx.beginPath();
    ctx.moveTo(-wPx * 0.3, lPx * 0.25);
    ctx.lineTo(0, lPx * 0.5 + 2.5);
    ctx.lineTo(wPx * 0.3, lPx * 0.25);
    ctx.closePath();
    ctx.fillStyle = obj.active ? "#ffea00" : "#ffffff";
    ctx.fill();
    if (obj.active) {
      ctx.beginPath();
      ctx.arc(0, 0, 2.2, 0, Math.PI * 2);
      ctx.fillStyle = "#ffea00";
      ctx.fill();
    }
  } else if (badge === "wash_plant") {
    ctx.strokeStyle = "rgba(255, 255, 255, 0.85)";
    ctx.lineWidth = 1.4;
    ctx.strokeRect(-wPx * 0.26, -lPx * 0.36, wPx * 0.52, lPx * 0.72);
    ctx.beginPath();
    ctx.moveTo(0, -lPx * 0.42);
    ctx.lineTo(0, lPx * 0.42);
    ctx.strokeStyle = obj.powered ? "#8ff0b4" : "#cbd5e1";
    ctx.lineWidth = 1.6;
    ctx.stroke();
    ctx.beginPath();
    ctx.arc(0, 0, 2.4, 0, Math.PI * 2);
    ctx.fillStyle = obj.powered ? "#8ff0b4" : "#ff9f43";
    ctx.fill();
  } else if (badge === "water_pump" && obj.switch_on) {
    ctx.beginPath();
    ctx.arc(0, 0, 2.2, 0, Math.PI * 2);
    ctx.fillStyle = "#8ff0b4";
    ctx.fill();
  } else if (badge === "gold_room") {
    ctx.beginPath();
    ctx.moveTo(0, -lPx * 0.35);
    ctx.lineTo(0, lPx * 0.35);
    ctx.strokeStyle = "#ffd166";
    ctx.lineWidth = 1.5;
    ctx.stroke();
  } else if (badge === "brick_pins" && zoom >= 5) {
    const isLong = obj.kind === "concrete-block-long";
    const ys = isLong ? [-lPx * 0.35, -lPx * 0.12, lPx * 0.12, lPx * 0.35] : [-lPx * 0.26, lPx * 0.26];
    const xs = [-wPx * 0.26, wPx * 0.26];
    ctx.fillStyle = "#0b0e12";
    for (const px of xs) {
      for (const py of ys) {
        ctx.beginPath();
        ctx.arc(px, py, 1.3, 0, Math.PI * 2);
        ctx.fill();
      }
    }
  } else if (badge === "equipment") {
    ctx.beginPath();
    ctx.moveTo(0, -lPx * 0.32);
    ctx.lineTo(0, lPx * 0.42);
    ctx.strokeStyle = "#ffffff";
    ctx.lineWidth = 1.6;
    ctx.stroke();
    ctx.beginPath();
    ctx.arc(0, lPx * 0.42, 2.0, 0, Math.PI * 2);
    ctx.fillStyle = "#ddd6fe";
    ctx.fill();
  } else if (badge === "building") {
    ctx.strokeStyle = "rgba(255, 255, 255, 0.55)";
    ctx.lineWidth = 1.0;
    ctx.strokeRect(-wPx * 0.32, -lPx * 0.32, wPx * 0.64, lPx * 0.64);
  }

  ctx.restore();
  return { sx, sy, wPx, lPx };
}

function drawPolyFootprint(poly, opts) {
  if (!poly || poly.length < 3) return null;
  const spts = poly.map(([wx, wz]) => {
    const [gx, gz] = worldToGrid(wx, wz);
    return gridToScreen(gx, gz);
  });
  let cx = 0, cy = 0;
  for (const [sx, sy] of spts) { cx += sx; cy += sy; }
  cx /= spts.length;
  cy /= spts.length;

  ctx.save();
  ctx.beginPath();
  spts.forEach(([sx, sy], i) => i === 0 ? ctx.moveTo(sx, sy) : ctx.lineTo(sx, sy));
  ctx.closePath();

  if (opts.selected) {
    ctx.save();
    ctx.strokeStyle = "#ffea00";
    ctx.shadowColor = "rgba(255, 234, 0, 0.9)";
    ctx.shadowBlur = 10;
    ctx.lineWidth = (opts.lineWidth ?? 1.8) + 3.5;
    ctx.stroke();
    ctx.restore();
  }

  ctx.fillStyle = opts.fill || "rgba(226, 232, 240, 0.4)";
  ctx.fill();
  ctx.strokeStyle = opts.stroke || "#ffffff";
  ctx.lineWidth = opts.lineWidth ?? 1.6;
  ctx.stroke();
  ctx.restore();
  return { sx: cx, sy: cy };
}

function drawOverlay() {
  ctx.fillStyle = "#0b0e12";
  ctx.fillRect(0, 0, mapCanvas.width, mapCanvas.height);
  if (!offCanvas) return;

  ctx.save();
  ctx.imageSmoothingEnabled = zoom < 3;
  const [sx0, sy0] = gridToScreen(0, 0);
  ctx.drawImage(offCanvas, sx0, sy0, W * zoom, W * zoom);

  // Subtle coordinate grid every 100 m
  ctx.strokeStyle = "rgba(255,255,255,0.08)";
  ctx.lineWidth = 1;
  ctx.font = "10px monospace";
  ctx.fillStyle = "rgba(255,255,255,0.35)";
  for (let m = -300; m <= 300; m += 100) {
    const [gx, gz] = worldToGrid(m, m);
    const [sx, sy] = gridToScreen(gx, gz);
    ctx.beginPath(); ctx.moveTo(sx, sy0); ctx.lineTo(sx, sy0 + W * zoom); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(sx0, sy); ctx.lineTo(sx0 + W * zoom, sy); ctx.stroke();
    ctx.fillText(`X${m}`, sx + 3, sy0 + 12);
    ctx.fillText(`Z${m}`, sx0 + 3, sy - 3);
  }

  drawTopoOverlay(sx0, sy0);

  // Spray Markings (high-contrast white dots with dark ring)
  if (document.getElementById("ly-marks").checked) {
    ctx.fillStyle = "rgba(255, 255, 255, 0.92)";
    ctx.strokeStyle = "#0b0e12";
    ctx.lineWidth = 1.1;
    const minR = Math.max(2.0, zoom * 0.35);
    for (const m of META.markings) {
      const [gx, gz] = worldToGrid(m.x, m.z);
      const [sx, sy] = gridToScreen(gx, gz);
      ctx.beginPath();
      ctx.arc(sx, sy, Math.max(minR, (m.r || 0.32) * zoom / CELL), 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
    }
  }

  // Boreholes (Okabe-Ito sky blue / slate circles)
  if (document.getElementById("ly-bore").checked) {
    for (const b of META.bore_logs) {
      const [gx, gz] = worldToGrid(b.x, b.z);
      const [sx, sy] = gridToScreen(gx, gz);
      const r = b.flag ? 5 : 3.5;
      ctx.beginPath();
      ctx.arc(sx, sy, r, 0, Math.PI * 2);
      ctx.fillStyle = b.flag ? "#56b4e9" : "#cbd5e1";
      ctx.fill();
      ctx.strokeStyle = "#071e3d";
      ctx.lineWidth = 1.6;
      ctx.stroke();
      if (b.flag) {
        ctx.beginPath();
        ctx.arc(sx, sy, r + 1.2, 0, Math.PI * 2);
        ctx.strokeStyle = "rgba(255, 255, 255, 0.85)";
        ctx.lineWidth = 1.0;
        ctx.stroke();
      }
    }
  }

  // Marker Poles (existing yellow + exported sky-cyan flags)
  if (document.getElementById("ly-poles").checked) {
    const drawPole = (p, flagColor, stemColor, labelMinZoom) => {
      const [gx, gz] = worldToGrid(p.x, p.z);
      const [sx, sy] = gridToScreen(gx, gz);
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 3.0;
      ctx.beginPath(); ctx.moveTo(sx, sy + 2); ctx.lineTo(sx, sy - 9); ctx.stroke();
      ctx.strokeStyle = stemColor;
      ctx.lineWidth = 1.6;
      ctx.beginPath(); ctx.moveTo(sx, sy + 2); ctx.lineTo(sx, sy - 9); ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(sx, sy - 9); ctx.lineTo(sx + 7, sy - 6); ctx.lineTo(sx, sy - 3); ctx.closePath();
      ctx.fillStyle = flagColor;
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.2;
      ctx.stroke();
      if (zoom >= labelMinZoom) {
        ctx.font = "bold 10px monospace";
        drawLabel(`#${p.stable_id}`, sx + 8, sy - 3, flagColor);
      }
    };
    for (const p of META.marker_poles) drawPole(p, "#ffea00", "#ffea00", 4.0);
    for (const p of exportedPoles) drawPole(p, "#56b4e9", "#ffffff", 3.0);
  }

  // Pallets
  if (document.getElementById("ly-pallets").checked) {
    for (const p of (META.pallets || [])) {
      const [gx, gz] = worldToGrid(p.x, p.z);
      const [sx, sy] = gridToScreen(gx, gz);
      const fillCol = p.category === "gold" ? "#ffea00" : (p.category === "supply" ? "#e69f00" : "#cc79a7");
      ctx.fillStyle = "#0b0e12";
      ctx.fillRect(sx - 5.5, sy - 4.5, 11, 9);
      ctx.fillStyle = fillCol;
      ctx.fillRect(sx - 4.5, sy - 3.5, 9, 7);
      ctx.strokeStyle = "#ffffff";
      ctx.lineWidth = 1.4;
      ctx.strokeRect(sx - 4.5, sy - 3.5, 9, 7);
      ctx.beginPath();
      ctx.moveTo(sx - 3, sy);
      ctx.lineTo(sx + 3, sy);
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.2;
      ctx.stroke();
      if (zoom >= 3.5) {
        ctx.font = "bold 10px sans-serif";
        drawLabel(p.label, sx + 8, sy + 3, "#f5c2e0");
      }
    }
  }

  // Structures (Bricks/Forms, Sheet Pilings, Placed Buildings, Gold Room & Tables, Equipment & Power Cables)
  const structsByCat = { brick: [], sheet_piling: [], building: [], gold_room: [], equipment: [] };
  const allStructs = META.structures || [];
  for (let i = 0; i < allStructs.length; i++) {
    const st = allStructs[i];
    if (structsByCat[st.category]) structsByCat[st.category].push([st, st.idx ?? i]);
  }
  for (const cat of ["brick", "sheet_piling", "building", "gold_room", "equipment"]) {
    const stStyle = STRUCT_STYLE[cat];
    if (!document.getElementById(stStyle.layerId)?.checked) continue;
    if (cat === "equipment") {
      for (const cab of (META.power_cables || [])) {
        drawPolylinePath(cab.points, "#facc15", Math.max(1.8, zoom * 0.35), [5, 4]);
      }
    }
    for (const [st, stIdx] of structsByCat[cat]) {
      const sel = isEntitySelected("structure", stIdx);
      let geom = null;
      if (st.polygon && st.polygon.length >= 3) {
        geom = drawPolyFootprint(st.polygon, {
          fill: stStyle.fill,
          stroke: stStyle.stroke,
          lineWidth: stStyle.lineWidth,
          selected: sel,
        });
      } else {
        const badgeType = (cat === "brick" && (st.kind === "concrete-block-square" || st.kind === "concrete-block-long"))
          ? "brick_pins"
          : stStyle.badgeType;
        geom = drawOrientedFootprint(st, {
          fill: stStyle.fill,
          stroke: stStyle.stroke,
          lineWidth: stStyle.lineWidth,
          selected: sel,
          minWpx: stStyle.minWpx,
          minLpx: stStyle.minLpx,
          badgeType,
        });
      }
      if (geom && (zoom >= stStyle.labelMinZoom || sel)) {
        ctx.font = "bold 10px sans-serif";
        const xOff = Math.max(geom.wPx || 10, geom.lPx || 10) * 0.5 + 4;
        drawLabel(st.name, geom.sx + xOff, geom.sy + 3, sel ? "#ffea00" : stStyle.labelColor);
      }
    }
  }

  // Pipes, Water Hoses & Water Pumps
  if (document.getElementById("ly-pipes")?.checked) {
    for (const h of (META.water_hoses || [])) {
      const col = h.role === "input" ? "#38bdf8" : "#2dd4bf";
      drawPolylinePath(h.points, col, Math.max(2, zoom * 0.45), [6, 4]);
    }

    const queuedDelPipeSids = new Set();
    for (const qop of editQueue) {
      if (qop.type === "delete_pipes" && Array.isArray(qop.payload?.pipes)) {
        for (const dp of qop.payload.pipes) {
          if (typeof dp === "number" || typeof dp === "string") queuedDelPipeSids.add(String(dp));
          else if (dp && dp.stable_id) queuedDelPipeSids.add(String(dp.stable_id));
        }
      }
    }
    const pipesArr = META.pipes || [];
    for (let pi = 0; pi < pipesArr.length; pi++) {
      const p = pipesArr[pi];
      const yaw = p.yaw || 0;
      const halfL = (p.length_m || 2.4) * 0.5;
      const dx = Math.sin(yaw) * halfL;
      const dz = Math.cos(yaw) * halfL;
      const [g1x, g1z] = worldToGrid(p.x - dx, p.z - dz);
      const [g2x, g2z] = worldToGrid(p.x + dx, p.z + dz);
      let [s1x, s1y] = gridToScreen(g1x, g1z);
      let [s2x, s2y] = gridToScreen(g2x, g2z);
      const segLen = Math.hypot(s2x - s1x, s2y - s1y);
      if (segLen < 6) {
        const mx = (s1x + s2x) * 0.5, my = (s1y + s2y) * 0.5;
        const ux = segLen > 1e-4 ? (s2x - s1x) / segLen : 0;
        const uy = segLen > 1e-4 ? (s2y - s1y) / segLen : 1;
        s1x = mx - ux * 3; s1y = my - uy * 3;
        s2x = mx + ux * 3; s2y = my + uy * 3;
      }
      const isSteel = String(p.material || "").toLowerCase() === "steel";
      const isSel = isEntitySelected("pipe", pi);
      const isQueuedDel = p.stable_id && queuedDelPipeSids.has(String(p.stable_id));
      ctx.save();
      ctx.lineCap = "round";
      if (isSel) {
        ctx.strokeStyle = "#ffea00";
        ctx.shadowColor = "rgba(255, 234, 0, 0.9)";
        ctx.shadowBlur = 10;
        ctx.lineWidth = Math.max(8, (0.55 * zoom / CELL) + 6);
        ctx.beginPath(); ctx.moveTo(s1x, s1y); ctx.lineTo(s2x, s2y); ctx.stroke();
        ctx.shadowBlur = 0;
      }
      if (isQueuedDel) ctx.setLineDash([4, 3]);
      ctx.strokeStyle = isQueuedDel ? "#d55e00" : "#0b0e12";
      ctx.lineWidth = Math.max(4, (0.55 * zoom / CELL) + 2);
      ctx.beginPath(); ctx.moveTo(s1x, s1y); ctx.lineTo(s2x, s2y); ctx.stroke();
      ctx.strokeStyle = isQueuedDel ? "#ffad75" : (isSteel ? "#56b4e9" : "#e2e8f0");
      ctx.lineWidth = Math.max(2, 0.55 * zoom / CELL);
      ctx.stroke();
      ctx.setLineDash([]);
      for (const [jx, jy] of [[s1x, s1y], [s2x, s2y]]) {
        ctx.beginPath();
        ctx.arc(jx, jy, 1.9, 0, Math.PI * 2);
        ctx.fillStyle = p.joints_connected > 0 ? "#ffea00" : (isSteel ? "#bae6fd" : "#f8fafc");
        ctx.fill();
      }
      if (isQueuedDel) {
        const mx = (s1x + s2x) * 0.5, my = (s1y + s2y) * 0.5;
        ctx.strokeStyle = "#ff4d4f";
        ctx.lineWidth = 2.2;
        ctx.beginPath();
        ctx.moveTo(mx - 5, my - 5); ctx.lineTo(mx + 5, my + 5);
        ctx.moveTo(mx + 5, my - 5); ctx.lineTo(mx - 5, my + 5);
        ctx.stroke();
      } else if (isSel || zoom >= 5.5) {
        const mx = (s1x + s2x) * 0.5, my = (s1y + s2y) * 0.5;
        ctx.font = "bold 10px sans-serif";
        drawLabel(p.name || (isSteel ? "Steel Pipe" : "Concrete Pipe"), mx + 6, my - 4, isSel ? "#ffea00" : (isSteel ? "#7dd3fc" : "#e2e8f0"));
      }
      ctx.restore();
    }

    const pumps = META.water_pumps || [];
    for (let i = 0; i < pumps.length; i++) {
      const wpump = pumps[i];
      const sel = isEntitySelected("water_pump", i);
      const geom = drawOrientedFootprint(wpump, {
        fill: "#0284c7",
        stroke: "#ffffff",
        lineWidth: wpump.switch_on ? 2.2 : 1.6,
        selected: sel,
        minWpx: 8,
        minLpx: 11,
        badgeType: "water_pump",
      });
      if (zoom >= 3.0 || sel) {
        ctx.font = "bold 10px sans-serif";
        drawLabel(`Pump #${wpump.stable_id}`, geom.sx + Math.max(geom.wPx, geom.lPx) * 0.5 + 4, geom.sy + 3, sel ? "#ffea00" : "#7dd3fc");
      }
    }
  }

  // Vehicles (true-scale oriented footprints with selection & road-builder highlights)
  if (document.getElementById("ly-veh").checked) {
    for (let i = 0; i < META.vehicles.length; i++) {
      const v = META.vehicles[i];
      const isSelected = isEntitySelected("vehicle", i);
      const inRoad = roadSelectedVehicles.has(i);
      const geom = drawOrientedFootprint(v, {
        fill: "#d55e00",
        stroke: "#ffffff",
        lineWidth: v.active ? 2.2 : 1.6,
        selected: isSelected,
        inRoad,
        minWpx: 8,
        minLpx: 11,
        badgeType: "vehicle",
      });
      if (zoom >= 3.0 || isSelected) {
        ctx.font = "bold 10px sans-serif";
        drawLabel(v.name, geom.sx + Math.max(geom.wPx, geom.lPx) * 0.5 + 4, geom.sy + 3, isSelected ? "#ffea00" : (v.active ? "#ffffff" : "#ffd180"));
      }
    }
  }

  // Wash Plants (full rotated footprint with deployed sluice/hopper/chute & selection glow)
  if (document.getElementById("ly-wp").checked) {
    for (let i = 0; i < META.wash_plants.length; i++) {
      const wp = META.wash_plants[i];
      const sel = isEntitySelected("wash_plant", i);
      const geom = drawOrientedFootprint(wp, {
        fill: "rgba(255, 159, 67, 0.52)",
        stroke: "#ffffff",
        lineWidth: wp.powered ? 2.2 : 1.7,
        selected: sel,
        minWpx: 10,
        minLpx: 16,
        badgeType: "wash_plant",
      });
      if (zoom >= 2.5 || sel) {
        ctx.font = "bold 10px sans-serif";
        drawLabel(wp.name, geom.sx + Math.max(geom.wPx, geom.lPx) * 0.5 + 6, geom.sy + 3, sel ? "#ffea00" : "#ffffff");
      }
    }
  }

  // Water Sources (drawn after vehicles/wash plants/structures so emitters stay visible underneath)
  if (document.getElementById("ly-water-sources")?.checked && META.water_sources?.length) {
    const queuedWsActions = new Map();
    for (const qop of editQueue) {
      if (qop.type === "edit_water_sources" && Array.isArray(qop.payload?.edits)) {
        for (const ed of qop.payload.edits) {
          if (!ed || ed.x == null || ed.z == null) continue;
          for (let wi = 0; wi < META.water_sources.length; wi++) {
            const ws = META.water_sources[wi];
            if (Math.hypot(ws.x - ed.x, ws.z - ed.z) <= 0.25) {
              queuedWsActions.set(wi, ed);
            }
          }
        }
      }
    }
    for (let wi = 0; wi < META.water_sources.length; wi++) {
      const ws = META.water_sources[wi];
      const [gx, gz] = worldToGrid(ws.x, ws.z);
      const [sx, sy] = gridToScreen(gx, gz);
      const isOcean = ws.source_kind === "ocean";
      const isSel = isEntitySelected("water_source", wi);
      const qEd = queuedWsActions.get(wi);
      const qAction = qEd ? String(qEd.action || "").toLowerCase() : "";
      const isQueuedDel = qAction === "delete";
      const effEnabled = qAction === "disable"
        ? false
        : (qAction === "enable" ? true : (qAction === "update" && qEd.flow_m3s != null ? Number(qEd.flow_m3s) > 1e-6 : Boolean(ws.enabled)));
      const effRadiusM = qAction === "update" && qEd.radius_m != null ? Number(qEd.radius_m) : Number(ws.radius_m || 2);
      const rPx = Math.max(5, effRadiusM * zoom / CELL);

      ctx.save();
      if (isSel) {
        ctx.shadowColor = "rgba(255, 234, 0, 0.9)";
        ctx.shadowBlur = 10;
        ctx.strokeStyle = "#ffea00";
        ctx.lineWidth = 2.6;
        ctx.beginPath();
        ctx.arc(sx, sy, rPx + 2.5, 0, Math.PI * 2);
        ctx.stroke();
        ctx.shadowBlur = 0;
      }

      if (isQueuedDel) {
        ctx.fillStyle = "rgba(213, 94, 0, 0.14)";
        ctx.strokeStyle = "#d55e00";
        ctx.lineWidth = 1.8;
        ctx.setLineDash([4, 3]);
      } else if (!effEnabled) {
        ctx.fillStyle = "rgba(148, 163, 184, 0.10)";
        ctx.strokeStyle = "#94a3b8";
        ctx.lineWidth = 1.6;
        ctx.setLineDash([5, 4]);
      } else if (isOcean) {
        ctx.fillStyle = "rgba(86, 180, 233, 0.08)";
        ctx.strokeStyle = "rgba(86, 180, 233, 0.65)";
        ctx.lineWidth = 1.4;
      } else {
        ctx.fillStyle = "rgba(86, 180, 233, 0.16)";
        ctx.strokeStyle = "#56b4e9";
        ctx.lineWidth = 2.0;
      }
      ctx.beginPath();
      ctx.arc(sx, sy, rPx, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
      ctx.setLineDash([]);

      const dotR = isOcean ? 3.5 : 5;
      ctx.beginPath();
      ctx.arc(sx, sy, dotR, 0, Math.PI * 2);
      ctx.fillStyle = isQueuedDel ? "#d55e00" : (effEnabled ? "#56b4e9" : "#94a3b8");
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.5;
      ctx.stroke();

      if (isQueuedDel) {
        ctx.strokeStyle = "#ff4d4f";
        ctx.lineWidth = 2.2;
        ctx.beginPath();
        ctx.moveTo(sx - 5, sy - 5); ctx.lineTo(sx + 5, sy + 5);
        ctx.moveTo(sx + 5, sy - 5); ctx.lineTo(sx - 5, sy + 5);
        ctx.stroke();
      } else if (!effEnabled) {
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.8;
        ctx.beginPath();
        ctx.moveTo(sx - 3.5, sy + 3.5); ctx.lineTo(sx + 3.5, sy - 3.5);
        ctx.stroke();
      }

      if (isSel || (!isOcean && zoom >= 1.2) || (isOcean && zoom >= 4.0)) {
        ctx.font = "bold 10px sans-serif";
        const lbl = `${ws.name}${!effEnabled ? " [OFF]" : ""}${isQueuedDel ? " [DEL]" : ""}`;
        const col = isSel ? "#ffea00" : (isQueuedDel ? "#ffad75" : (effEnabled ? "#7dd3fc" : "#cbd5e1"));
        drawLabel(lbl, sx + dotR + 5, sy + 3, col);
      }
      ctx.restore();
    }
  }

  // Ghost footprints & connectors for entities with pending moves in editQueue
  for (const orig of entityOriginals.values()) {
    const curObj = getSelectedEntityObj({ kind: orig.kind, idx: orig.idx });
    if (!curObj) continue;
    drawOrientedFootprint(
      {
        ...curObj,
        x: orig.x,
        z: orig.z,
        yaw: orig.yaw,
        heading: orig.yaw,
      },
      {
        fill: "rgba(148, 163, 184, 0.10)",
        stroke: "rgba(148, 163, 184, 0.72)",
        lineWidth: 1.4,
        minWpx: 8,
        minLpx: 10,
        ghost: true,
        badgeType: orig.kind === "wash_plant" ? "wash_plant" : (orig.kind === "vehicle" ? "vehicle" : undefined),
      }
    );
    const [ogx, ogz] = worldToGrid(orig.x, orig.z);
    const [cgx, cgz] = worldToGrid(curObj.x, curObj.z);
    const [osx, osy] = gridToScreen(ogx, ogz);
    const [csx, csy] = gridToScreen(cgx, cgz);
    if (Math.hypot(csx - osx, csy - osy) > 4) {
      ctx.save();
      ctx.strokeStyle = "#56b4e9";
      ctx.lineWidth = 1.6;
      ctx.setLineDash([4, 3]);
      ctx.beginPath();
      ctx.moveTo(osx, osy);
      ctx.lineTo(csx, csy);
      ctx.stroke();
      ctx.setLineDash([]);
      const a = Math.atan2(csy - osy, csx - osx);
      ctx.beginPath();
      ctx.moveTo(csx, csy);
      ctx.lineTo(csx - Math.cos(a - 0.45) * 8, csy - Math.sin(a - 0.45) * 8);
      ctx.lineTo(csx - Math.cos(a + 0.45) * 8, csy - Math.sin(a + 0.45) * 8);
      ctx.closePath();
      ctx.fillStyle = "#56b4e9";
      ctx.fill();
      ctx.restore();
    }
  }

  // Forward rotate handle for currently selected movable entity in Inspect mode
  if (mode === "inspect" && selectedEntity) {
    const selObj = getSelectedEntityObj(selectedEntity);
    if (isEntityMovable(selectedEntity.kind, selObj)) {
      const [egx, egz] = worldToGrid(selObj.x, selObj.z);
      const [esx, esy] = gridToScreen(egx, egz);
      const [rx, ry] = getEntityRotateHandleScreen(selObj);
      ctx.save();
      ctx.strokeStyle = "#56b4e9";
      ctx.lineWidth = 1.8;
      ctx.beginPath();
      ctx.moveTo(esx, esy);
      ctx.lineTo(rx, ry);
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(rx, ry, 5.5, 0, Math.PI * 2);
      ctx.fillStyle = "#56b4e9";
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.6;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(rx, ry, 1.8, 0, Math.PI * 2);
      ctx.fillStyle = "#ffffff";
      ctx.fill();
      ctx.restore();
    }
  }

  // Queued Edit Overlays (queued dig regions, roads, and marker poles)
  for (let qi = 0; qi < editQueue.length; qi++) {
    const qop = editQueue[qi];
    if (qop.type === "entity_move") continue;
    const qp = qop.payload || {};
    const qLabel = `Q${qi + 1}`;
    if (qop.type === "build_road" && Array.isArray(qp.waypoints) && qp.waypoints.length >= 2) {
      const qAll = [{ waypoints: qp.waypoints, curve_mode: qp.curve_mode || "smooth", road_width_m: qp.road_width_m || 7 }];
      if (Array.isArray(qp.branches)) {
        qp.branches.forEach(br => {
          if (br && Array.isArray(br.waypoints) && br.waypoints.length >= 2) {
            qAll.push({
              waypoints: br.waypoints,
              curve_mode: br.curve_mode || qp.curve_mode || "smooth",
              road_width_m: br.road_width_m || qp.road_width_m || 7,
            });
          }
        });
      }
      ctx.save();
      ctx.strokeStyle = "rgba(86, 180, 233, 0.85)";
      ctx.setLineDash([6, 4]);
      qAll.forEach((qr, qbi) => {
        const qcl = sampleRoadCenterline(qr.waypoints, qr.curve_mode);
        if (qcl.samples.length < 2) return;
        ctx.lineWidth = Math.max(2, (qr.road_width_m / CELL) * zoom * 0.25);
        ctx.beginPath();
        qcl.samples.forEach((pt, idx) => {
          const [sx, sy] = gridToScreen(pt.gx, pt.gz);
          if (idx === 0) ctx.moveTo(sx, sy); else ctx.lineTo(sx, sy);
        });
        ctx.stroke();
        if (qbi === 0) {
          ctx.setLineDash([]);
          const mid = qcl.samples[Math.floor(qcl.samples.length / 2)];
          const [msx, msy] = gridToScreen(mid.gx, mid.gz);
          ctx.font = "bold 10px sans-serif";
          drawLabel(qLabel, msx + 4, msy - 4, "#56b4e9");
          ctx.setLineDash([6, 4]);
        }
      });
      ctx.setLineDash([]);
      ctx.restore();
    } else if ((qop.type === "soil_edit" || qop.type === "drain_water" || qop.type === "clear_tailings")) {
      const col = qop.type === "drain_water" ? "#38bdf8" : (qop.type === "clear_tailings" ? "#f472b6" : "#56b4e9");
      let ring = null;
      if (Array.isArray(qp.polygon) && qp.polygon.length >= 3) {
        ring = qp.polygon;
      } else if (qp.cx != null && qp.hw != null) {
        ring = getPlanCorners({ cx: qp.cx, cz: qp.cz, hw: qp.hw, hh: qp.hh, angle: qp.angle || 0 });
      }
      if (ring) {
        const scr = ring.map(([gx, gz]) => gridToScreen(gx, gz));
        ctx.save();
        ctx.beginPath();
        scr.forEach(([sx, sy], idx) => idx === 0 ? ctx.moveTo(sx, sy) : ctx.lineTo(sx, sy));
        ctx.closePath();
        ctx.fillStyle = qop.type === "clear_tailings" ? "rgba(244, 114, 182, 0.12)" : "rgba(86, 180, 233, 0.12)";
        ctx.fill();
        ctx.strokeStyle = col;
        ctx.lineWidth = 1.6;
        ctx.setLineDash([5, 4]);
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.font = "bold 10px sans-serif";
        drawLabel(qLabel, scr[0][0] + 5, scr[0][1] - 4, col);
        ctx.restore();
      }
    } else if (qop.type === "export_poles" && Array.isArray(qp.poles)) {
      ctx.save();
      ctx.fillStyle = "#56b4e9";
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.1;
      for (const p of qp.poles) {
        const [gx, gz] = worldToGrid(p.x, p.z);
        const [sx, sy] = gridToScreen(gx, gz);
        ctx.beginPath();
        ctx.arc(sx, sy, 3.2, 0, Math.PI * 2);
        ctx.fill();
        ctx.stroke();
      }
      ctx.restore();
    } else if (qop.type === "add_pipes" && Array.isArray(qp.pipes)) {
      ctx.save();
      ctx.lineCap = "round";
      qp.pipes.forEach((p, idx) => {
        const yaw = p.yaw || 0;
        const halfL = 1.2;
        const dx = Math.sin(yaw) * halfL, dz = Math.cos(yaw) * halfL;
        const [g1x, g1z] = worldToGrid(p.x - dx, p.z - dz);
        const [g2x, g2z] = worldToGrid(p.x + dx, p.z + dz);
        const [s1x, s1y] = gridToScreen(g1x, g1z);
        const [s2x, s2y] = gridToScreen(g2x, g2z);
        const isSteel = String(p.material || "").toLowerCase() === "steel";
        ctx.setLineDash([4, 3]);
        ctx.strokeStyle = isSteel ? "#56b4e9" : "#e2e8f0";
        ctx.lineWidth = Math.max(3, 0.55 * zoom / CELL);
        ctx.beginPath(); ctx.moveTo(s1x, s1y); ctx.lineTo(s2x, s2y); ctx.stroke();
        ctx.setLineDash([]);
        if (idx === 0) {
          ctx.font = "bold 10px sans-serif";
          drawLabel(qLabel, s1x + 5, s1y - 5, isSteel ? "#56b4e9" : "#e2e8f0");
        }
      });
      ctx.restore();
    } else if (qop.type === "add_wash_plant" && qp.x != null && qp.z != null) {
      const qEt = qp.entity_type || "wash_plant";
      const qCfg = {
        entityType: qEt,
        deployed: Boolean(qp.deployed),
        padUseDeployed: Boolean(qp.pad_use_deployed_footprint),
        padFront: qp.pad_front_m ?? 4,
        padRear: qp.pad_rear_m ?? 4,
        padLeft: qp.pad_left_m ?? 4,
        padRight: qp.pad_right_m ?? 4,
        hopperGroundLevel: Boolean(qp.hopper_ground_level),
        hopperDropM: qp.hopper_drop_m ?? 3.0,
        waterPit: Boolean(qp.water_pit),
        pitLayout: qp.pit_layout || "split",
        pitDepthM: qp.pit_depth_m ?? 2.0,
        pitWidthM: qp.pit_width_m ?? 12.0,
        pitLengthM: qp.pit_length_m ?? 6.0,
        drainPipes: Boolean(qp.drain_pipes),
        drainMaterial: qp.drain_pipe_material || "concrete",
        drainDirection: qp.drain_direction || "both",
        drainLengthM: qp.drain_length_m ?? 14.4,
        drainSlopePct: qp.drain_slope_pct ?? 2.5,
        drainOutfallPit: qp.drain_outfall_pit !== false,
        drainOutfallSizeM: qp.drain_outfall_size_m ?? 6.0,
      };
      const qFeat = computeWpFeatures(qp.x, qp.z, qp.yaw || 0, qCfg);
      const qBox = qFeat.padBox;
      if (qp.fix_ground !== false) {
        const qc = getPlanCorners(qBox).map(([gx, gz]) => gridToScreen(gx, gz));
        ctx.save();
        ctx.beginPath();
        ctx.moveTo(qc[0][0], qc[0][1]);
        for (let k = 1; k < 4; k++) ctx.lineTo(qc[k][0], qc[k][1]);
        ctx.closePath();
        ctx.fillStyle = "rgba(230, 159, 0, 0.16)";
        ctx.fill();
        ctx.strokeStyle = "#56b4e9";
        ctx.lineWidth = 1.6;
        ctx.setLineDash([5, 4]);
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.font = "bold 10px sans-serif";
        drawLabel(qLabel, qc[0][0] + 5, qc[0][1] - 4, "#56b4e9");
        ctx.restore();
        drawWpFeatureOverlays(qFeat, qCfg, true);
      }
      drawOrientedFootprint(
        qEt === "trommel"
          ? { x: qp.x, z: qp.z, yaw: qp.yaw || 0, width_m: 2.8, length_m: 9.5 }
          : { x: qp.x, z: qp.z, yaw: qp.yaw || 0, width_m: 4.2, length_m: 11.5, setup_progress: qp.deployed ? 1 : 0, mode: qp.deployed ? "set-up" : "stowed" },
        { fill: "rgba(255, 159, 67, 0.25)", stroke: "#56b4e9", lineWidth: 1.5, ghost: true, minWpx: 10, minLpx: 16, badgeType: qEt === "trommel" ? "equipment" : "wash_plant" }
      );
    }
  }

  // Dig Planner Region (Box or Multi-Point Polygon) & Preview Poles
  if (planShapeMode === "box") {
    if (planA && !planBox) {
      const [ax, ay] = gridToScreen(planA[0], planA[1]);
      ctx.beginPath(); ctx.arc(ax, ay, 4.5, 0, Math.PI * 2);
      ctx.fillStyle = "#ffea00"; ctx.fill();
      ctx.strokeStyle = "#0b0e12"; ctx.lineWidth = 1.5; ctx.stroke();
    }
    if (planBox) {
      const gm = document.getElementById("soil-grade-mode")?.value || "none";
      const blendM = parseFloat(document.getElementById("soil-edge-blend")?.value || "0");
      if (gm !== "none" && Number.isFinite(blendM) && blendM > 0) {
        const blendGrid = blendM / CELL;
        const outerBox = { ...planBox, hw: planBox.hw + blendGrid, hh: planBox.hh + blendGrid };
        const oc = getPlanCorners(outerBox).map(([gx, gz]) => gridToScreen(gx, gz));
        ctx.beginPath();
        ctx.moveTo(oc[0][0], oc[0][1]);
        for (let k = 1; k < 4; k++) ctx.lineTo(oc[k][0], oc[k][1]);
        ctx.closePath();
        ctx.strokeStyle = "rgba(86, 180, 233, 0.72)";
        ctx.lineWidth = 1.4;
        ctx.setLineDash([4, 4]);
        ctx.stroke();
        ctx.setLineDash([]);
      }
      const sc = getPlanCorners(planBox).map(([gx, gz]) => gridToScreen(gx, gz));
      ctx.beginPath();
      ctx.moveTo(sc[0][0], sc[0][1]);
      for (let k = 1; k < 4; k++) ctx.lineTo(sc[k][0], sc[k][1]);
      ctx.closePath();
      ctx.fillStyle = "rgba(240, 200, 50, 0.14)";
      ctx.fill();
      ctx.strokeStyle = "#ffea00";
      ctx.lineWidth = 2;
      ctx.setLineDash([6, 4]);
      ctx.stroke();
      ctx.setLineDash([]);
      for (const p of computeBoxPoles()) {
        const [gx, gz] = worldToGrid(p.x, p.z);
        const [sx, sy] = gridToScreen(gx, gz);
        ctx.beginPath();
        ctx.arc(sx, sy, 3.8, 0, Math.PI * 2);
        ctx.fillStyle = "#ffea00";
        ctx.fill();
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.4;
        ctx.stroke();
      }
      const nmx = (sc[0][0] + sc[1][0]) / 2, nmy = (sc[0][1] + sc[1][1]) / 2;
      const [rx, ry] = getPlanRotateHandleScreen(planBox);
      ctx.strokeStyle = "#56b4e9";
      ctx.lineWidth = 1.8;
      ctx.beginPath();
      ctx.moveTo(nmx, nmy);
      ctx.lineTo(rx, ry);
      ctx.stroke();

      const handles = [
        [sc[0][0], sc[0][1], 8],
        [sc[1][0], sc[1][1], 8],
        [sc[2][0], sc[2][1], 8],
        [sc[3][0], sc[3][1], 8],
        [nmx, nmy, 6],
        [(sc[1][0] + sc[2][0]) / 2, (sc[1][1] + sc[2][1]) / 2, 6],
        [(sc[2][0] + sc[3][0]) / 2, (sc[2][1] + sc[3][1]) / 2, 6],
        [(sc[3][0] + sc[0][0]) / 2, (sc[3][1] + sc[0][1]) / 2, 6]
      ];
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = mode === "plan" ? 1.8 : 1.2;
      for (const [hx, hy, hs] of handles) {
        ctx.save();
        ctx.translate(hx, hy);
        ctx.rotate(planBox.angle);
        ctx.fillRect(-hs / 2, -hs / 2, hs, hs);
        ctx.strokeRect(-hs / 2, -hs / 2, hs, hs);
        ctx.restore();
      }

      ctx.beginPath();
      ctx.arc(rx, ry, 5.5, 0, Math.PI * 2);
      ctx.fillStyle = "#56b4e9";
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = mode === "plan" ? 1.8 : 1.2;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(rx, ry, 1.8, 0, Math.PI * 2);
      ctx.fillStyle = "#ffffff";
      ctx.fill();

      if (gm === "slope_ramp") {
        const sdir = document.getElementById("soil-slope-dir")?.value || "north_south";
        const [hLx, hLz] = sdir === "south_north" ? [0, planBox.hh * 0.72]
          : (sdir === "west_east" ? [-planBox.hw * 0.72, 0]
          : (sdir === "east_west" ? [planBox.hw * 0.72, 0]
          : [0, -planBox.hh * 0.72]));
        const [hGx, hGz] = planLocalToGrid(hLx, hLz, planBox);
        const [lGx, lGz] = planLocalToGrid(-hLx, -hLz, planBox);
        drawSlopeGuideArrow(hGx, hGz, lGx, lGz);
      }
    }
  } else if (planPoints.length > 0) {
    const smooth = planShapeMode === "poly_smooth";
    if (planPoints.length === 2) {
      const [s0x, s0y] = gridToScreen(planPoints[0][0], planPoints[0][1]);
      const [s1x, s1y] = gridToScreen(planPoints[1][0], planPoints[1][1]);
      ctx.save();
      ctx.strokeStyle = "#ffea00";
      ctx.lineWidth = 2;
      ctx.setLineDash([6, 4]);
      ctx.beginPath(); ctx.moveTo(s0x, s0y); ctx.lineTo(s1x, s1y); ctx.stroke();
      ctx.restore();
    } else if (planPoints.length >= 3) {
      const poly = samplePlanPolygon(planPoints, smooth);
      const gm = document.getElementById("soil-grade-mode")?.value || "none";
      const blendM = parseFloat(document.getElementById("soil-edge-blend")?.value || "0");
      if (gm !== "none" && Number.isFinite(blendM) && blendM > 0) {
        ctx.save();
        ctx.beginPath();
        poly.forEach(([gx, gz], idx) => {
          const [sx, sy] = gridToScreen(gx, gz);
          if (idx === 0) ctx.moveTo(sx, sy); else ctx.lineTo(sx, sy);
        });
        ctx.closePath();
        ctx.strokeStyle = "rgba(86, 180, 233, 0.55)";
        ctx.lineWidth = (blendM * 2 / CELL) * zoom;
        ctx.lineJoin = "round";
        ctx.stroke();
        ctx.restore();
      }
      ctx.save();
      ctx.beginPath();
      poly.forEach(([gx, gz], idx) => {
        const [sx, sy] = gridToScreen(gx, gz);
        if (idx === 0) ctx.moveTo(sx, sy); else ctx.lineTo(sx, sy);
      });
      ctx.closePath();
      ctx.fillStyle = "rgba(240, 200, 50, 0.14)";
      ctx.fill();
      ctx.strokeStyle = "#ffea00";
      ctx.lineWidth = 2;
      ctx.setLineDash([6, 4]);
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.restore();

      for (const p of computeBoxPoles()) {
        const [gx, gz] = worldToGrid(p.x, p.z);
        const [sx, sy] = gridToScreen(gx, gz);
        ctx.beginPath();
        ctx.arc(sx, sy, 3.6, 0, Math.PI * 2);
        ctx.fillStyle = "#ffea00";
        ctx.fill();
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.3;
        ctx.stroke();
      }

      if (gm === "slope_ramp") {
        const bb = polygonBBox(poly);
        const sdir = document.getElementById("soil-slope-dir")?.value || "north_south";
        const [hDx, hDz] = sdir === "south_north" ? [0, bb.hh * 0.72]
          : (sdir === "west_east" ? [-bb.hw * 0.72, 0]
          : (sdir === "east_west" ? [bb.hw * 0.72, 0]
          : [0, -bb.hh * 0.72]));
        drawSlopeGuideArrow(bb.cx + hDx, bb.cz + hDz, bb.cx - hDx, bb.cz - hDz);
      }
    }

    // Numbered polygon vertex pins 1..N
    ctx.font = "bold 11px sans-serif";
    for (let i = 0; i < planPoints.length; i++) {
      const [sx, sy] = gridToScreen(planPoints[i][0], planPoints[i][1]);
      const pinColor = i === 0 ? "#ffea00" : "#f8fafc";
      ctx.beginPath();
      ctx.arc(sx, sy, 6, 0, Math.PI * 2);
      ctx.fillStyle = pinColor;
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.8;
      ctx.stroke();
      drawLabel(String(i + 1), sx + 8, sy + 4, pinColor);
    }
  }

  // Multi-Branch Road Network Corridor Preview (cusp-free union rendering)
  const renderableRoads = [];
  for (let bi = 0; bi < roadBranches.length; bi++) {
    const br = roadBranches[bi];
    if (br && br.waypoints.length >= 2) {
      const cl = sampleRoadCenterline(br.waypoints, br.curveMode || "smooth");
      if (cl.samples.length >= 2 && cl.lengthM > 1e-3) {
        renderableRoads.push({
          idx: bi,
          br,
          cl,
          screenCenter: cl.samples.map(s => gridToScreen(s.gx, s.gz)),
        });
      }
    }
  }

  if (renderableRoads.length > 0 || roadPoints.length > 0) {
    if (renderableRoads.length > 0) {
      const blendM = Math.max(0, Math.min(15, parseFloat(document.getElementById("road-blend")?.value || "4") || 0));
      if (!roadMaskCanvas) roadMaskCanvas = document.createElement("canvas");
      if (roadMaskCanvas.width !== mapCanvas.width || roadMaskCanvas.height !== mapCanvas.height) {
        roadMaskCanvas.width = mapCanvas.width;
        roadMaskCanvas.height = mapCanvas.height;
      }
      const mctx = roadMaskCanvas.getContext("2d");

      const strokeNetwork = (padPx, widthAddM, color, cap = "round") => {
        mctx.strokeStyle = color;
        mctx.lineCap = cap;
        mctx.lineJoin = "round";
        for (const item of renderableRoads) {
          const pts = item.screenCenter;
          mctx.lineWidth = Math.max(1, ((item.br.roadWidthM + widthAddM) / CELL) * zoom + padPx);
          mctx.beginPath();
          mctx.moveTo(pts[0][0], pts[0][1]);
          for (let k = 1; k < pts.length; k++) mctx.lineTo(pts[k][0], pts[k][1]);
          mctx.stroke();
        }
      };

      // 1) Dashed-style cyan outer edge-blend skirt union perimeter (cusp-free)
      if (blendM > 0) {
        mctx.clearRect(0, 0, roadMaskCanvas.width, roadMaskCanvas.height);
        mctx.globalCompositeOperation = "source-over";
        strokeNetwork(3.2, 2 * blendM, "rgba(86, 180, 233, 0.85)", "round");
        mctx.globalCompositeOperation = "destination-out";
        strokeNetwork(0, 2 * blendM, "#000000", "round");
        mctx.globalCompositeOperation = "source-over";
        ctx.save();
        ctx.drawImage(roadMaskCanvas, 0, 0);
        ctx.restore();
      }

      // 2) Uniform amber road surface union fill (no alpha double-darkening at overlaps/junctions)
      mctx.clearRect(0, 0, roadMaskCanvas.width, roadMaskCanvas.height);
      mctx.globalCompositeOperation = "source-over";
      strokeNetwork(0, 0, "#e69f00", "round");
      ctx.save();
      ctx.globalAlpha = 0.24;
      ctx.drawImage(roadMaskCanvas, 0, 0);
      ctx.restore();

      // 3) Crisp yellow road-edge union perimeter (zero swallowtail cusps or junction cross-lines)
      mctx.clearRect(0, 0, roadMaskCanvas.width, roadMaskCanvas.height);
      mctx.globalCompositeOperation = "source-over";
      strokeNetwork(4.0, 0, "#ffea00", "round");
      mctx.globalCompositeOperation = "destination-out";
      strokeNetwork(0, 0, "#000000", "round");
      mctx.globalCompositeOperation = "source-over";
      ctx.save();
      ctx.drawImage(roadMaskCanvas, 0, 0);
      ctx.restore();

      // 4) Centerlines & directional arrowheads for each branch
      ctx.save();
      for (const item of renderableRoads) {
        const isActive = item.idx === activeRoadIdx;
        const pts = item.screenCenter;
        ctx.strokeStyle = isActive ? "#56b4e9" : "rgba(86, 180, 233, 0.58)";
        ctx.lineWidth = isActive ? 2 : 1.4;
        ctx.setLineDash([6, 4]);
        ctx.beginPath();
        ctx.moveTo(pts[0][0], pts[0][1]);
        for (let k = 1; k < pts.length; k++) ctx.lineTo(pts[k][0], pts[k][1]);
        ctx.stroke();
        ctx.setLineDash([]);

        const pinScreens = item.br.waypoints.map(([pgx, pgz]) => gridToScreen(pgx, pgz));
        let accPx = 0;
        let nextArrowPx = 42;
        let totalScrPx = 0;
        for (let k = 1; k < pts.length; k++) {
          totalScrPx += Math.hypot(pts[k][0] - pts[k - 1][0], pts[k][1] - pts[k - 1][1]);
        }
        if (totalScrPx > 14) {
          if (totalScrPx < 90) nextArrowPx = totalScrPx * 0.5;
          for (let k = 1; k < pts.length; k++) {
            const p0 = pts[k - 1], p1 = pts[k];
            const segPx = Math.hypot(p1[0] - p0[0], p1[1] - p0[1]);
            accPx += segPx;
            if (accPx >= nextArrowPx && segPx > 0.2) {
              const mx = 0.5 * (p0[0] + p1[0]), my = 0.5 * (p0[1] + p1[1]);
              const nearPin = isActive && pinScreens.some(([px, py]) => Math.hypot(mx - px, my - py) < 13);
              if (!nearPin || totalScrPx < 90) {
                const ang = Math.atan2(p1[1] - p0[1], p1[0] - p0[0]);
                ctx.beginPath();
                ctx.moveTo(mx + Math.cos(ang) * 7, my + Math.sin(ang) * 7);
                ctx.lineTo(mx - Math.cos(ang - 0.5) * 6, my - Math.sin(ang - 0.5) * 6);
                ctx.lineTo(mx - Math.cos(ang + 0.5) * 6, my - Math.sin(ang + 0.5) * 6);
                ctx.closePath();
                ctx.fillStyle = isActive ? "#56b4e9" : "rgba(86, 180, 233, 0.6)";
                ctx.fill();
                nextArrowPx = accPx + 75;
              }
            }
          }
        }
        if (!isActive && pts.length > 0) {
          const mid = pts[Math.floor(pts.length / 2)];
          ctx.font = "bold 10px sans-serif";
          drawLabel(item.br.name, mid[0] + 6, mid[1] - 6, "#bae6fd");
        }
      }
      ctx.restore();
    }

    // Diamond junction markers for attached branch endpoints
    for (let bi = 1; bi < roadBranches.length; bi++) {
      const br = roadBranches[bi];
      if (br.attachStart && br.parentBranch !== null && br.waypoints.length >= 1) {
        const [jx, jy] = gridToScreen(br.waypoints[0][0], br.waypoints[0][1]);
        ctx.save();
        ctx.beginPath();
        ctx.moveTo(jx, jy - 8); ctx.lineTo(jx + 8, jy); ctx.lineTo(jx, jy + 8); ctx.lineTo(jx - 8, jy);
        ctx.closePath();
        ctx.fillStyle = "#ffea00";
        ctx.fill();
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.6;
        ctx.stroke();
        ctx.restore();
      }
      if (br.attachEnd && br.endParentBranch !== null && br.waypoints.length >= 2) {
        const last = br.waypoints[br.waypoints.length - 1];
        const [jx, jy] = gridToScreen(last[0], last[1]);
        ctx.save();
        ctx.beginPath();
        ctx.moveTo(jx, jy - 8); ctx.lineTo(jx + 8, jy); ctx.lineTo(jx, jy + 8); ctx.lineTo(jx - 8, jy);
        ctx.closePath();
        ctx.fillStyle = "#56b4e9";
        ctx.fill();
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.6;
        ctx.stroke();
        ctx.restore();
      }
    }

    // Waypoint pins 1..N for the active branch
    ctx.font = "bold 11px sans-serif";
    const activeBr = roadBranches[activeRoadIdx];
    for (let i = 0; i < roadPoints.length; i++) {
      const [sx, sy] = gridToScreen(roadPoints[i][0], roadPoints[i][1]);
      const pinColor = i === 0 ? "#ffea00" : (i === roadPoints.length - 1 && roadPoints.length > 1 ? "#56b4e9" : "#f8fafc");
      const isJct = (i === 0 && activeBr.attachStart) || (i === roadPoints.length - 1 && roadPoints.length > 1 && activeBr.attachEnd);
      ctx.beginPath();
      ctx.arc(sx, sy, isJct ? 5 : 6, 0, Math.PI * 2);
      ctx.fillStyle = pinColor;
      ctx.fill();
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = 1.8;
      ctx.stroke();
      drawLabel(isJct ? `${i + 1}◆` : String(i + 1), sx + 9, sy + 4, pinColor);
    }
  }

  // Cross-Section Line
  if (sliceA) {
    const [ax, ay] = gridToScreen(sliceA[0], sliceA[1]);
    ctx.beginPath(); ctx.arc(ax, ay, 5, 0, Math.PI * 2);
    ctx.fillStyle = "#ffea00"; ctx.fill();
    if (sliceB) {
      const [bx, by] = gridToScreen(sliceB[0], sliceB[1]);
      ctx.strokeStyle = "#ffea00";
      ctx.lineWidth = 2.2;
      ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by); ctx.stroke();
      ctx.beginPath(); ctx.arc(bx, by, 5, 0, Math.PI * 2);
      ctx.fillStyle = "#56b4e9"; ctx.fill();
    }
  }

  // Add Pipe Draft Preview
  if (pipeDraft) {
    const specs = buildPipeDraftList();
    const isSteel = (document.getElementById("pipe-add-material")?.value || "concrete") === "steel";
    ctx.save();
    ctx.lineCap = "round";
    for (const p of specs) {
      const halfL = 1.2;
      const dx = Math.sin(p.yaw) * halfL, dz = Math.cos(p.yaw) * halfL;
      const [g1x, g1z] = worldToGrid(p.x - dx, p.z - dz);
      const [g2x, g2z] = worldToGrid(p.x + dx, p.z + dz);
      const [s1x, s1y] = gridToScreen(g1x, g1z);
      const [s2x, s2y] = gridToScreen(g2x, g2z);
      ctx.strokeStyle = "#0b0e12";
      ctx.lineWidth = Math.max(5, (0.6 * zoom / CELL) + 3);
      ctx.beginPath(); ctx.moveTo(s1x, s1y); ctx.lineTo(s2x, s2y); ctx.stroke();
      ctx.strokeStyle = isSteel ? "#56b4e9" : "#f8fafc";
      ctx.lineWidth = Math.max(3, 0.6 * zoom / CELL);
      ctx.setLineDash([5, 3]);
      ctx.stroke();
      ctx.setLineDash([]);
      for (const [jx, jy] of [[s1x, s1y], [s2x, s2y]]) {
        ctx.beginPath();
        ctx.arc(jx, jy, 2.6, 0, Math.PI * 2);
        ctx.fillStyle = "#ffea00";
        ctx.fill();
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.2;
        ctx.stroke();
      }
    }
    if (specs.length) {
      const [sgx, sgz] = worldToGrid(pipeDraft.x, pipeDraft.z);
      const [ssx, ssy] = gridToScreen(sgx, sgz);
      const [rx, ry] = getPipeDraftRotateHandleScreen();
      ctx.strokeStyle = "#56b4e9";
      ctx.lineWidth = 1.8;
      ctx.beginPath(); ctx.moveTo(ssx, ssy); ctx.lineTo(rx, ry); ctx.stroke();
      ctx.beginPath(); ctx.arc(rx, ry, 5.5, 0, Math.PI * 2);
      ctx.fillStyle = "#56b4e9"; ctx.fill();
      ctx.strokeStyle = "#0b0e12"; ctx.lineWidth = 1.6; ctx.stroke();
      ctx.beginPath(); ctx.arc(rx, ry, 1.8, 0, Math.PI * 2);
      ctx.fillStyle = "#ffffff"; ctx.fill();
      ctx.font = "bold 10px sans-serif";
      drawLabel(`${specs.length}× ${isSteel ? "Steel" : "Concrete"}`, ssx + 8, ssy - 8, isSteel ? "#56b4e9" : "#ffea00");
    }
    ctx.restore();
  }

  // Add Wash Plant & Adjustable Pad Draft Preview
  if (wpDraft) {
    const cfg = getWpAddConfig();
    const isTrommel = cfg.entityType === "trommel";
    const feat = computeWpFeatures(wpDraft.x, wpDraft.z, wpDraft.yaw, cfg);
    const padBox = feat.padBox;
    if (cfg.action === "relocate" && cfg.existingObj) {
      const [ox, oz] = worldToGrid(cfg.existingObj.x, cfg.existingObj.z);
      const [osx, osy] = gridToScreen(ox, oz);
      const [nx, nz] = worldToGrid(wpDraft.x, wpDraft.z);
      const [nsx, nsy] = gridToScreen(nx, nz);
      if (Math.hypot(nsx - osx, nsy - osy) > 4) {
        ctx.save();
        ctx.strokeStyle = "#56b4e9";
        ctx.lineWidth = 1.8;
        ctx.setLineDash([5, 4]);
        ctx.beginPath(); ctx.moveTo(osx, osy); ctx.lineTo(nsx, nsy); ctx.stroke();
        ctx.setLineDash([]);
        ctx.beginPath(); ctx.arc(osx, osy, 4, 0, Math.PI * 2);
        ctx.fillStyle = "#56b4e9"; ctx.fill();
        ctx.restore();
      }
    }
    if (cfg.fixGround) {
      if (cfg.edgeBlendM > 0) {
        const bg = cfg.edgeBlendM / CELL;
        const outer = { ...padBox, hw: padBox.hw + bg, hh: padBox.hh + bg };
        const oc = getPlanCorners(outer).map(([gx, gz]) => gridToScreen(gx, gz));
        ctx.save();
        ctx.beginPath();
        ctx.moveTo(oc[0][0], oc[0][1]);
        for (let k = 1; k < 4; k++) ctx.lineTo(oc[k][0], oc[k][1]);
        ctx.closePath();
        ctx.strokeStyle = "rgba(86, 180, 233, 0.85)";
        ctx.lineWidth = 1.8;
        ctx.setLineDash([5, 4]);
        ctx.stroke();
        ctx.restore();
      }
      const sc = getPlanCorners(padBox).map(([gx, gz]) => gridToScreen(gx, gz));
      ctx.save();
      ctx.beginPath();
      ctx.moveTo(sc[0][0], sc[0][1]);
      for (let k = 1; k < 4; k++) ctx.lineTo(sc[k][0], sc[k][1]);
      ctx.closePath();
      ctx.fillStyle = "rgba(230, 159, 0, 0.22)";
      ctx.fill();
      ctx.strokeStyle = "#ffea00";
      ctx.lineWidth = 2.0;
      ctx.stroke();
      ctx.restore();
      drawWpFeatureOverlays(feat, cfg, false);
    }
    if (!isTrommel && !cfg.deployed && cfg.padUseDeployed) {
      drawOrientedFootprint(
        { x: wpDraft.x, z: wpDraft.z, yaw: wpDraft.yaw, width_m: 4.2, length_m: 11.5, setup_progress: 1, mode: "set-up", kind: cfg.plantKind },
        { fill: "rgba(255, 180, 70, 0.08)", stroke: "rgba(255, 180, 70, 0.45)", lineWidth: 1.2, ghost: true, minWpx: 10, minLpx: 16, badgeType: "wash_plant" }
      );
    }
    drawOrientedFootprint(
      isTrommel
        ? { x: wpDraft.x, z: wpDraft.z, yaw: wpDraft.yaw, width_m: 2.8, length_m: 9.5, kind: cfg.plantKind }
        : { x: wpDraft.x, z: wpDraft.z, yaw: wpDraft.yaw, width_m: 4.2, length_m: 11.5, setup_progress: cfg.deployed ? 1 : 0, mode: cfg.deployed ? "set-up" : "stowed", kind: cfg.plantKind },
      { fill: isTrommel ? "rgba(167, 139, 250, 0.50)" : "rgba(255, 159, 67, 0.50)", stroke: "#ffffff", lineWidth: 1.8, minWpx: 10, minLpx: 16, badgeType: isTrommel ? "equipment" : "wash_plant" }
    );
    if (cfg.fixGround) {
      const ehs = getWpPadEdgeHandlesScreen(padBox);
      ctx.save();
      for (const h of ehs) {
        ctx.save();
        ctx.translate(h.sx, h.sy);
        ctx.rotate(padBox.angle);
        ctx.fillStyle = "#ffea00";
        ctx.strokeStyle = "#0b0e12";
        ctx.lineWidth = 1.6;
        ctx.fillRect(-4.5, -4.5, 9, 9);
        ctx.strokeRect(-4.5, -4.5, 9, 9);
        ctx.restore();
      }
      ctx.font = "bold 9px sans-serif";
      const fh = ehs.find(h => h.side === "front");
      const rh = ehs.find(h => h.side === "rear");
      if (fh) drawLabel(isTrommel ? "FRONT" : "HOPPER", fh.sx + 7, fh.sy + 3, "#ffea00");
      if (rh) drawLabel(isTrommel ? "REAR" : "TAILINGS", rh.sx + 7, rh.sy + 3, "#ffd180");
      ctx.restore();
    }
    const [wgx, wgz] = worldToGrid(wpDraft.x, wpDraft.z);
    const [wsx, wsy] = gridToScreen(wgx, wgz);
    const [wrx, wry] = getWpDraftRotateHandleScreen();
    ctx.save();
    ctx.strokeStyle = "#56b4e9";
    ctx.lineWidth = 1.8;
    ctx.beginPath(); ctx.moveTo(wsx, wsy); ctx.lineTo(wrx, wry); ctx.stroke();
    ctx.beginPath(); ctx.arc(wrx, wry, 5.5, 0, Math.PI * 2);
    ctx.fillStyle = "#56b4e9"; ctx.fill();
    ctx.strokeStyle = "#0b0e12"; ctx.lineWidth = 1.6; ctx.stroke();
    ctx.beginPath(); ctx.arc(wrx, wry, 1.8, 0, Math.PI * 2);
    ctx.fillStyle = "#ffffff"; ctx.fill();
    ctx.restore();
  }

  // Inspected Pin
  if (pin) {
    const [px, py] = gridToScreen(pin[0], pin[1]);
    ctx.strokeStyle = "#ffffff";
    ctx.lineWidth = 2;
    ctx.beginPath();
    ctx.arc(px, py, 7, 0, Math.PI * 2);
    ctx.moveTo(px - 11, py); ctx.lineTo(px + 11, py);
    ctx.moveTo(px, py - 11); ctx.lineTo(px, py + 11);
    ctx.stroke();
  }
  ctx.restore();
}

function drawSlopeGuideArrow(hGx, hGz, lGx, lGz) {
  const [hsx, hsy] = gridToScreen(hGx, hGz);
  const [lsx, lsy] = gridToScreen(lGx, lGz);
  const ang = Math.atan2(lsy - hsy, lsx - hsx);
  ctx.save();
  ctx.strokeStyle = "#56b4e9";
  ctx.lineWidth = 2.4;
  ctx.beginPath();
  ctx.moveTo(hsx, hsy);
  ctx.lineTo(lsx, lsy);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(lsx, lsy);
  ctx.lineTo(lsx - Math.cos(ang - 0.45) * 10, lsy - Math.sin(ang - 0.45) * 10);
  ctx.lineTo(lsx - Math.cos(ang + 0.45) * 10, lsy - Math.sin(ang + 0.45) * 10);
  ctx.closePath();
  ctx.fillStyle = "#56b4e9";
  ctx.fill();
  ctx.font = "bold 10px sans-serif";
  drawLabel("HIGH", hsx + 4, hsy - 4, "#ffea00");
  drawLabel("LOW", lsx + 4, lsy + 10, "#56b4e9");
  ctx.restore();
}

function pointInOrientedBox(gx, gz, obj, padGrid) {
  const [ogx, ogz] = worldToGrid(obj.x, obj.z);
  const dx = gx - ogx, dz = gz - ogz;
  const h = obj.yaw ?? obj.heading ?? 0;
  const c = Math.cos(h), s = Math.sin(h);
  const lx = dx * c - dz * s;
  const ly = dx * s + dz * c;
  const hw = ((obj.width_m || 2.0) / (2 * CELL)) + padGrid;
  const hl = ((obj.length_m || 2.0) / (2 * CELL)) + padGrid;
  return Math.abs(lx) <= hw && Math.abs(ly) <= hl;
}

function pointInWashPlant(gx, gz, wp, padGrid) {
  if (pointInOrientedBox(gx, gz, wp, padGrid)) return true;
  const p = getWashPlantDeployProgress(wp);
  if (p <= 0.05) return false;
  const [ogx, ogz] = worldToGrid(wp.x, wp.z);
  const dx = gx - ogx, dz = gz - ogz;
  const h = wp.yaw ?? 0;
  const c = Math.cos(h), s = Math.sin(h);
  const lx = dx * c - dz * s;
  const ly = dx * s + dz * c;
  const isTw2xPt = isTw2xWashPlant("wash_plant", wp.kind);
  const fwdExtM = isTw2xPt ? (8.5 + 3.5 * p) : (5.75 + 0.85 * p);
  if (Math.abs(lx) <= (1.7 / CELL) + padGrid && ly >= 5.5 / CELL && ly <= (fwdExtM / CELL) + padGrid) return true;
  if (Math.abs(lx) <= ((2.1 + 1.1 * p) / CELL) + padGrid && ly >= -((5.75 + 6.0 * p) / CELL) - padGrid && ly <= -(5.5 / CELL) + padGrid) return true;
  if (Math.abs(lx) <= (1.4 / CELL) + padGrid && ly >= -((5.75 + 8.3 * p) / CELL) - padGrid && ly <= -((5.75 + 6.0 * p) / CELL) + padGrid) return true;
  return false;
}

function pointDistToSegSq(px, py, ax, ay, bx, by) {
  const vx = bx - ax, vy = by - ay;
  const wx = px - ax, wy = py - ay;
  const lenSq = vx * vx + vy * vy;
  const t = lenSq > 1e-9 ? Math.max(0, Math.min(1, (wx * vx + wy * vy) / lenSq)) : 0;
  const dx = px - (ax + t * vx), dy = py - (ay + t * vy);
  return dx * dx + dy * dy;
}

function pointInPolygonWorld(wx, wz, poly, padM) {
  if (!poly || poly.length < 3) return false;
  let inside = false;
  const padSq = padM * padM;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const [xi, zi] = poly[i];
    const [xj, zj] = poly[j];
    if (pointDistToSegSq(wx, wz, xj, zj, xi, zi) <= padSq) return true;
    const intersect = ((zi > wz) !== (zj > wz)) &&
      (wx < (xj - xi) * (wz - zi) / ((zj - zi) || 1e-12) + xi);
    if (intersect) inside = !inside;
  }
  return inside;
}

function findStructureByIdx(idx) {
  const list = META.structures || [];
  if (list[idx] && (list[idx].idx == null || list[idx].idx === idx)) return list[idx];
  return list.find(s => s.idx === idx) || null;
}

function getSelectedEntityObj(sel = selectedEntity) {
  if (!sel) return null;
  if (sel.kind === "vehicle") return (META.vehicles || [])[sel.idx] || null;
  if (sel.kind === "wash_plant") return (META.wash_plants || [])[sel.idx] || null;
  if (sel.kind === "water_pump") return (META.water_pumps || [])[sel.idx] || null;
  if (sel.kind === "water_source") return (META.water_sources || [])[sel.idx] || null;
  if (sel.kind === "pipe") return (META.pipes || [])[sel.idx] || null;
  if (sel.kind === "structure") return findStructureByIdx(sel.idx);
  return null;
}

function hitTestSelectable(clientX, clientY) {
  const [gx, gz] = screenToGrid(clientX, clientY);
  const [wx, wz] = gridToWorld(gx, gz);
  const padGrid = Math.max(0.6, 6 / zoom);
  const padM = padGrid * CELL;

  // Priority center-dot pass so water sources remain clickable underneath placed wash plants or structures
  if (document.getElementById("ly-water-sources")?.checked && META.water_sources?.length) {
    const rect = mapCanvas.getBoundingClientRect();
    const px = clientX - rect.left, py = clientY - rect.top;
    for (let i = META.water_sources.length - 1; i >= 0; i--) {
      const ws = META.water_sources[i];
      const [wsGx, wsGz] = worldToGrid(ws.x, ws.z);
      const [sx, sy] = gridToScreen(wsGx, wsGz);
      if (Math.hypot(px - sx, py - sy) <= 10) {
        return { kind: "water_source", idx: i };
      }
    }
  }

  if (document.getElementById("ly-veh")?.checked && META.vehicles?.length) {
    for (let i = META.vehicles.length - 1; i >= 0; i--) {
      if (pointInOrientedBox(gx, gz, META.vehicles[i], padGrid)) {
        return { kind: "vehicle", idx: i };
      }
    }
  }
  if (document.getElementById("ly-wp")?.checked && META.wash_plants?.length) {
    for (let i = META.wash_plants.length - 1; i >= 0; i--) {
      if (pointInWashPlant(gx, gz, META.wash_plants[i], padGrid)) {
        return { kind: "wash_plant", idx: i };
      }
    }
  }
  if (document.getElementById("ly-pipes")?.checked && META.water_pumps?.length) {
    for (let i = META.water_pumps.length - 1; i >= 0; i--) {
      if (pointInOrientedBox(gx, gz, META.water_pumps[i], padGrid)) {
        return { kind: "water_pump", idx: i };
      }
    }
  }
  if (document.getElementById("ly-pipes")?.checked && META.pipes?.length) {
    for (let i = META.pipes.length - 1; i >= 0; i--) {
      if (pointInOrientedBox(gx, gz, META.pipes[i], Math.max(padGrid, 0.7))) {
        return { kind: "pipe", idx: i };
      }
    }
  }
  if (META.structures?.length) {
    const prio = ["gold_room", "brick", "equipment", "building", "sheet_piling"];
    for (const cat of prio) {
      const style = STRUCT_STYLE[cat];
      if (!document.getElementById(style.layerId)?.checked) continue;
      for (let i = META.structures.length - 1; i >= 0; i--) {
        const st = META.structures[i];
        if (st.category !== cat) continue;
        const hit = (st.polygon && st.polygon.length >= 3)
          ? pointInPolygonWorld(wx, wz, st.polygon, padM)
          : pointInOrientedBox(gx, gz, st, padGrid);
        if (hit) return { kind: "structure", idx: st.idx ?? i };
      }
    }
  }
  if (document.getElementById("ly-water-sources")?.checked && META.water_sources?.length) {
    for (let i = META.water_sources.length - 1; i >= 0; i--) {
      const ws = META.water_sources[i];
      if (Math.hypot(wx - ws.x, wz - ws.z) <= (ws.radius_m || 2) + padM) {
        return { kind: "water_source", idx: i };
      }
    }
  }
  return null;
}

function hitTestVehicle(clientX, clientY) {
  const hit = hitTestSelectable(clientX, clientY);
  return hit && hit.kind === "vehicle" ? hit.idx : null;
}

function hitTestRoadPin(clientX, clientY) {
  if (!roadPoints.length) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  for (let i = roadPoints.length - 1; i >= 0; i--) {
    const [sx, sy] = gridToScreen(roadPoints[i][0], roadPoints[i][1]);
    if (Math.hypot(px - sx, py - sy) <= 11) return i;
  }
  return null;
}

function hitTestRoadSegment(clientX, clientY) {
  if (roadPoints.length < 2) return null;
  if (hitTestRoadPin(clientX, clientY) !== null) return null;
  const curveMode = document.getElementById("road-curve-mode")?.value || "smooth";
  const cl = sampleRoadCenterline(roadPoints, curveMode);
  if (cl.samples.length < 2) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  let bestDist = 8.0;
  let bestSegIdx = null;
  let prevS = gridToScreen(cl.samples[0].gx, cl.samples[0].gz);
  for (let i = 1; i < cl.samples.length; i++) {
    const curS = gridToScreen(cl.samples[i].gx, cl.samples[i].gz);
    const dx = curS[0] - prevS[0], dy = curS[1] - prevS[1];
    const len2 = dx * dx + dy * dy;
    const t = len2 > 1e-6 ? Math.max(0, Math.min(1, ((px - prevS[0]) * dx + (py - prevS[1]) * dy) / len2)) : 0;
    const d = Math.hypot(px - (prevS[0] + dx * t), py - (prevS[1] + dy * t));
    if (d <= bestDist) {
      bestDist = d;
      bestSegIdx = cl.samples[i].segIdx;
    }
    prevS = curS;
  }
  return bestSegIdx !== null ? { insertIdx: bestSegIdx } : null;
}

function updateModeHint() {
  const planHint = planShapeMode === "box"
    ? "Click two opposite corners to draw a dig box. Drag corners/edges to resize, inside to move, or the blue round handle to rotate (Shift snaps 15°)."
    : "Click map to place dig boundary points (3+ pts). Drag pins to move, click an edge to insert a point, right-click a pin to delete.";
  const hints = {
    inspect: "Click any cell or entity (incl. pipes) to inspect. Drag to move, drag the blue handle to turn, or delete selected pipes.",
    slice: "Click Start (A) and End (B) on the map to plot a live cross-section.",
    plan: planHint,
    road: "Click map to place waypoints. Drag pins to move, click centerline to insert bend, right-click pin to delete. Use + Add Branch for slope-matched junctions (Shift-click another road to loop end back).",
    pipe: "Click map to place concrete or steel pipes (2.4 m each). Shift-click a second point to aim direction & span count. Drag to move or drag the blue handle to rotate.",
    wash_plant: "Click map to place a wash plant & ground pad. Drag the plant to move, drag the blue handle to rotate, or drag the 4 yellow edge handles to resize each pad side."
  };
  const el = document.getElementById("mode-hint");
  if (el) el.textContent = hints[mode] || "";
}

function setMode(m) {
  mode = m;
  planDrag = null;
  planPointDragIdx = null;
  roadDragIdx = null;
  entityDrag = null;
  pipeDraftDrag = null;
  wpDraftDrag = null;
  if (mapCanvas) mapCanvas.style.cursor = "crosshair";
  ["inspect", "slice", "plan", "road", "pipe", "wash_plant"].forEach(id => {
    const btn = document.getElementById("btn-" + id);
    if (btn) btn.classList.toggle("active", id === m);
  });
  updateModeHint();
  const roadCard = document.getElementById("road-card");
  if (roadCard) {
    const anyPts = roadBranches.some(b => b.waypoints.length > 0) || roadBranches.length > 1;
    roadCard.style.display = (m === "road" || anyPts) ? "block" : "none";
  }
  const planCard = document.getElementById("planner-card");
  if (planCard) {
    const hasRegion = planShapeMode === "box" ? Boolean(planBox) : planPoints.length > 0;
    planCard.style.display = (m === "plan" || hasRegion) ? "block" : "none";
  }
  const pipeCard = document.getElementById("pipe-card");
  if (pipeCard) pipeCard.style.display = (m === "pipe" || Boolean(pipeDraft)) ? "block" : "none";
  const wpAddCard = document.getElementById("wp-add-card");
  if (wpAddCard) wpAddCard.style.display = (m === "wash_plant" || Boolean(wpDraft)) ? "block" : "none";
  if (m === "pipe") updatePipeAddPreview();
  if (m === "wash_plant") {
    populateWpTargetSelect();
    updateWashPlantAddPreview();
  }
  if (!suppressPrefsSave) switchSidebarTab("tools");
  drawOverlay();
  saveUiPrefs();
}

function renderPointSoil(soilEl, d) {
  const hdr = `<div style="font-size:10px;text-transform:uppercase;letter-spacing:0.6px;color:var(--muted);margin-bottom:4px">Soil State</div>`;
  const pct = (v, dec = 2) => (v != null && Number.isFinite(Number(v)))
    ? `${(Number(v) * 100).toFixed(0)}% (${Number(v).toFixed(dec)})`
    : "—";
  const mtr = (v, dec = 3) => (v != null && Number.isFinite(Number(v)))
    ? `${Number(v).toFixed(dec)} m`
    : "—";
  const turfStr = (d.turf != null && Number.isFinite(Number(d.turf)))
    ? `${Math.round(Number(d.turf))} / 255 (${Math.round(Number(d.turf) / 255 * 100)}%)`
    : "—";
  const cutStr = (d.cut_face_strength != null && Number.isFinite(Number(d.cut_face_strength)))
    ? Number(d.cut_face_strength).toFixed(2)
    : "—";
  const layers = Array.isArray(d.buried_layers) ? d.buried_layers : [];
  const buriedSummary = layers.length === 0
    ? "None"
    : `${layers.length} (${Number(d.buried_total_depth_m || 0).toFixed(3)} m)`;
  const soilRows = [
    ["Material Type", escHtml(formatMaterialName(d.material_id))],
    ["Loose Depth", mtr(d.loose_depth, 3)],
    ["Moisture", pct(d.moisture, 2)],
    ["Compaction", pct(d.compaction, 2)],
    ["Turf (Grass)", turfStr],
    ["Mud Depth", mtr(d.mud_plus_depth_remaining, 3)],
    ["Disturbance", pct(d.disturbance, 2)],
    ["Fracture", pct(d.fracture, 2)],
    ["Cut Face Strength", cutStr],
    ["Rut Depth", mtr(d.rut_depth, 3)],
    ["Washed Tailings", (d.tailings_thickness_m && Number(d.tailings_thickness_m) > 0) ? `${Number(d.tailings_thickness_m).toFixed(2)} m (${d.tailings_layers || 1} layer${(d.tailings_layers || 1) === 1 ? "" : "s"})` : "None"],
    ["Buried Layers", buriedSummary],
  ];
  let buriedListHtml = "";
  if (layers.length > 0) {
    buriedListHtml = `<div style="max-height:84px;overflow-y:auto;margin-top:4px;background:var(--bg);border:1px solid var(--border);border-radius:4px;padding:3px 6px;font-size:10px;line-height:1.45">` +
      layers.map((layer, i) =>
        `<div style="display:flex;justify-content:space-between;gap:6px"><span>#${i + 1}: ${Number(layer.depth_m || 0).toFixed(3)} m</span><span style="color:var(--muted)">${escHtml(formatMaterialName(layer.material_id))}</span></div>`
      ).join("") +
      `</div>`;
  }
  soilEl.innerHTML = hdr +
    soilRows.map(([k, v]) => `<div class="kv"><span class="k">${k}</span><span class="v">${v}</span></div>`).join("") +
    buriedListHtml;
}

function toggleVehicleInRoadBuilder(idx) {
  if (idx == null || !META.vehicles || !META.vehicles[idx]) return;
  if (roadSelectedVehicles.has(idx)) roadSelectedVehicles.delete(idx);
  else roadSelectedVehicles.add(idx);
  const chk = document.getElementById(`road-veh-${idx}`);
  if (chk) chk.checked = roadSelectedVehicles.has(idx);
  onRoadClearanceOrMachinesChange();
  if (pin) inspectPoint(pin[0], pin[1]);
  else drawOverlay();
}

function deselectEntity() {
  selectedEntity = null;
  entityDrag = null;
  if (pin) inspectPoint(pin[0], pin[1]);
  else drawOverlay();
}
const deselectVehicle = deselectEntity;

function isEntityMovable(kind, obj) {
  return Boolean(obj && obj.movable && obj.move_type && obj.raw_idx != null);
}

function getEntityKey(kind, obj, idx) {
  if (!obj) return `${kind}:${idx}`;
  return `${obj.move_type || kind}:${obj.raw_idx ?? idx}:${obj.stable_id || 0}`;
}

function getEntityYaw(obj) {
  return Number(obj?.yaw ?? obj?.heading ?? 0);
}

function setEntityYawField(obj, yawRad) {
  if (!obj) return;
  if ("yaw" in obj) obj.yaw = yawRad;
  if ("heading" in obj) obj.heading = yawRad;
  if (!("yaw" in obj) && !("heading" in obj)) obj.yaw = yawRad;
}

function getEntityRotateHandleScreen(obj) {
  const ang = getEntityYaw(obj);
  let fwdM = (obj.length_m || 2.0) * 0.5;
  if (obj.move_type === "wash_plant") {
    const p = getWashPlantDeployProgress(obj);
    fwdM = isTw2xWashPlant("wash_plant", obj.kind) ? (8.5 + 3.5 * p) : (5.75 + 0.85 * p);
  }
  const [fx, fz] = worldToGrid(obj.x + Math.sin(ang) * fwdM, obj.z + Math.cos(ang) * fwdM);
  const [mx, my] = gridToScreen(fx, fz);
  return [mx + Math.sin(ang) * 22, my + Math.cos(ang) * 22];
}

function hitTestSelectedEntityHandle(clientX, clientY) {
  if (!selectedEntity) return null;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!isEntityMovable(selectedEntity.kind, obj)) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  const [rx, ry] = getEntityRotateHandleScreen(obj);
  if (Math.hypot(px - rx, py - ry) <= 11) return "rotate";
  const [gx, gz] = screenToGrid(clientX, clientY);
  const padGrid = Math.max(0.5, 5 / zoom);
  const inside = selectedEntity.kind === "wash_plant"
    ? pointInWashPlant(gx, gz, obj, padGrid)
    : pointInOrientedBox(gx, gz, obj, padGrid);
  return inside ? "move" : null;
}

function rotateWorldDelta(dx, dz, dYaw) {
  const c = Math.cos(dYaw), s = Math.sin(dYaw);
  return [dx * c + dz * s, -dx * s + dz * c];
}

function captureGoldRoomInteriorOriginals(roomObj) {
  const interior = { tables: [], pallets: [] };
  const rx = Number(roomObj.x), rz = Number(roomObj.z), ryaw = getEntityYaw(roomObj);
  const c = Math.cos(ryaw), s = Math.sin(ryaw);
  for (const st of (META.structures || [])) {
    if (st.move_type === "gold_table" && Math.hypot(st.x - rx, st.z - rz) <= 4.5 && (st.kind || "").includes("container")) {
      interior.tables.push({ obj: st, x: st.x, z: st.z, yaw: getEntityYaw(st) });
    }
  }
  for (const pal of (META.pallets || [])) {
    if (pal.category !== "gold") continue;
    const dx = pal.x - rx, dz = pal.z - rz;
    const lx = dx * c - dz * s, lz = dx * s + dz * c;
    if (Math.abs(lx) <= 1.8 && Math.abs(lz) <= 3.6) {
      interior.pallets.push({ obj: pal, x: pal.x, z: pal.z });
    }
  }
  return interior;
}

function applyLocalEntityPose(kind, idx, newX, newZ, newYawRad, moveInterior = true) {
  const obj = getSelectedEntityObj({ kind, idx });
  if (!isEntityMovable(kind, obj)) return null;
  const eKey = getEntityKey(kind, obj, idx);
  if (!entityOriginals.has(eKey)) {
    const rec = {
      kind,
      idx,
      x: Number(obj.x),
      z: Number(obj.z),
      yaw: getEntityYaw(obj),
    };
    if (obj.move_type === "pipe") {
      rec.y = Number(obj.y ?? 0);
      rec.pitch = Number(obj.pitch ?? 0);
      rec.material = String(obj.material || "concrete");
    }
    if (obj.move_type === "gold_room") {
      rec.interior = captureGoldRoomInteriorOriginals(obj);
    }
    entityOriginals.set(eKey, rec);
  }
  const orig = entityOriginals.get(eKey);
  const clampedX = Math.max(-HALF, Math.min(HALF, Number(newX)));
  const clampedZ = Math.max(-HALF, Math.min(HALF, Number(newZ)));
  const normYaw = normalizeAngleDeg((newYawRad * 180) / Math.PI) * Math.PI / 180;

  obj.x = Math.round(clampedX * 100) / 100;
  obj.z = Math.round(clampedZ * 100) / 100;
  setEntityYawField(obj, Math.round(normYaw * 10000) / 10000);

  if (obj.move_type === "gold_room" && orig.interior) {
    const dYaw = normYaw - orig.yaw;
    for (const t of orig.interior.tables) {
      if (moveInterior) {
        const [ndx, ndz] = rotateWorldDelta(t.x - orig.x, t.z - orig.z, dYaw);
        t.obj.x = Math.round((clampedX + ndx) * 100) / 100;
        t.obj.z = Math.round((clampedZ + ndz) * 100) / 100;
        setEntityYawField(t.obj, Math.round((t.yaw + dYaw) * 10000) / 10000);
      } else {
        t.obj.x = t.x; t.obj.z = t.z; setEntityYawField(t.obj, t.yaw);
      }
    }
    for (const p of orig.interior.pallets) {
      if (moveInterior) {
        const [ndx, ndz] = rotateWorldDelta(p.x - orig.x, p.z - orig.z, dYaw);
        p.obj.x = Math.round((clampedX + ndx) * 100) / 100;
        p.obj.z = Math.round((clampedZ + ndz) * 100) / 100;
      } else {
        p.obj.x = p.x; p.obj.z = p.z;
      }
    }
  }

  const degStr = `${Math.round(normalizeAngleDeg(normYaw * 180 / Math.PI))}°`;
  const summary = `${obj.name || obj.move_type} → (${obj.x.toFixed(1)}, ${obj.z.toFixed(1)}) @ ${degStr}`;
  const payload = {
    move_type: obj.move_type,
    raw_idx: obj.raw_idx,
    stable_id: obj.stable_id ? String(obj.stable_id) : 0,
    x: obj.x,
    z: obj.z,
    yaw: normYaw,
    auto_ground_y: true,
    move_interior: Boolean(moveInterior),
  };
  if (obj.move_type === "pipe") {
    const autoYEl = document.getElementById("ent-pipe-auto-y");
    const yEl = document.getElementById("ent-pipe-y");
    const pitchEl = document.getElementById("ent-pipe-pitch");
    const matEl = document.getElementById("ent-pipe-mat");
    const autoY = autoYEl ? Boolean(autoYEl.checked) : true;
    payload.auto_ground_y = autoY;
    if (!autoY && yEl && Number.isFinite(parseFloat(yEl.value))) {
      payload.y = parseFloat(yEl.value);
      obj.y = payload.y;
    }
    if (pitchEl && Number.isFinite(parseFloat(pitchEl.value))) {
      const pRad = Math.max(-0.7854, Math.min(0.7854, parseFloat(pitchEl.value) * Math.PI / 180));
      payload.pitch = pRad;
      obj.pitch = Math.round(pRad * 10000) / 10000;
    }
    if (matEl && (matEl.value === "concrete" || matEl.value === "steel")) {
      payload.material = matEl.value;
      obj.material = matEl.value;
      const sidBig = obj.stable_id ? BigInt(String(obj.stable_id)) : 0n;
      const sidShort = sidBig > 0xffffffffn ? Number(sidBig & 0xffffffffn) : Number(sidBig);
      obj.name = `${matEl.value === "steel" ? "Steel" : "Concrete"} Pipe #${sidShort}`;
    }
  }
  upsertEntityQueueOp(eKey, obj.name || obj.move_type, summary, payload);
  return eKey;
}

function restoreEntityVisualFromOriginals(eKey) {
  const orig = entityOriginals.get(eKey);
  if (!orig) return;
  const obj = getSelectedEntityObj({ kind: orig.kind, idx: orig.idx });
  if (obj) {
    obj.x = orig.x;
    obj.z = orig.z;
    setEntityYawField(obj, orig.yaw);
    if (obj.move_type === "pipe" && orig.material) {
      obj.y = orig.y;
      obj.pitch = orig.pitch;
      obj.material = orig.material;
    }
  }
  if (orig.interior) {
    for (const t of orig.interior.tables) {
      t.obj.x = t.x; t.obj.z = t.z; setEntityYawField(t.obj, t.yaw);
    }
    for (const p of orig.interior.pallets) {
      p.obj.x = p.x; p.obj.z = p.z;
    }
  }
  entityOriginals.delete(eKey);
}

function resetEntityPose(eKey) {
  restoreEntityVisualFromOriginals(eKey);
  const qIdx = editQueue.findIndex(q => q.type === "entity_move" && q.entityKey === eKey);
  if (qIdx >= 0) editQueue.splice(qIdx, 1);
  renderEditQueue();
  if (pin) inspectPoint(pin[0], pin[1]);
  else drawOverlay();
}

function syncSelectedEntityMoveInputs() {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const deg = Math.round(normalizeAngleDeg((getEntityYaw(obj) * 180) / Math.PI) * 10) / 10;
  const map = {
    "ent-move-x": obj.x.toFixed(1),
    "ent-move-z": obj.z.toFixed(1),
    "ent-move-ang": deg,
    "ent-move-ang-slider": Math.round(deg),
  };
  for (const [id, val] of Object.entries(map)) {
    const el = document.getElementById(id);
    if (el && document.activeElement !== el) el.value = val;
  }
}

function onSelectedEntityPoseInput() {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!isEntityMovable(selectedEntity.kind, obj)) return;
  const x = parseFloat(document.getElementById("ent-move-x")?.value);
  const z = parseFloat(document.getElementById("ent-move-z")?.value);
  const deg = parseFloat(document.getElementById("ent-move-ang")?.value);
  if (!Number.isFinite(x) || !Number.isFinite(z) || !Number.isFinite(deg)) return;
  const moveIntEl = document.getElementById("ent-move-interior");
  const moveInterior = moveIntEl ? Boolean(moveIntEl.checked) : true;
  applyLocalEntityPose(selectedEntity.kind, selectedEntity.idx, x, z, normalizeAngleDeg(deg) * Math.PI / 180, moveInterior);
  const slider = document.getElementById("ent-move-ang-slider");
  if (slider && document.activeElement !== slider) slider.value = String(Math.round(normalizeAngleDeg(deg)));
  drawOverlay();
}

function setSelectedEntityAngleDeg(deg) {
  if (!selectedEntity || !Number.isFinite(deg)) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!isEntityMovable(selectedEntity.kind, obj)) return;
  const normDeg = normalizeAngleDeg(deg);
  const moveIntEl = document.getElementById("ent-move-interior");
  const moveInterior = moveIntEl ? Boolean(moveIntEl.checked) : true;
  applyLocalEntityPose(selectedEntity.kind, selectedEntity.idx, obj.x, obj.z, normDeg * Math.PI / 180, moveInterior);
  syncSelectedEntityMoveInputs();
  drawOverlay();
}

function nudgeSelectedEntityAngle(deltaDeg) {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const curDeg = (getEntityYaw(obj) * 180) / Math.PI;
  setSelectedEntityAngleDeg(curDeg + deltaDeg);
}

async function applyEntityMoveNow() {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!isEntityMovable(selectedEntity.kind, obj)) return;
  const statusEl = document.getElementById("ent-move-status");
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to save moves."; }
    return;
  }
  const eKey = getEntityKey(selectedEntity.kind, obj, selectedEntity.idx);
  const moveIntEl = document.getElementById("ent-move-interior");
  const moveInterior = moveIntEl ? Boolean(moveIntEl.checked) : true;
  const mv = {
    move_type: obj.move_type,
    raw_idx: obj.raw_idx,
    stable_id: obj.stable_id ? String(obj.stable_id) : 0,
    x: obj.x,
    z: obj.z,
    yaw: getEntityYaw(obj),
    auto_ground_y: true,
    move_interior: moveInterior,
  };
  if (obj.move_type === "pipe") {
    const autoYEl = document.getElementById("ent-pipe-auto-y");
    const yEl = document.getElementById("ent-pipe-y");
    const pitchEl = document.getElementById("ent-pipe-pitch");
    const matEl = document.getElementById("ent-pipe-mat");
    const autoY = autoYEl ? Boolean(autoYEl.checked) : true;
    mv.auto_ground_y = autoY;
    if (!autoY && yEl && Number.isFinite(parseFloat(yEl.value))) mv.y = parseFloat(yEl.value);
    if (pitchEl && Number.isFinite(parseFloat(pitchEl.value))) {
      mv.pitch = Math.max(-0.7854, Math.min(0.7854, parseFloat(pitchEl.value) * Math.PI / 180));
    }
    if (matEl && (matEl.value === "concrete" || matEl.value === "steel")) mv.material = matEl.value;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const btn = document.getElementById("btn-apply-ent-move");
  if (btn) btn.disabled = true;
  showSaveBanner("saving", `Backing up & moving ${obj.name || obj.move_type} in ${targetSlot}...`);
  try {
    const res = await fetch("/api/move-entities", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ moves: [mv], slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    const savedSel = { ...selectedEntity };
    const savedPin = pin ? [...pin] : null;
    entityOriginals.delete(eKey);
    const qIdx = editQueue.findIndex(q => q.type === "entity_move" && q.entityKey === eKey);
    if (qIdx >= 0) editQueue.splice(qIdx, 1);
    if (data.meta && data.blob_b64) {
      await loadGridPayload(data.meta, data.blob_b64, true);
    }
    syncCommitIndicators(data.commit_seq);
    selectedEntity = savedSel;
    if (savedPin) inspectPoint(savedPin[0], savedPin[1]);
    renderEditQueue();
    const okMsg = `Backup OK · Moved ${obj.name || obj.move_type}${commitTag(data.commit_seq)}`;
    showSaveBanner("done", okMsg);
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ ${err.message}`; }
    showSaveBanner("error", `Move failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = false;
  }
}

// --- Pipe Add / Delete & Wash Plant Add + Adjustable Pad Helpers ---
function sampleLocalTerrainH(wx, wz) {
  const [gx, gz] = worldToGrid(wx, wz);
  const ix = Math.max(0, Math.min(W - 1, Math.round(gx)));
  const iz = Math.max(0, Math.min(W - 1, Math.round(gz)));
  return curH ? curH[iz * W + ix] * 0.01 : 0;
}

function queueDeleteSelectedPipe() {
  if (!selectedEntity || selectedEntity.kind !== "pipe") return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const target = obj.stable_id ? { stable_id: String(obj.stable_id), raw_idx: obj.raw_idx } : { raw_idx: obj.raw_idx };
  queueOperation("delete_pipes", "Delete Pipe", `Delete ${obj.name || "Pipe"}`, { pipes: [target] });
  const st = document.getElementById("ent-move-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued delete for ${obj.name || "Pipe"}.`; }
}

async function deleteSelectedPipeNow() {
  if (!selectedEntity || selectedEntity.kind !== "pipe") return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const statusEl = document.getElementById("ent-move-status");
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to delete pipes."; }
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  if (!window.confirm(`Delete ${obj.name || "Pipe"} from ${targetSlot}? A backup will run first.`)) return;
  const btn = document.getElementById("btn-del-pipe");
  if (btn) btn.disabled = true;
  showSaveBanner("saving", `Backing up & deleting ${obj.name || "Pipe"} in ${targetSlot}...`);
  try {
    const res = await fetch("/api/delete-pipes", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        slot: targetSlot,
        pipes: [{ stable_id: obj.stable_id ? String(obj.stable_id) : 0, raw_idx: obj.raw_idx }],
      }),
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (!data.deleted_count) {
      const warnMsg = "No matching pipe found in save — reload the map and retry.";
      if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = `⚠ ${warnMsg}`; }
      showSaveBanner("error", warnMsg);
      return;
    }
    const savedPin = pin ? [...pin] : null;
    selectedEntity = null;
    if (data.meta && data.blob_b64) await loadGridPayload(data.meta, data.blob_b64, true);
    syncCommitIndicators(data.commit_seq);
    if (savedPin) inspectPoint(savedPin[0], savedPin[1]);
    showSaveBanner("done", `Backup OK · Deleted ${obj.name || "Pipe"}${commitTag(data.commit_seq)}`);
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ ${err.message}`; }
    showSaveBanner("error", `Delete pipe failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = false;
  }
}

// --- Water Source Inspect / Disable / Enable / Update / Delete Helpers ---
function findOverlappingWaterSources(obj) {
  if (!obj || !META.water_sources?.length) return [];
  const entityRad = Math.max(Number(obj.width_m || 4), Number(obj.length_m || 4)) * 0.5 + 2.0;
  const out = [];
  for (let i = 0; i < META.water_sources.length; i++) {
    const ws = META.water_sources[i];
    if (!ws.enabled) continue;
    const d = Math.hypot(Number(obj.x) - Number(ws.x), Number(obj.z) - Number(ws.z));
    if (d <= Number(ws.radius_m || 0) + entityRad) {
      out.push({ idx: i, dist: d, ws });
    }
  }
  out.sort((a, b) => a.dist - b.dist);
  return out;
}

function selectWaterSourceByIdx(idx) {
  const ws = (META.water_sources || [])[idx];
  if (!ws) return;
  const chk = document.getElementById("ly-water-sources");
  if (chk && !chk.checked) chk.checked = true;
  selectedEntity = { kind: "water_source", idx };
  const [gx, gz] = worldToGrid(ws.x, ws.z);
  switchSidebarTab("tools");
  drawOverlay();
  inspectPoint(gx, gz);
}

function buildWaterSourceEditPayload(obj, action) {
  const edit = {
    action,
    x: Number(obj.x),
    z: Number(obj.z),
    raw_idx: obj.raw_idx,
  };
  if (action === "enable") {
    const flowEl = document.getElementById("ws-edit-flow");
    const fv = flowEl ? parseFloat(flowEl.value) : NaN;
    edit.flow_m3s = Number.isFinite(fv) && fv > 0 ? fv : Number(obj.default_flow_m3s || 0.8);
  } else if (action === "update") {
    const flowEl = document.getElementById("ws-edit-flow");
    const radEl = document.getElementById("ws-edit-radius");
    const maxYEl = document.getElementById("ws-edit-maxy");
    const fv = flowEl ? parseFloat(flowEl.value) : NaN;
    const rv = radEl ? parseFloat(radEl.value) : NaN;
    const mv = maxYEl ? parseFloat(maxYEl.value) : NaN;
    if (Number.isFinite(fv) && fv >= 0) edit.flow_m3s = fv;
    if (Number.isFinite(rv) && rv > 0) edit.radius_m = rv;
    if (Number.isFinite(mv)) edit.max_surface_m = mv;
  }
  return edit;
}

function queueEditWaterSource(action) {
  if (!selectedEntity || selectedEntity.kind !== "water_source") return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const edit = buildWaterSourceEditPayload(obj, action);
  const labelMap = {
    disable: "Disable Water Source",
    enable: "Enable Water Source",
    update: "Update Water Source",
    delete: "Delete Water Source",
  };
  const verb = action.charAt(0).toUpperCase() + action.slice(1);
  queueOperation(
    "edit_water_sources",
    labelMap[action] || "Edit Water Source",
    `${verb} ${obj.name || "Water Source"}`,
    { edits: [edit] }
  );
  const st = document.getElementById("ws-edit-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued ${action} for ${obj.name || "Water Source"}.`; }
  drawOverlay();
}

async function applyEditWaterSourcesRequest(edits, descText, btnEl, statusEl) {
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to edit water sources."; }
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  if (btnEl) btnEl.disabled = true;
  showSaveBanner("saving", `Backing up & applying ${descText} in ${targetSlot}...`);
  try {
    const res = await fetch("/api/edit-water-sources", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot: targetSlot, edits }),
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (!data.changed_count) {
      const warnMsg = "No matching water source found in save — reload the map and retry.";
      if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = `⚠ ${warnMsg}`; }
      showSaveBanner("error", warnMsg);
      return;
    }
    const savedPin = pin ? [...pin] : null;
    const prevSelWs = selectedEntity && selectedEntity.kind === "water_source"
      ? getSelectedEntityObj(selectedEntity)
      : null;
    const isDelete = edits.every(e => e.action === "delete");
    if (isDelete) selectedEntity = null;
    if (data.meta && data.blob_b64) await loadGridPayload(data.meta, data.blob_b64, true);
    if (!isDelete && prevSelWs && META.water_sources?.length) {
      const reIdx = META.water_sources.findIndex(w => Math.hypot(w.x - prevSelWs.x, w.z - prevSelWs.z) <= 0.25);
      selectedEntity = reIdx >= 0 ? { kind: "water_source", idx: reIdx } : null;
    }
    syncCommitIndicators(data.commit_seq);
    drawOverlay();
    if (savedPin) inspectPoint(savedPin[0], savedPin[1]);
    showSaveBanner("done", `Backup OK · ${descText}${commitTag(data.commit_seq)}`);
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ ${err.message}`; }
    showSaveBanner("error", `Water source edit failed: ${err.message}`);
  } finally {
    if (btnEl) btnEl.disabled = false;
  }
}

async function applyEditWaterSourceNow(action) {
  if (!selectedEntity || selectedEntity.kind !== "water_source") return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  if (action === "delete") {
    if (!window.confirm(`Permanently delete ${obj.name || "Water Source"} from ${targetSlot}? A backup will run first.\n\nTip: Disabling sets flow to 0 and can be undone later.`)) return;
  }
  const btnId = action === "update" ? "btn-ws-update" : (action === "delete" ? "btn-ws-delete" : "btn-ws-toggle");
  const edit = buildWaterSourceEditPayload(obj, action);
  const label = `${action.charAt(0).toUpperCase() + action.slice(1)} ${obj.name || "Water Source"}`;
  await applyEditWaterSourcesRequest([edit], label, document.getElementById(btnId), document.getElementById("ws-edit-status"));
}

async function disableOverlappingWaterSourcesNow() {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  const overlaps = findOverlappingWaterSources(obj);
  if (!overlaps.length) return;
  const edits = overlaps.map(o => ({
    action: "disable",
    x: Number(o.ws.x),
    z: Number(o.ws.z),
    raw_idx: o.ws.raw_idx,
  }));
  await applyEditWaterSourcesRequest(
    edits,
    `Disable ${overlaps.length} overlapping water source(s)`,
    document.getElementById("btn-ws-disable-overlap"),
    document.getElementById("ent-move-status")
  );
}

function buildPipeDraftList() {
  if (!pipeDraft) return [];
  const mat = (document.getElementById("pipe-add-material")?.value || "concrete") === "steel" ? "steel" : "concrete";
  const count = Math.max(1, Math.min(40, parseInt(document.getElementById("pipe-add-count")?.value || "1", 10) || 1));
  const autoConnect = Boolean(document.getElementById("pipe-add-autoconnect")?.checked);
  const followSlope = Boolean(document.getElementById("pipe-add-follow-slope")?.checked);
  const pitchDeg = parseFloat(document.getElementById("pipe-add-pitch")?.value || "0") || 0;
  const yOff = Math.max(-3, Math.min(5, parseFloat(document.getElementById("pipe-add-yoffset")?.value || "0.30") || 0));
  const yaw = pipeDraft.yaw || 0;
  const fx = Math.sin(yaw), fz = Math.cos(yaw);
  const L = 2.4;
  const out = [];
  for (let i = 0; i < count; i++) {
    const px = Math.max(-HALF, Math.min(HALF, pipeDraft.x + fx * i * L));
    const pz = Math.max(-HALF, Math.min(HALF, pipeDraft.z + fz * i * L));
    let pitchRad = Math.max(-0.7854, Math.min(0.7854, pitchDeg * Math.PI / 180));
    if (followSlope && count > 1) {
      const h0 = sampleLocalTerrainH(px - fx * 1.2, pz - fz * 1.2);
      const h1 = sampleLocalTerrainH(px + fx * 1.2, pz + fz * 1.2);
      pitchRad = Math.max(-0.7854, Math.min(0.7854, Math.atan2(h1 - h0, L)));
    }
    out.push({
      material: mat,
      x: Math.round(px * 100) / 100,
      z: Math.round(pz * 100) / 100,
      yaw: Math.round(yaw * 10000) / 10000,
      pitch: Math.round(pitchRad * 10000) / 10000,
      auto_ground_y: true,
      y_offset_m: yOff,
      auto_connect: autoConnect,
    });
  }
  return out;
}

function getPipeDraftRotateHandleScreen() {
  if (!pipeDraft) return [0, 0];
  const count = Math.max(1, Math.min(40, parseInt(document.getElementById("pipe-add-count")?.value || "1", 10) || 1));
  const yaw = pipeDraft.yaw || 0;
  const distM = (count - 1) * 2.4 + 1.2;
  const [ex, ez] = worldToGrid(pipeDraft.x + Math.sin(yaw) * distM, pipeDraft.z + Math.cos(yaw) * distM);
  const [mx, my] = gridToScreen(ex, ez);
  return [mx + Math.sin(yaw) * 22, my + Math.cos(yaw) * 22];
}

function hitTestPipeDraft(clientX, clientY) {
  if (!pipeDraft) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  const [rx, ry] = getPipeDraftRotateHandleScreen();
  if (Math.hypot(px - rx, py - ry) <= 11) return "rotate";
  const count = Math.max(1, Math.min(40, parseInt(document.getElementById("pipe-add-count")?.value || "1", 10) || 1));
  const yaw = pipeDraft.yaw || 0;
  const [g1x, g1z] = worldToGrid(pipeDraft.x - Math.sin(yaw) * 1.2, pipeDraft.z - Math.cos(yaw) * 1.2);
  const [g2x, g2z] = worldToGrid(pipeDraft.x + Math.sin(yaw) * ((count - 1) * 2.4 + 1.2), pipeDraft.z + Math.cos(yaw) * ((count - 1) * 2.4 + 1.2));
  const [s1x, s1y] = gridToScreen(g1x, g1z);
  const [s2x, s2y] = gridToScreen(g2x, g2z);
  return Math.sqrt(pointDistToSegSq(px, py, s1x, s1y, s2x, s2y)) <= 10 ? "move" : null;
}

function syncPipeDraftInputs() {
  if (!pipeDraft) return;
  const deg = Math.round(normalizeAngleDeg(pipeDraft.yaw * 180 / Math.PI) * 10) / 10;
  const map = {
    "pipe-add-x": pipeDraft.x.toFixed(1),
    "pipe-add-z": pipeDraft.z.toFixed(1),
    "pipe-add-yaw": deg,
    "pipe-add-yaw-slider": Math.round(deg),
  };
  for (const [id, val] of Object.entries(map)) {
    const el = document.getElementById(id);
    if (el && document.activeElement !== el) el.value = val;
  }
}

function onPipeDraftInput() {
  const x = parseFloat(document.getElementById("pipe-add-x")?.value);
  const z = parseFloat(document.getElementById("pipe-add-z")?.value);
  const deg = parseFloat(document.getElementById("pipe-add-yaw")?.value || "0");
  if (!Number.isFinite(x) || !Number.isFinite(z)) return;
  pipeDraft = {
    x: Math.max(-HALF, Math.min(HALF, x)),
    z: Math.max(-HALF, Math.min(HALF, z)),
    yaw: normalizeAngleDeg(Number.isFinite(deg) ? deg : 0) * Math.PI / 180,
  };
  const sl = document.getElementById("pipe-add-yaw-slider");
  if (sl && document.activeElement !== sl) sl.value = String(Math.round(normalizeAngleDeg(deg)));
  updatePipeAddPreview();
}

function setPipeDraftYawDeg(deg) {
  if (!pipeDraft || !Number.isFinite(deg)) return;
  pipeDraft.yaw = normalizeAngleDeg(deg) * Math.PI / 180;
  syncPipeDraftInputs();
  updatePipeAddPreview();
}

function nudgePipeDraftYaw(deltaDeg) {
  if (!pipeDraft) return;
  setPipeDraftYawDeg((pipeDraft.yaw * 180 / Math.PI) + deltaDeg);
}

function clearPipeDraft() {
  pipeDraft = null;
  pipeDraftDrag = null;
  const st = document.getElementById("pipe-add-status");
  if (st) st.textContent = "";
  updatePipeAddPreview();
  if (mode !== "pipe") {
    const card = document.getElementById("pipe-card");
    if (card) card.style.display = "none";
  }
}

function updatePipeAddPreview() {
  const card = document.getElementById("pipe-card");
  if (card && (mode === "pipe" || pipeDraft)) card.style.display = "block";
  const sumEl = document.getElementById("pipe-add-summary");
  const btn = document.getElementById("btn-add-pipe");
  const qBtn = document.getElementById("btn-queue-pipe");
  if (!pipeDraft) {
    if (sumEl) sumEl.textContent = "Click on the map to place a pipe start point.";
    if (btn) btn.disabled = true;
    if (qBtn) qBtn.disabled = true;
    drawOverlay();
    return;
  }
  syncPipeDraftInputs();
  const specs = buildPipeDraftList();
  const matLbl = specs[0].material === "steel" ? "Steel" : "Concrete";
  const totM = (specs.length * 2.4).toFixed(1);
  const gy0 = sampleLocalTerrainH(specs[0].x, specs[0].z);
  const deg = Math.round(normalizeAngleDeg(pipeDraft.yaw * 180 / Math.PI));
  if (sumEl) {
    sumEl.innerHTML =
      `<div class="kv"><span class="k">Run</span><span class="v">${specs.length}× ${matLbl} (${totM} m)</span></div>` +
      `<div class="kv"><span class="k">Start</span><span class="v">X ${specs[0].x.toFixed(1)}, Z ${specs[0].z.toFixed(1)} @ ${deg}°</span></div>` +
      `<div class="kv"><span class="k">Start Ground / Pipe Y</span><span class="v">${gy0.toFixed(2)} → ${(gy0 + specs[0].y_offset_m).toFixed(2)} m</span></div>`;
  }
  if (btn) btn.disabled = !APP_CONFIG.server_mode;
  if (qBtn) qBtn.disabled = false;
  drawOverlay();
}

function queueAddPipes() {
  const specs = buildPipeDraftList();
  if (!specs.length) return;
  const matLbl = specs[0].material === "steel" ? "Steel" : "Concrete";
  const summary = `Add ${specs.length}× ${matLbl} pipe(s) at (${specs[0].x.toFixed(1)}, ${specs[0].z.toFixed(1)})`;
  queueOperation("add_pipes", "Add Pipes", summary, { pipes: specs });
  const st = document.getElementById("pipe-add-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued ${specs.length}× ${matLbl} pipe(s).`; }
}

async function addPipesInSave() {
  const specs = buildPipeDraftList();
  if (!specs.length) return;
  const statusEl = document.getElementById("pipe-add-status");
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to add pipes."; }
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const matLbl = specs[0].material === "steel" ? "Steel" : "Concrete";
  if (!window.confirm(`Add ${specs.length}× ${matLbl} pipe(s) (${(specs.length * 2.4).toFixed(1)} m) to ${targetSlot}? A backup will run first.`)) return;
  const btn = document.getElementById("btn-add-pipe");
  if (btn) btn.disabled = true;
  showSaveBanner("saving", `Backing up & adding ${specs.length}× ${matLbl} pipe(s) to ${targetSlot}...`);
  try {
    const res = await fetch("/api/add-pipes", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot: targetSlot, pipes: specs }),
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (data.meta && data.blob_b64) await loadGridPayload(data.meta, data.blob_b64, true);
    syncCommitIndicators(data.commit_seq);
    const msg = `Backup OK · Added ${data.added_count}× ${matLbl} pipe(s)${commitTag(data.commit_seq)}`;
    if (statusEl) { statusEl.style.color = "var(--ok)"; statusEl.textContent = `✓ ${msg}`; }
    showSaveBanner("done", msg);
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ ${err.message}`; }
    showSaveBanner("error", `Add pipes failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = !(pipeDraft && APP_CONFIG.server_mode);
  }
}

// --- Add Wash Plant & Adjustable Pad ---
let _lastWpPitStyle = null;

function isTw2xWashPlant(entityType, plantKind) {
  if (entityType === "trommel") return false;
  return String(plantKind || "tw2x").trim().toLowerCase() === "tw2x";
}

function formatWpKindLabel(kind) {
  const k = String(kind || "tw2x").toLowerCase();
  if (k === "tw2x") return "TW2X Wash Plant";
  if (k === "mobile-trommel" || k.includes("trommel")) return `Mobile Gold Trommel (${kind})`;
  return kind;
}

function populateWpTargetSelect(forceValue = null) {
  const sel = document.getElementById("wp-target-select");
  if (!sel) return;
  const prevVal = forceValue != null ? forceValue : sel.value;
  const wps = META.wash_plants || [];
  const trommels = (META.structures || []).filter(st => st.move_type === "trommel");

  const parts = [];
  if (wps.length || trommels.length) {
    parts.push(`<optgroup label="Relocate Existing on Map">`);
    wps.forEach((wp, i) => {
      const val = `relocate|wash_plant|${wp.raw_idx ?? i}|${wp.stable_id || 0}|${wp.kind || "tw2x"}`;
      const stateTxt = wp.mode || (getWashPlantDeployProgress(wp) > 0.05 ? "set-up" : "stowed");
      parts.push(`<option value="${escHtml(val)}">${escHtml(wp.name || `Wash Plant #${i + 1}`)} (${escHtml((wp.kind || "tw2x").toUpperCase())} · ${escHtml(stateTxt)})</option>`);
    });
    trommels.forEach((tr, i) => {
      const val = `relocate|trommel|${tr.raw_idx ?? i}|${tr.stable_id || 0}|${tr.kind || "mobile-trommel"}`;
      parts.push(`<option value="${escHtml(val)}">${escHtml(tr.name || `Mobile Trommel #${i + 1}`)} (trommel)</option>`);
    });
    parts.push(`</optgroup>`);
  }

  parts.push(`<optgroup label="Spawn New Wash Plant">`);
  const seenKinds = new Set(["tw2x"]);
  parts.push(`<option value="add|wash_plant||0|tw2x">New TW2X Wash Plant</option>`);
  for (const wp of wps) {
    const k = String(wp.kind || "tw2x");
    if (!seenKinds.has(k)) {
      seenKinds.add(k);
      parts.push(`<option value="${escHtml(`add|wash_plant||0|${k}`)}">New ${escHtml(formatWpKindLabel(k))}</option>`);
    }
  }
  if (trommels.length > 0) {
    const tKind = String(trommels[0].kind || "mobile-trommel");
    parts.push(`<option value="${escHtml(`add|trommel||0|${tKind}`)}">New Mobile Gold Trommel</option>`);
  } else {
    parts.push(`<option value="add|trommel||0|mobile-trommel" disabled>New Mobile Gold Trommel (buy 1 in-game to enable)</option>`);
  }
  parts.push(`</optgroup>`);

  sel.innerHTML = parts.join("");
  if (prevVal && Array.from(sel.options).some(o => o.value === prevVal && !o.disabled)) {
    sel.value = prevVal;
  } else if (wps.length > 0) {
    sel.value = `relocate|wash_plant|${wps[0].raw_idx ?? 0}|${wps[0].stable_id || 0}|${wps[0].kind || "tw2x"}`;
  } else {
    sel.value = "add|wash_plant||0|tw2x";
  }
  syncWpTargetControls();
}

function parseWpTargetValue() {
  const sel = document.getElementById("wp-target-select");
  const raw = sel?.value || "add|wash_plant||0|tw2x";
  const [action = "add", entityType = "wash_plant", rawIdxStr = "", sidStr = "0", plantKind = "tw2x"] = raw.split("|");
  const rawIdx = rawIdxStr !== "" ? parseInt(rawIdxStr, 10) : null;
  const stableId = sidStr && sidStr !== "0" ? sidStr : 0;
  let existingObj = null;
  if (action === "relocate") {
    if (entityType === "wash_plant") {
      existingObj = (META.wash_plants || []).find(w =>
        (stableId && String(w.stable_id) === String(stableId)) || (rawIdx != null && w.raw_idx === rawIdx)
      ) || null;
    } else if (entityType === "trommel") {
      existingObj = (META.structures || []).find(st =>
        st.move_type === "trommel" &&
        ((stableId && String(st.stable_id) === String(stableId)) || (rawIdx != null && st.raw_idx === rawIdx))
      ) || null;
    }
  }
  return { action, entityType, rawIdx, stableId, plantKind, existingObj };
}

function syncWpTargetControls() {
  const tgt = parseWpTargetValue();
  const isTrommel = tgt.entityType === "trommel";
  const stateRow = document.getElementById("wp-add-state-row");
  if (stateRow) stateRow.style.display = isTrommel ? "none" : "grid";
  const depRow = document.getElementById("wp-pad-deployed-row");
  if (depRow) depRow.style.display = isTrommel ? "none" : "flex";
  const btn = document.getElementById("btn-add-wp");
  if (btn) {
    btn.textContent = tgt.action === "relocate"
      ? (isTrommel ? "Move Trommel onto Pad" : "Move & Deploy Plant on Pad")
      : (isTrommel ? "Spawn Trommel on Pad" : "Add Wash Plant to Save");
  }
  const hint = document.getElementById("wp-target-hint");
  if (hint) {
    if (tgt.action === "relocate" && tgt.existingObj) {
      hint.textContent = `Moving existing unit from X ${tgt.existingObj.x.toFixed(1)}, Z ${tgt.existingObj.z.toFixed(1)} (keeps gold & stats).`;
    } else {
      hint.textContent = isTrommel
        ? "Spawns a new Mobile Gold Trommel cloned from an existing one in this save."
        : `Spawns a new ${formatWpKindLabel(tgt.plantKind)} at the target pad.`;
    }
  }
}

function onWpTargetSelectChange() {
  const tgt = parseWpTargetValue();
  const nextStyle = isTw2xWashPlant(tgt.entityType, tgt.plantKind) ? "tw2x" : "rear";
  if (_lastWpPitStyle && _lastWpPitStyle !== nextStyle) {
    const layoutEl = document.getElementById("wp-pit-layout");
    const wEl = document.getElementById("wp-pit-width");
    const lEl = document.getElementById("wp-pit-length");
    const dirEl = document.getElementById("wp-drain-dir");
    if (nextStyle === "tw2x") {
      if (layoutEl) layoutEl.value = "split";
      if (wEl) wEl.value = "12.0";
      if (lEl) lEl.value = "6.0";
      if (dirEl) dirEl.value = "both";
    } else {
      if (layoutEl) layoutEl.value = "single";
      if (wEl) wEl.value = "6";
      if (lEl) lEl.value = "6";
      if (dirEl) dirEl.value = "rear";
    }
  }
  _lastWpPitStyle = nextStyle;
  if (tgt.action === "relocate" && tgt.existingObj) {
    if (!wpDraft) {
      wpDraft = {
        x: Number(tgt.existingObj.x),
        z: Number(tgt.existingObj.z),
        yaw: getEntityYaw(tgt.existingObj),
      };
    }
    if (tgt.entityType === "wash_plant") {
      const stEl = document.getElementById("wp-add-state");
      if (stEl) stEl.value = getWashPlantDeployProgress(tgt.existingObj) > 0.05 ? "set-up" : "stowed";
    }
  }
  syncWpTargetControls();
  updateWashPlantAddPreview();
}

function openWashPlantPadForSelected() {
  if (!selectedEntity) return;
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return;
  let val = null;
  if (selectedEntity.kind === "wash_plant") {
    val = `relocate|wash_plant|${obj.raw_idx ?? selectedEntity.idx}|${obj.stable_id || 0}|${obj.kind || "tw2x"}`;
  } else if (selectedEntity.kind === "structure" && obj.move_type === "trommel") {
    val = `relocate|trommel|${obj.raw_idx}|${obj.stable_id || 0}|${obj.kind || "mobile-trommel"}`;
  }
  if (!val) return;
  wpDraft = { x: Number(obj.x), z: Number(obj.z), yaw: getEntityYaw(obj) };
  populateWpTargetSelect(val);
  if (selectedEntity.kind === "wash_plant") {
    const stEl = document.getElementById("wp-add-state");
    if (stEl) stEl.value = getWashPlantDeployProgress(obj) > 0.05 ? "set-up" : "stowed";
  }
  setMode("wash_plant");
  const card = document.getElementById("wp-add-card");
  if (card) card.scrollIntoView({ behavior: "smooth", block: "nearest" });
}

function onWpHopperGroundToggle() {
  const chk = document.getElementById("wp-hopper-ground");
  const frontEl = document.getElementById("wp-pad-front");
  if (chk?.checked && frontEl) {
    const cur = parseFloat(frontEl.value);
    if (!Number.isFinite(cur) || cur < 6) {
      frontEl.value = "8";
    }
  }
  updateWashPlantAddPreview();
}

function sampleLocalWaterLevel(wx, wz, radiusM = 80, mode = "median") {
  if (!curH || !waterD) return null;
  const [gxC, gzC] = worldToGrid(wx, wz);
  const radG = Math.max(1, radiusM / CELL);
  const r2 = radG * radG;
  const gx0 = Math.max(0, Math.floor(gxC - radG));
  const gx1 = Math.min(W - 1, Math.ceil(gxC + radG));
  const gz0 = Math.max(0, Math.floor(gzC - radG));
  const gz1 = Math.min(W - 1, Math.ceil(gzC + radG));
  const surfs = [];
  for (let gz = gz0; gz <= gz1; gz++) {
    const dz = gz - gzC, dz2 = dz * dz;
    const row = gz * W;
    for (let gx = gx0; gx <= gx1; gx++) {
      const dx = gx - gxC;
      if (dx * dx + dz2 > r2) continue;
      const idx = row + gx;
      const wd = waterD[idx] * 0.01;
      if (wd > 0.05) {
        surfs.push(curH[idx] * 0.01 + wd);
      }
    }
  }
  if (!surfs.length) return null;
  if (mode === "max") return Math.max(...surfs);
  surfs.sort((a, b) => a - b);
  const mid = surfs.length >> 1;
  return (surfs.length % 2 === 1) ? surfs[mid] : 0.5 * (surfs[mid - 1] + surfs[mid]);
}

function getWpAddConfig() {
  const num = (id, def, lo, hi) => {
    const v = parseFloat(document.getElementById(id)?.value);
    return Number.isFinite(v) ? Math.max(lo, Math.min(hi, v)) : def;
  };
  const tgt = parseWpTargetValue();
  const matRaw = document.getElementById("wp-pad-material")?.value ?? "4";
  const hMode = document.getElementById("wp-pad-height-mode")?.value || "level_avg";
  return {
    action: tgt.action,
    entityType: tgt.entityType,
    plantKind: tgt.plantKind,
    existingRawIdx: tgt.rawIdx,
    existingStableId: tgt.stableId,
    existingObj: tgt.existingObj,
    deployed: tgt.entityType === "trommel" ? false : (document.getElementById("wp-add-state")?.value || "stowed") === "set-up",
    fixGround: Boolean(document.getElementById("wp-fix-ground")?.checked ?? true),
    padUseDeployed: tgt.entityType === "trommel" ? false : Boolean(document.getElementById("wp-pad-deployed")?.checked ?? true),
    padFront: num("wp-pad-front", 4, 0, 40),
    padRear: num("wp-pad-rear", 4, 0, 40),
    padLeft: num("wp-pad-left", 4, 0, 40),
    padRight: num("wp-pad-right", 4, 0, 40),
    edgeBlendM: num("wp-pad-blend", 4, 0, 15),
    padHeightMode: hMode,
    targetHeightM: hMode === "custom" ? parseFloat(document.getElementById("wp-pad-custom-y")?.value || "0") : null,
    materialId: matRaw === "-1" ? null : parseInt(matRaw, 10),
    firmPad: Boolean(document.getElementById("wp-pad-firm")?.checked ?? true),
    dryAroundPad: Boolean(document.getElementById("wp-dry-area")?.checked ?? true),
    clearBuried: Boolean(document.getElementById("wp-pad-clear-buried")?.checked),
    hopperGroundLevel: Boolean(document.getElementById("wp-hopper-ground")?.checked),
    hopperDropM: num("wp-hopper-drop", 3.0, 1.0, 5.0),
    waterPit: Boolean(document.getElementById("wp-water-pit")?.checked),
    pitLayout: (document.getElementById("wp-pit-layout")?.value || "split").toLowerCase(),
    pitDepthM: num("wp-pit-depth", 2.0, 1.2, 4.5),
    pitWidthM: num("wp-pit-width", 12.0, 3.0, 24.0),
    pitLengthM: num("wp-pit-length", 6.0, 3.0, 20.0),
    drainPipes: Boolean(document.getElementById("wp-drain-pipes")?.checked),
    drainMaterial: (document.getElementById("wp-drain-material")?.value || "concrete").toLowerCase(),
    drainDirection: (document.getElementById("wp-drain-dir")?.value || "both").toLowerCase(),
    drainLengthM: num("wp-drain-length", 14.4, 4.8, 60.0),
    drainSlopePct: num("wp-drain-slope", 2.5, 0.5, 15.0),
    drainOutfallPit: Boolean(document.getElementById("wp-drain-outfall")?.checked ?? true),
    drainOutfallSizeM: num("wp-drain-outfall-size", 6.0, 4.0, 16.0),
  };
}

function computeWpPitsSpec(useDeployed, entityType, extra) {
  if (!extra?.waterPit) return [];
  const isTr = entityType === "trommel";
  const isTw2x = isTw2xWashPlant(entityType, extra?.plantKind);
  const pitLayout = extra.pitLayout === "single" ? "single" : "split";
  const pitWall = 0.75;
  const wallIn = 0.35;
  if (!isTw2x) {
    const baseRear = isTr ? 4.75 : (useDeployed ? 14.05 : 5.75);
    const pitY1 = isTr ? -5.5 : -(baseRear + 0.5);
    const pitWallF = 0.55;
    const effLen = Math.max(3, Math.min(20, extra.pitLengthM ?? 10.5));
    const pitY0 = pitY1 - effLen;
    const rawW = Math.max(3, Math.min(20, extra.pitWidthM ?? 5.5));
    if (pitLayout === "split") {
      const sideW = Math.max(3.5, 0.5 * rawW);
      return [
        { name: "left", label: "L SLUICE PIT", x0: -(1.0 + sideW), x1: -1.0, y0: pitY0, y1: pitY1, wallL: pitWall, wallR: wallIn, wallB: pitWall, wallF: pitWallF },
        { name: "right", label: "R SLUICE PIT", x0: 1.0, x1: 1.0 + sideW, y0: pitY0, y1: pitY1, wallL: wallIn, wallR: pitWall, wallB: pitWall, wallF: pitWallF },
      ];
    }
    return [
      { name: "center", label: "CATCH PIT", x0: -0.5 * rawW, x1: 0.5 * rawW, y0: pitY0, y1: pitY1, wallL: pitWall, wallR: pitWall, wallB: pitWall, wallF: pitWallF },
    ];
  }
  // TW2X: zero side ditches — entire left & right sides stay flat from ply = -7.70 m (pole idx 54) through +16.0 m.
  // Front runoff pool(s) feature a 45° vertical ramp and 45° horizontal corner flares toward the sluice tips.
  const effW = Math.max(3.0, Math.min(24.0, extra.pitWidthM ?? 12.0));
  const halfW = pitLayout === "split" ? Math.max(3.5, 0.5 * effW) : (0.5 * effW);
  const run45Nom = Math.max(1.0, Math.min(2.5, extra.pitDepthM ?? 2.0));
  const frontY1 = -7.70 - run45Nom;
  const frontWallF = run45Nom;
  const frontLen = Math.max(3.0, Math.min(20, extra.pitLengthM ?? 6.0));
  const frontY0 = frontY1 - frontLen;
  const flareMeta = { flare45: true, flareLipBaseY: -7.70, flareLipCapY: -4.50, flareXFlat: 3.20 };
  const rawPits = (pitLayout === "split")
    ? [
      { name: "left_front", label: "L RUNOFF", x0: -halfW, x1: -1.0, y0: frontY0, y1: frontY1, wallL: pitWall, wallR: wallIn, wallB: pitWall, wallF: frontWallF, ...flareMeta },
      { name: "right_front", label: "R RUNOFF", x0: 1.0, x1: halfW, y0: frontY0, y1: frontY1, wallL: wallIn, wallR: pitWall, wallB: pitWall, wallF: frontWallF, ...flareMeta },
    ]
    : [
      { name: "front", label: "FRONT RUNOFF", x0: -halfW, x1: halfW, y0: frontY0, y1: frontY1, wallL: pitWall, wallR: pitWall, wallB: pitWall, wallF: frontWallF, ...flareMeta },
    ];
  return rawPits.map(p => {
    const poolW = p.x1 - p.x0, poolL = p.y1 - p.y0;
    const maxR = Math.max(0.9, 0.44 * Math.min(poolW, poolL));
    const rInner = Math.min(0.85, 0.45 * maxR);
    return {
      ...p,
      sumpCx: 0.5 * (p.x0 + p.x1),
      sumpCy: 0.5 * (p.y0 + p.y1),
      sumpRInner: rInner,
      sumpPaintR: Math.min(1.05, rInner + 0.20),
    };
  });
}

function computeWpPadBox(x, z, yaw, useDeployed, padFront, padRear, padLeft, padRight, entityType = "wash_plant", extra = null) {
  const isTr = entityType === "trommel";
  const isTw2x = isTw2xWashPlant(entityType, extra?.plantKind);
  const baseL = isTr ? 1.4 : (useDeployed ? 3.2 : 2.1);
  const baseR = isTr ? 1.4 : (useDeployed ? 3.2 : 2.1);
  const baseF = isTr ? 4.75 : (isTw2x ? (useDeployed ? 16.0 : 11.5) : (useDeployed ? 6.6 : 5.75));
  const baseB = isTr ? 4.75 : (useDeployed ? 14.05 : 5.75);
  let effBaseL = baseL;
  let effBaseR = baseR;
  const pl = Math.max(0, Math.min(40, padLeft));
  const pr = Math.max(0, Math.min(40, padRight));
  let lxMin = -(baseL + pl);
  let lxMax = baseR + pr;
  let lyMin = -(baseB + Math.max(0, Math.min(40, padRear)));
  let lyMax = baseF + Math.max(0, Math.min(40, padFront));
  const pits = computeWpPitsSpec(useDeployed, entityType, extra);
  if (pits.length) {
    if (isTw2x) {
      const outerX = Math.max(...pits.map(p => Math.max(Math.abs(p.x0), Math.abs(p.x1))));
      effBaseL = Math.max(baseL, outerX + 0.75);
      effBaseR = Math.max(baseR, outerX + 0.75);
      lxMin = -(effBaseL + pl);
      lxMax = effBaseR + pr;
      for (const p of pits) {
        lyMin = Math.min(lyMin, p.y0 - p.wallB);
        lyMax = Math.max(lyMax, p.y1 + p.wallF);
      }
    } else {
      for (const p of pits) {
        lxMin = Math.min(lxMin, p.x0 - p.wallL);
        lxMax = Math.max(lxMax, p.x1 + p.wallR);
        lyMin = Math.min(lyMin, p.y0 - p.wallB);
      }
    }
  }
  const offLx = 0.5 * (lxMin + lxMax);
  const offLy = 0.5 * (lyMin + lyMax);
  const cy = Math.cos(yaw), sy = Math.sin(yaw);
  const wxC = x + offLx * cy + offLy * sy;
  const wzC = z - offLx * sy + offLy * cy;
  const [cx, cz] = worldToGrid(wxC, wzC);
  return {
    cx, cz,
    hw: 0.5 * (lxMax - lxMin) / CELL,
    hh: 0.5 * (lyMax - lyMin) / CELL,
    angle: -yaw,
    baseL, baseR, baseF, baseB,
    effBaseL, effBaseR,
    lxMin, lxMax, lyMin, lyMax,
    widthM: lxMax - lxMin,
    lengthM: lyMax - lyMin,
  };
}

function computeWpFeatures(x, z, yaw, cfg, padYOverride = null) {
  const isTr = cfg.entityType === "trommel";
  const isTw2x = isTw2xWashPlant(cfg.entityType, cfg.plantKind);
  const useDep = Boolean(cfg.deployed || cfg.padUseDeployed);
  const baseL = isTr ? 1.4 : (useDep ? 3.2 : 2.1);
  const baseB = isTr ? 4.75 : (useDep ? 14.05 : 5.75);
  const padBox = computeWpPadBox(
    x, z, yaw, useDep,
    cfg.padFront, cfg.padRear, cfg.padLeft, cfg.padRight,
    cfg.entityType, cfg
  );
  const cy = Math.cos(yaw), sy = Math.sin(yaw);
  const toWorld = (plx, ply) => [x + plx * cy + ply * sy, z - plx * sy + ply * cy];
  const rectToBox = (x0, x1, y0, y1) => {
    const [wx, wz] = toWorld(0.5 * (x0 + x1), 0.5 * (y0 + y1));
    const [cx, cz] = worldToGrid(wx, wz);
    return { cx, cz, hw: 0.5 * (x1 - x0) / CELL, hh: 0.5 * (y1 - y0) / CELL, angle: -yaw };
  };

  let bayBox = null;
  let dumpApronPt = null;
  if (cfg.hopperGroundLevel) {
    const bayHw = baseL + 0.8;
    const bayF = isTr ? 4.5 : (isTw2x ? (useDep ? 10.0 : 7.5) : (useDep ? 5.9 : 5.5));
    const bayB = -(baseB + 0.5);
    bayBox = rectToBox(-bayHw, bayHw, bayB, bayF);
    dumpApronPt = toWorld(0, bayF + 1.4);
  }

  const pitsSpec = computeWpPitsSpec(useDep, cfg.entityType, cfg);
  const pits = pitsSpec.map(p => {
    const poolW = p.x1 - p.x0, poolL = p.y1 - p.y0;
    const maxR = Math.max(0.9, 0.44 * Math.min(poolW, poolL));
    const rInner = p.sumpRInner ?? Math.min(0.85, 0.45 * maxR);
    const sumpCx = p.sumpCx ?? (0.5 * (p.x0 + p.x1));
    const sumpCy = p.sumpCy ?? (0.5 * (p.y0 + p.y1));
    const sumpPaintR = p.sumpPaintR ?? Math.min(1.05, rInner + 0.20);
    let flarePoly = null;
    if (p.flare45) {
      const xs = [];
      const steps = 8;
      for (let si = 0; si <= steps; si++) xs.push(p.x0 + (p.x1 - p.x0) * (si / steps));
      const lipAt = (px) => Math.min(p.flareLipCapY, p.flareLipBaseY + Math.max(0, Math.abs(px) - p.flareXFlat));
      const polyLocal = [[p.x0, p.y0], [p.x1, p.y0]];
      for (let si = steps; si >= 0; si--) polyLocal.push([xs[si], lipAt(xs[si])]);
      flarePoly = polyLocal.map(([lx, ly]) => toWorld(lx, ly));
    }
    return {
      ...p,
      box: rectToBox(p.x0, p.x1, p.y0, p.y1),
      sumpCx, sumpCy, sumpRInner: rInner, sumpPaintR,
      sumpWorld: toWorld(sumpCx, sumpCy),
      flarePoly,
    };
  });
  const pitBox = pits.length ? pits[0].box : null;
  const localLakeY = cfg.waterPit ? (sampleLocalWaterLevel(x, z, 80, "median") ?? sampleLocalWaterLevel(x, z, 160, "median")) : null;

  let padY = padYOverride;
  if (padY == null || !Number.isFinite(padY)) {
    padY = sampleLocalTerrainH(x, z);
    if (curH) {
      const ca = Math.cos(padBox.angle), sa = Math.sin(padBox.angle);
      const extX = Math.abs(padBox.hw * ca) + Math.abs(padBox.hh * sa);
      const extZ = Math.abs(padBox.hw * sa) + Math.abs(padBox.hh * ca);
      const gx0 = Math.max(0, Math.floor(padBox.cx - extX));
      const gx1 = Math.min(W - 1, Math.ceil(padBox.cx + extX));
      const gz0 = Math.max(0, Math.floor(padBox.cz - extZ));
      const gz1 = Math.min(W - 1, Math.ceil(padBox.cz + extZ));
      const hs = [];
      for (let gz = gz0; gz <= gz1; gz++) {
        for (let gx = gx0; gx <= gx1; gx++) {
          const dx = gx - padBox.cx, dz = gz - padBox.cz;
          const lx = dx * ca + dz * sa, lz = -dx * sa + dz * ca;
          if (Math.abs(lx) <= padBox.hw + 1e-6 && Math.abs(lz) <= padBox.hh + 1e-6) {
            hs.push(curH[gz * W + gx] * 0.01);
          }
        }
      }
      if (hs.length) {
        if (cfg.padHeightMode === "level_high") padY = Math.max(...hs);
        else if (cfg.padHeightMode === "level_avg") padY = hs.reduce((a, b) => a + b, 0) / hs.length;
        else if (cfg.padHeightMode === "custom" && Number.isFinite(cfg.targetHeightM)) padY = cfg.targetHeightM;
      }
    }
  }
  const plantY = cfg.hopperGroundLevel ? (padY - (cfg.hopperDropM ?? 3.0)) : padY;
  let pitY = null;
  if (pits.length) {
    const rawPitY = plantY - (cfg.pitDepthM ?? 2.0);
    pitY = (localLakeY != null && (plantY - 0.60) >= (localLakeY + 0.15))
      ? Math.max(rawPitY, localLakeY + 0.15)
      : rawPitY;
  }

  const drainRuns = [];
  if (cfg.waterPit && cfg.drainPipes && pits.length) {
    const slopePct = Math.max(0.5, Math.min(15, cfg.drainSlopePct ?? 2.5));
    const pitch = Math.max(-0.35, Math.min(-0.001, -Math.atan(slopePct / 100.0)));
    const cosP = Math.cos(pitch);
    const sinP = Math.sin(pitch);
    const pipeLenM = 2.4;
    const outfallBlend = 1.8;
    const outfallSize = Math.max(4, Math.min(16, cfg.drainOutfallSizeM ?? 6.0));
    const runSpecs = [];
    const dir = cfg.drainDirection || "both";
    const pitLayout = cfg.pitLayout === "single" ? "single" : "split";
    if (isTw2x) {
      const fp = pits[0], rp = pits[pits.length - 1];
      const frontCy = 0.5 * (fp.y0 + fp.y1);
      const frontXMid = 0.5 * (1.0 + Math.abs(rp.x1));
      if (dir === "left" || dir === "both") {
        const inLx = fp.x0 + 0.6;
        runSpecs.push({ direction: "left", pitName: "left", inLx, inLy: frontCy, dx: -1, dy: 0, padClear: (inLx - padBox.lxMin) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "right" || dir === "both") {
        const inLx = rp.x1 - 0.6;
        runSpecs.push({ direction: "right", pitName: "right", inLx, inLy: frontCy, dx: 1, dy: 0, padClear: (padBox.lxMax - inLx) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "rear") {
        if (pitLayout === "split") {
          const inLy = fp.y0 + 0.6;
          runSpecs.push({ direction: "rear", pitName: "left", inLx: -frontXMid, inLy, dx: 0, dy: -1, padClear: (inLy - padBox.lyMin) + 0.8 + outfallBlend + 0.5 });
          runSpecs.push({ direction: "rear", pitName: "right", inLx: frontXMid, inLy, dx: 0, dy: -1, padClear: (inLy - padBox.lyMin) + 0.8 + outfallBlend + 0.5 });
        } else {
          const inLy = fp.y0 + 0.6;
          runSpecs.push({ direction: "rear", pitName: "front", inLx: 0, inLy, dx: 0, dy: -1, padClear: (inLy - padBox.lyMin) + 0.8 + outfallBlend + 0.5 });
        }
      }
    } else if (pitLayout === "split" && pits.length === 2) {
      const [lp, rp] = pits;
      const pitCy = 0.5 * (lp.y0 + lp.y1);
      if (dir === "left" || dir === "both") {
        const inLx = lp.x0 + 0.6;
        runSpecs.push({ direction: "left", pitName: "left", inLx, inLy: pitCy, dx: -1, dy: 0, padClear: (inLx - padBox.lxMin) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "right" || dir === "both") {
        const inLx = rp.x1 - 0.6;
        runSpecs.push({ direction: "right", pitName: "right", inLx, inLy: pitCy, dx: 1, dy: 0, padClear: (padBox.lxMax - inLx) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "rear") {
        for (const p of [lp, rp]) {
          const inLy = p.y0 + 0.6;
          runSpecs.push({ direction: "rear", pitName: p.name, inLx: 0.5 * (p.x0 + p.x1), inLy, dx: 0, dy: -1, padClear: (inLy - padBox.lyMin) + 0.8 + outfallBlend + 0.5 });
        }
      }
    } else {
      const cp = pits[0];
      const pitCy = 0.5 * (cp.y0 + cp.y1);
      if (dir === "left" || dir === "both") {
        const inLx = cp.x0 + 0.6;
        runSpecs.push({ direction: "left", pitName: "center", inLx, inLy: pitCy, dx: -1, dy: 0, padClear: (inLx - padBox.lxMin) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "right" || dir === "both") {
        const inLx = cp.x1 - 0.6;
        runSpecs.push({ direction: "right", pitName: "center", inLx, inLy: pitCy, dx: 1, dy: 0, padClear: (padBox.lxMax - inLx) + 0.8 + outfallBlend + 0.5 });
      }
      if (dir === "rear") {
        const inLy = cp.y0 + 0.6;
        runSpecs.push({ direction: "rear", pitName: "center", inLx: 0, inLy, dx: 0, dy: -1, padClear: (inLy - padBox.lyMin) + 0.8 + outfallBlend + 0.5 });
      }
    }

    const rPipe = 0.40, minCover = 0.35, lakeFreeboard = 0.15;
    for (const rs of runSpecs) {
      const effHoriz = Math.max(cfg.drainLengthM ?? 14.4, rs.padClear);
      const nPieces = Math.max(2, Math.min(30, Math.ceil(effHoriz / (pipeLenM * cosP))));
      const horizTotal = nPieces * pipeLenM * cosP;
      const outLx = rs.inLx + rs.dx * horizTotal;
      const outLy = rs.inLy + rs.dy * horizTotal;
      const [inWx, inWz] = toWorld(rs.inLx, rs.inLy);
      const [outWx, outWz] = toWorld(outLx, outLy);
      const endDy = nPieces * pipeLenM * sinP;
      const pipeDrop = Math.max(0, -endDy);
      let outfallBox = null;
      if (cfg.drainOutfallPit) {
        const ocOff = 0.5 * outfallSize - 0.8;
        const [ocWx, ocWz] = toWorld(outLx + rs.dx * ocOff, outLy + rs.dy * ocOff);
        const [ocx, ocz] = worldToGrid(ocWx, ocWz);
        outfallBox = { cx: ocx, cz: ocz, hw: (0.5 * outfallSize) / CELL, hh: (0.5 * outfallSize) / CELL, angle: -yaw };
      }

      const outWaterY = sampleLocalWaterLevel(outWx, outWz, 10, "max");
      const effWaterY = (localLakeY != null && outWaterY != null) ? Math.max(localLakeY, outWaterY) : (localLakeY ?? outWaterY);
      const inletYMax = Math.min(padY - (rPipe + minCover), plantY - 0.15);
      let inletYMin = (pitY ?? 0) + rPipe;
      if (effWaterY != null) inletYMin = Math.max(inletYMin, effWaterY + lakeFreeboard + rPipe + pipeDrop);

      let feasible = true;
      let skipReason = null;
      let inletY = inletYMin;
      let outletY = inletY - pipeDrop;
      let yOutfall = null;
      let coverM = padY - (inletY + rPipe);
      if (inletYMin > inletYMax) {
        feasible = false;
        const reqPad = effWaterY != null
          ? (effWaterY + lakeFreeboard + 2 * rPipe + minCover + pipeDrop)
          : ((pitY ?? 0) + 2 * rPipe + minCover);
        skipReason = effWaterY != null
          ? `Below water/cover limit — raise pad >= ${reqPad.toFixed(2)} m`
          : `Insufficient cover under pad — raise pad >= ${reqPad.toFixed(2)} m`;
      } else {
        const outletBottom = outletY - rPipe;
        const gOut = sampleLocalTerrainH(outWx, outWz);
        if (!cfg.drainOutfallPit) {
          if (gOut > outletBottom + 0.05) {
            feasible = false;
            skipReason = `Outlet (${outletBottom.toFixed(2)} m) below ground (${gOut.toFixed(2)} m)`;
          }
        } else {
          yOutfall = outletY - 0.80;
          if (effWaterY != null) yOutfall = Math.max(yOutfall, effWaterY + 0.05);
          if (yOutfall > outletBottom - 0.08) {
            feasible = false;
            skipReason = `Outfall pit blocked by water (${effWaterY.toFixed(2)} m)`;
          }
        }
      }

      drainRuns.push({
        direction: rs.direction,
        pitName: rs.pitName,
        material: cfg.drainMaterial || "concrete",
        inWx, inWz, outWx, outWz,
        nPieces,
        totalLenM: nPieces * pipeLenM,
        endDy,
        inletY, outletY, yOutfall, coverM,
        feasible, skipReason,
        outfallBox,
      });
    }
  }
  return { padBox, bayBox, dumpApronPt, pitBox, pits, localLakeY, padY, plantY, pitY, drainRuns };
}

function drawWpFeatureOverlays(feat, cfg, ghost) {
  if (!feat) return;
  ctx.save();
  const drawBox = (box, fill, stroke, dash, lw) => {
    const c = getPlanCorners(box).map(([gx, gz]) => gridToScreen(gx, gz));
    ctx.beginPath();
    ctx.moveTo(c[0][0], c[0][1]);
    for (let k = 1; k < 4; k++) ctx.lineTo(c[k][0], c[k][1]);
    ctx.closePath();
    if (fill) { ctx.fillStyle = fill; ctx.fill(); }
    ctx.strokeStyle = stroke;
    ctx.lineWidth = lw;
    ctx.setLineDash(dash || []);
    ctx.stroke();
    ctx.setLineDash([]);
    return c;
  };
  if (feat.bayBox) {
    const bc = drawBox(feat.bayBox, "rgba(204, 121, 167, 0.14)", "#cc79a7", [6, 3], 1.6);
    if (!ghost) {
      ctx.font = "bold 9px sans-serif";
      drawLabel(`BAY -${(cfg.hopperDropM ?? 3.0).toFixed(1)}m`, bc[0][0] + 4, bc[0][1] - 4, "#cc79a7");
      if (feat.dumpApronPt) {
        const [agx, agz] = worldToGrid(feat.dumpApronPt[0], feat.dumpApronPt[1]);
        const [asx, asy] = gridToScreen(agx, agz);
        drawLabel("DUMP APRON", asx - 28, asy, "#ffea00");
      }
    }
  }
  if (feat.pits?.length) {
    for (const p of feat.pits) {
      let labelPt;
      if (p.flarePoly && p.flarePoly.length >= 3) {
        const pts = p.flarePoly.map(([wx, wz]) => {
          const [gx, gz] = worldToGrid(wx, wz);
          return gridToScreen(gx, gz);
        });
        ctx.beginPath();
        ctx.moveTo(pts[0][0], pts[0][1]);
        for (let k = 1; k < pts.length; k++) ctx.lineTo(pts[k][0], pts[k][1]);
        ctx.closePath();
        ctx.fillStyle = "rgba(0, 114, 178, 0.34)";
        ctx.fill();
        ctx.strokeStyle = "#56b4e9";
        ctx.lineWidth = 1.8;
        ctx.stroke();
        labelPt = pts[0];
      } else {
        const pc = drawBox(p.box, "rgba(0, 114, 178, 0.34)", "#56b4e9", [], 1.8);
        labelPt = pc[0];
      }
      if (p.sumpWorld) {
        const [sgx, sgz] = worldToGrid(p.sumpWorld[0], p.sumpWorld[1]);
        const [ssx, ssy] = gridToScreen(sgx, sgz);
        const pxPerM = zoom / CELL;
        const rSumpPx = Math.max(3, (p.sumpRInner ?? 0.85) * pxPerM);
        const rPaintPx = Math.max(5, (p.sumpPaintR ?? 1.05) * pxPerM);
        ctx.beginPath();
        ctx.arc(ssx, ssy, rSumpPx, 0, Math.PI * 2);
        ctx.fillStyle = "rgba(0, 80, 150, 0.55)";
        ctx.fill();
        ctx.beginPath();
        ctx.arc(ssx, ssy, rPaintPx, 0, Math.PI * 2);
        ctx.strokeStyle = "#ff9f43";
        ctx.lineWidth = 1.6;
        ctx.setLineDash([4, 3]);
        ctx.stroke();
        ctx.setLineDash([]);
        if (!ghost && zoom >= 2.0) {
          ctx.font = "bold 8px sans-serif";
          drawLabel("PUMP SUMP", ssx + rPaintPx + 3, ssy + 3, "#ff9f43");
        }
      }
      if (!ghost) {
        ctx.font = "bold 9px sans-serif";
        drawLabel(p.label || "CATCH PIT", labelPt[0] + 4, labelPt[1] + 11, "#56b4e9");
      }
    }
  }
  if (feat.drainRuns?.length) {
    for (const dr of feat.drainRuns) {
      const isSteel = dr.material === "steel";
      const [igx, igz] = worldToGrid(dr.inWx, dr.inWz);
      const [ogx, ogz] = worldToGrid(dr.outWx, dr.outWz);
      const [isx, isy] = gridToScreen(igx, igz);
      const [osx, osy] = gridToScreen(ogx, ogz);
      if (!dr.feasible) {
        if (!ghost) {
          ctx.font = "bold 9px sans-serif";
          drawLabel("DRAIN SKIPPED", isx + 4, isy - 6, "#d55e00");
        }
        continue;
      }
      if (dr.outfallBox) {
        const oc = drawBox(dr.outfallBox, "rgba(0, 114, 178, 0.25)", "#56b4e9", [4, 3], 1.5);
        if (!ghost) {
          ctx.font = "bold 9px sans-serif";
          drawLabel("OUTFALL", oc[0][0] + 4, oc[0][1] - 4, "#56b4e9");
        }
      }
      ctx.strokeStyle = "rgba(11, 14, 18, 0.85)";
      ctx.lineWidth = 5.0;
      ctx.setLineDash([6, 4]);
      ctx.beginPath(); ctx.moveTo(isx, isy); ctx.lineTo(osx, osy); ctx.stroke();
      ctx.strokeStyle = isSteel ? "#56b4e9" : "#e2e8f0";
      ctx.lineWidth = 2.6;
      ctx.setLineDash([6, 4]);
      ctx.beginPath(); ctx.moveTo(isx, isy); ctx.lineTo(osx, osy); ctx.stroke();
      ctx.setLineDash([]);
      if (!ghost) {
        for (let k = 1; k < dr.nPieces; k++) {
          const t = k / dr.nPieces;
          ctx.beginPath();
          ctx.arc(isx + (osx - isx) * t, isy + (osy - isy) * t, 1.8, 0, Math.PI * 2);
          ctx.fillStyle = "#0b0e12"; ctx.fill();
        }
        ctx.font = "bold 9px sans-serif";
        const mx = 0.5 * (isx + osx), my = 0.5 * (isy + osy);
        drawLabel(`${dr.nPieces}× ${isSteel ? "Steel" : "Concrete"} (buried)`, mx + 5, my - 6, isSteel ? "#56b4e9" : "#e2e8f0");
      }
    }
  }
  ctx.restore();
}

function getWpDraftRotateHandleScreen() {
  if (!wpDraft) return [0, 0];
  const cfg = getWpAddConfig();
  const yaw = wpDraft.yaw || 0;
  const fwdM = cfg.entityType === "trommel" ? 4.75 : (isTw2xWashPlant(cfg.entityType, cfg.plantKind) ? (cfg.deployed ? 12.0 : 8.5) : (cfg.deployed ? 6.6 : 5.75));
  const [fx, fz] = worldToGrid(wpDraft.x + Math.sin(yaw) * fwdM, wpDraft.z + Math.cos(yaw) * fwdM);
  const [mx, my] = gridToScreen(fx, fz);
  return [mx + Math.sin(yaw) * 24, my + Math.cos(yaw) * 24];
}

function getWpPadEdgeHandlesScreen(padBox) {
  const pts = [
    { side: "front", lx: 0, lz: padBox.hh },
    { side: "rear", lx: 0, lz: -padBox.hh },
    { side: "left", lx: -padBox.hw, lz: 0 },
    { side: "right", lx: padBox.hw, lz: 0 },
  ];
  return pts.map(p => {
    const [gx, gz] = planLocalToGrid(p.lx, p.lz, padBox);
    const [sx, sy] = gridToScreen(gx, gz);
    return { side: p.side, sx, sy };
  });
}

function hitTestWpDraft(clientX, clientY) {
  if (!wpDraft) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  const [rx, ry] = getWpDraftRotateHandleScreen();
  if (Math.hypot(px - rx, py - ry) <= 11) return "rotate";
  const cfg = getWpAddConfig();
  const padBox = computeWpPadBox(
    wpDraft.x, wpDraft.z, wpDraft.yaw,
    cfg.deployed || cfg.padUseDeployed,
    cfg.padFront, cfg.padRear, cfg.padLeft, cfg.padRight,
    cfg.entityType, cfg
  );
  if (cfg.fixGround) {
    for (const h of getWpPadEdgeHandlesScreen(padBox)) {
      if (Math.hypot(px - h.sx, py - h.sy) <= 10) return h.side;
    }
  }
  const [gx, gz] = screenToGrid(clientX, clientY);
  if (cfg.fixGround) {
    const [lx, lz] = planGridToLocal(gx, gz, padBox);
    if (Math.abs(lx) <= padBox.hw + 0.5 && Math.abs(lz) <= padBox.hh + 0.5) return "move";
  }
  if (cfg.entityType === "trommel") {
    return pointInOrientedBox(gx, gz, { x: wpDraft.x, z: wpDraft.z, yaw: wpDraft.yaw, width_m: 2.8, length_m: 9.5 }, 0.8) ? "move" : null;
  }
  return pointInWashPlant(gx, gz, { x: wpDraft.x, z: wpDraft.z, yaw: wpDraft.yaw, width_m: 4.2, length_m: 11.5, setup_progress: cfg.deployed ? 1 : 0 }, 0.8) ? "move" : null;
}

function setWpPadPreset(valM) {
  ["wp-pad-front", "wp-pad-rear", "wp-pad-left", "wp-pad-right"].forEach(id => {
    const el = document.getElementById(id);
    if (el) el.value = String(valM);
  });
  updateWashPlantAddPreview();
}

function syncWpDraftInputs() {
  if (!wpDraft) return;
  const deg = Math.round(normalizeAngleDeg(wpDraft.yaw * 180 / Math.PI) * 10) / 10;
  const map = {
    "wp-add-x": wpDraft.x.toFixed(1),
    "wp-add-z": wpDraft.z.toFixed(1),
    "wp-add-yaw": deg,
    "wp-add-yaw-slider": Math.round(deg),
  };
  for (const [id, val] of Object.entries(map)) {
    const el = document.getElementById(id);
    if (el && document.activeElement !== el) el.value = val;
  }
}

function onWpDraftInput() {
  const x = parseFloat(document.getElementById("wp-add-x")?.value);
  const z = parseFloat(document.getElementById("wp-add-z")?.value);
  const deg = parseFloat(document.getElementById("wp-add-yaw")?.value || "0");
  if (!Number.isFinite(x) || !Number.isFinite(z)) return;
  wpDraft = {
    x: Math.max(-HALF, Math.min(HALF, x)),
    z: Math.max(-HALF, Math.min(HALF, z)),
    yaw: normalizeAngleDeg(Number.isFinite(deg) ? deg : 0) * Math.PI / 180,
  };
  const sl = document.getElementById("wp-add-yaw-slider");
  if (sl && document.activeElement !== sl) sl.value = String(Math.round(normalizeAngleDeg(deg)));
  updateWashPlantAddPreview();
}

function setWpDraftYawDeg(deg) {
  if (!wpDraft || !Number.isFinite(deg)) return;
  wpDraft.yaw = normalizeAngleDeg(deg) * Math.PI / 180;
  syncWpDraftInputs();
  updateWashPlantAddPreview();
}

function nudgeWpDraftYaw(deltaDeg) {
  if (!wpDraft) return;
  setWpDraftYawDeg((wpDraft.yaw * 180 / Math.PI) + deltaDeg);
}

function clearWashPlantDraft() {
  wpDraft = null;
  wpDraftDrag = null;
  const st = document.getElementById("wp-add-status");
  if (st) st.textContent = "";
  updateWashPlantAddPreview();
  if (mode !== "wash_plant") {
    const card = document.getElementById("wp-add-card");
    if (card) card.style.display = "none";
  }
}

function updateWashPlantAddPreview() {
  const card = document.getElementById("wp-add-card");
  if (card && (mode === "wash_plant" || wpDraft)) card.style.display = "block";
  const cfg = getWpAddConfig();
  const padCtrl = document.getElementById("wp-pad-controls");
  if (padCtrl) padCtrl.style.display = cfg.fixGround ? "flex" : "none";
  const customRow = document.getElementById("wp-pad-custom-row");
  if (customRow) customRow.style.display = (cfg.fixGround && cfg.padHeightMode === "custom") ? "grid" : "none";
  const hopCtrl = document.getElementById("wp-hopper-controls");
  if (hopCtrl) hopCtrl.style.display = (cfg.fixGround && cfg.hopperGroundLevel) ? "flex" : "none";
  const pitCtrl = document.getElementById("wp-pit-controls");
  if (pitCtrl) pitCtrl.style.display = (cfg.fixGround && cfg.waterPit) ? "flex" : "none";
  const drainCtrl = document.getElementById("wp-drain-controls");
  if (drainCtrl) drainCtrl.style.display = (cfg.fixGround && cfg.waterPit && cfg.drainPipes) ? "flex" : "none";
  const outfallSizeRow = document.getElementById("wp-drain-outfall-size-row");
  if (outfallSizeRow) outfallSizeRow.style.display = (cfg.fixGround && cfg.waterPit && cfg.drainPipes && cfg.drainOutfallPit) ? "grid" : "none";

  const sumEl = document.getElementById("wp-add-summary");
  const btn = document.getElementById("btn-add-wp");
  const qBtn = document.getElementById("btn-queue-wp");
  if (!wpDraft) {
    if (sumEl) sumEl.textContent = "Click on the map to place a wash plant and adjustable pad.";
    if (btn) btn.disabled = true;
    if (qBtn) qBtn.disabled = true;
    drawOverlay();
    return;
  }
  syncWpDraftInputs();
  const feat = computeWpFeatures(wpDraft.x, wpDraft.z, wpDraft.yaw, cfg);
  const padBox = feat.padBox;
  let targetY = sampleLocalTerrainH(wpDraft.x, wpDraft.z);
  let estCut = 0, estFill = 0;
  if (cfg.fixGround && curH) {
    const ca = Math.cos(padBox.angle), sa = Math.sin(padBox.angle);
    const extX = Math.abs(padBox.hw * ca) + Math.abs(padBox.hh * sa);
    const extZ = Math.abs(padBox.hw * sa) + Math.abs(padBox.hh * ca);
    const gx0 = Math.max(0, Math.floor(padBox.cx - extX));
    const gx1 = Math.min(W - 1, Math.ceil(padBox.cx + extX));
    const gz0 = Math.max(0, Math.floor(padBox.cz - extZ));
    const gz1 = Math.min(W - 1, Math.ceil(padBox.cz + extZ));
    const hs = [];
    for (let gz = gz0; gz <= gz1; gz++) {
      for (let gx = gx0; gx <= gx1; gx++) {
        const dx = gx - padBox.cx, dz = gz - padBox.cz;
        const lx = dx * ca + dz * sa, lz = -dx * sa + dz * ca;
        if (Math.abs(lx) <= padBox.hw + 1e-6 && Math.abs(lz) <= padBox.hh + 1e-6) {
          hs.push(curH[gz * W + gx] * 0.01);
        }
      }
    }
    if (hs.length) {
      if (cfg.padHeightMode === "level_high") targetY = Math.max(...hs);
      else if (cfg.padHeightMode === "level_avg") targetY = hs.reduce((a, b) => a + b, 0) / hs.length;
      else if (cfg.padHeightMode === "custom" && Number.isFinite(cfg.targetHeightM)) targetY = cfg.targetHeightM;
      for (const h of hs) {
        const dh = targetY - h;
        if (dh > 0) estFill += dh * CELL * CELL;
        else estCut += (-dh) * CELL * CELL;
      }
    }
  }
  const plantY = feat.plantY ?? ((cfg.fixGround && cfg.hopperGroundLevel) ? (targetY - cfg.hopperDropM) : targetY);
  const pitY = feat.pitY ?? ((cfg.fixGround && cfg.waterPit) ? (plantY - cfg.pitDepthM) : null);
  let extraHtml = "";
  if (cfg.fixGround && feat.localLakeY != null) {
    extraHtml += `<div class="kv"><span class="k">Local Lake Level</span><span class="v">${feat.localLakeY.toFixed(2)} m</span></div>`;
  }
  if (cfg.fixGround && cfg.hopperGroundLevel) {
    extraHtml += `<div class="kv"><span class="k">Hopper Bay</span><span class="v">Plant ${plantY.toFixed(2)} m (drop ${cfg.hopperDropM.toFixed(1)} m)</span></div>`;
  }
  if (pitY != null) {
    const layTxt = cfg.pitLayout === "split" ? "2× Side Pools (L & R)" : "Connected U-Pool";
    extraHtml += `<div class="kv"><span class="k">Catch Pit</span><span class="v">${layTxt} · floor ${pitY.toFixed(2)} m</span></div>`;
    if (feat.drainRuns.length) {
      const okRuns = feat.drainRuns.filter(d => d.feasible);
      const badRuns = feat.drainRuns.filter(d => !d.feasible);
      const matLbl = cfg.drainMaterial === "steel" ? "Steel" : "Concrete";
      if (okRuns.length) {
        const totalP = okRuns.reduce((a, d) => a + d.nPieces, 0);
        const minCov = Math.min(...okRuns.map(d => d.coverM));
        const outTxt = (cfg.drainOutfallPit && okRuns[0].yOutfall != null) ? ` · outfall ${okRuns[0].yOutfall.toFixed(2)} m` : "";
        extraHtml += `<div class="kv"><span class="k">Buried Drains</span><span class="v">${totalP}× ${matLbl} (cover ${minCov.toFixed(2)} m${outTxt})</span></div>`;
      }
      if (badRuns.length) {
        extraHtml += `<div class="kv"><span class="k" style="color:var(--vermilion)">Drains Skipped</span><span class="v" style="color:var(--vermilion)">${escHtml(badRuns[0].skipReason)}</span></div>`;
      }
    }
  }
  const deg = Math.round(normalizeAngleDeg(wpDraft.yaw * 180 / Math.PI));
  if (sumEl) {
    sumEl.innerHTML =
      `<div class="kv"><span class="k">Center / Yaw</span><span class="v">X ${wpDraft.x.toFixed(1)}, Z ${wpDraft.z.toFixed(1)} @ ${deg}°</span></div>` +
      (cfg.fixGround
        ? `<div class="kv"><span class="k">Flat Pad Size</span><span class="v">${padBox.widthM.toFixed(1)} × ${padBox.lengthM.toFixed(1)} m (+${cfg.edgeBlendM.toFixed(1)} m skirt)</span></div>` +
          `<div class="kv"><span class="k">Pad Elevation</span><span class="v">${targetY.toFixed(2)} m</span></div>` +
          extraHtml +
          `<div class="kv"><span class="k">Est. Pad Cut / Fill</span><span class="v">${Math.round(estCut).toLocaleString()} / ${Math.round(estFill).toLocaleString()} m³</span></div>`
        : `<div class="kv"><span class="k">Ground Mode</span><span class="v">No pad (ground Y ${targetY.toFixed(2)} m)</span></div>`);
  }
  if (btn) btn.disabled = !APP_CONFIG.server_mode;
  if (qBtn) qBtn.disabled = false;
  drawOverlay();
}

function collectWpAddPayload() {
  if (!wpDraft) return null;
  const cfg = getWpAddConfig();
  return {
    action: cfg.action,
    entity_type: cfg.entityType,
    plant_kind: cfg.plantKind,
    existing_raw_idx: cfg.existingRawIdx,
    existing_stable_id: cfg.existingStableId ? String(cfg.existingStableId) : null,
    x: Math.round(wpDraft.x * 100) / 100,
    z: Math.round(wpDraft.z * 100) / 100,
    yaw: Math.round(wpDraft.yaw * 10000) / 10000,
    deployed: cfg.deployed,
    fix_ground: cfg.fixGround,
    pad_use_deployed_footprint: cfg.padUseDeployed,
    pad_front_m: cfg.padFront,
    pad_rear_m: cfg.padRear,
    pad_left_m: cfg.padLeft,
    pad_right_m: cfg.padRight,
    edge_blend_m: cfg.edgeBlendM,
    pad_height_mode: cfg.padHeightMode,
    target_height_m: cfg.padHeightMode === "custom" ? cfg.targetHeightM : null,
    material_id: cfg.materialId,
    firm_pad: cfg.firmPad,
    dry_around_pad: cfg.dryAroundPad,
    clear_buried_layers: cfg.clearBuried,
    hopper_ground_level: cfg.hopperGroundLevel,
    hopper_drop_m: cfg.hopperDropM,
    water_pit: cfg.waterPit,
    pit_layout: cfg.pitLayout,
    pit_depth_m: cfg.pitDepthM,
    pit_width_m: cfg.pitWidthM,
    pit_length_m: cfg.pitLengthM,
    drain_pipes: cfg.waterPit && cfg.drainPipes,
    drain_pipe_material: cfg.drainMaterial,
    drain_direction: cfg.drainDirection,
    drain_length_m: cfg.drainLengthM,
    drain_slope_pct: cfg.drainSlopePct,
    drain_outfall_pit: cfg.drainOutfallPit,
    drain_outfall_size_m: cfg.drainOutfallSizeM,
  };
}

function queueAddWashPlant() {
  const payload = collectWpAddPayload();
  if (!payload) return;
  const verb = payload.action === "relocate" ? "Move/Deploy" : "Spawn";
  const noun = payload.entity_type === "trommel" ? "Trommel" : "Wash Plant";
  const extras = [];
  if (payload.fix_ground) extras.push(`pad F${payload.pad_front_m}/R${payload.pad_rear_m}/L${payload.pad_left_m}/Rt${payload.pad_right_m} m`);
  if (payload.fix_ground && payload.hopper_ground_level) extras.push(`bay -${payload.hopper_drop_m} m`);
  if (payload.fix_ground && payload.water_pit) extras.push(`pit ${payload.pit_width_m}×${payload.pit_length_m}×${payload.pit_depth_m} m`);
  if (payload.fix_ground && payload.water_pit && payload.drain_pipes) extras.push(`${payload.drain_pipe_material} drain (${payload.drain_direction})`);
  const padNote = extras.length ? ` + ${extras.join(", ")}` : "";
  queueOperation("add_wash_plant", `${verb} ${noun}`, `${verb} ${noun} @ (${payload.x.toFixed(1)}, ${payload.z.toFixed(1)})${padNote}`, payload);
  const st = document.getElementById("wp-add-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued ${verb.toLowerCase()} ${noun.toLowerCase()}.`; }
}

async function addWashPlantInSave() {
  const payload = collectWpAddPayload();
  if (!payload) return;
  const statusEl = document.getElementById("wp-add-status");
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to deploy wash plants."; }
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const isReloc = payload.action === "relocate";
  const noun = payload.entity_type === "trommel" ? "mobile trommel" : "wash plant";
  const parts = [];
  if (payload.fix_ground) parts.push(`leveled pad (skirt ${payload.edge_blend_m} m)`);
  if (payload.fix_ground && payload.hopper_ground_level) parts.push(`ground-level hopper bay (-${payload.hopper_drop_m} m)`);
  if (payload.fix_ground && payload.water_pit) parts.push(`water catch pit (${payload.pit_depth_m} m deep)`);
  if (payload.fix_ground && payload.water_pit && payload.drain_pipes) parts.push(`buried ${payload.drain_pipe_material} drain (${payload.drain_direction})`);
  const desc = parts.length
    ? `${isReloc ? "relocate & deploy" : "add new"} ${noun} + ${parts.join(" + ")}`
    : `${isReloc ? "relocate & deploy" : "add new"} ${noun} (no ground edit)`;
  if (!window.confirm(`${desc.charAt(0).toUpperCase() + desc.slice(1)} in ${targetSlot}? A backup will run first.`)) return;
  const btn = document.getElementById("btn-add-wp");
  if (btn) btn.disabled = true;
  showSaveBanner("saving", `Backing up & applying ${noun} to ${targetSlot}...`);
  try {
    const res = await fetch("/api/add-wash-plant", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...payload, slot: targetSlot }),
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (data.meta && data.blob_b64) await loadGridPayload(data.meta, data.blob_b64, true);
    syncCommitIndicators(data.commit_seq);
    const padInfo = data.edited_cells ? `, ${data.edited_cells} cells (pad ${data.pad_height_m} m` + (data.pit_floor_m != null ? `, pit ${data.pit_floor_m} m` : "") + (data.sump_floor_m != null ? `, sump ${data.sump_floor_m} m` : "") + `)` : "";
    const markInfo = data.added_marking_count ? `, +${data.added_marking_count} spray ring mark(s)` : "";
    const dryInfo = data.drained_water_cells ? `, dried ${data.drained_water_cells} water cell(s)` : "";
    const pipeInfo = data.added_pipe_count ? `, +${data.added_pipe_count} buried ${payload.drain_pipe_material} pipe(s)` : "";
    const skipInfo = (data.skipped_drains && data.skipped_drains.length) ? ` · ${data.skipped_drains.length} drain(s) skipped (${data.skipped_drains[0].reason})` : "";
    const verbDone = isReloc ? "Moved & deployed" : "Added";
    const lblDone = payload.entity_type === "trommel" ? "Mobile Trommel" : "Wash Plant";
    const msg = `Backup OK · ${verbDone} ${lblDone} #${(data.wash_plant_idx ?? 0) + 1}${padInfo}${markInfo}${dryInfo}${pipeInfo}${skipInfo}${commitTag(data.commit_seq)}`;
    if (statusEl) { statusEl.style.color = "var(--ok)"; statusEl.textContent = `✓ ${msg}`; }
    showSaveBanner("done", msg);
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ ${err.message}`; }
    showSaveBanner("error", `Wash plant update failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = !(wpDraft && APP_CONFIG.server_mode);
  }
}

// --- Edit Queue Helpers ---
function scrollToQueueCard() {
  if (typeof activeTab !== "undefined" && activeTab !== "map") switchTab("map");
  const card = document.getElementById("queue-card");
  if (card) card.scrollIntoView({ behavior: "smooth", block: "nearest" });
}

function upsertEntityQueueOp(entityKey, label, summary, payload) {
  const existing = editQueue.find(q => q.type === "entity_move" && q.entityKey === entityKey);
  if (existing) {
    existing.label = label;
    existing.summary = summary;
    existing.payload = payload;
  } else {
    editQueue.push({ id: nextQueueOpId++, type: "entity_move", entityKey, label, summary, payload });
  }
  renderEditQueue();
}

function queueOperation(type, label, summary, payload) {
  editQueue.push({ id: nextQueueOpId++, type, label, summary, payload });
  renderEditQueue();
  drawOverlay();
}

function removeQueuedOp(opId) {
  const idx = editQueue.findIndex(q => q.id === opId);
  if (idx < 0) return;
  const [removed] = editQueue.splice(idx, 1);
  if (removed.type === "entity_move" && removed.entityKey) {
    restoreEntityVisualFromOriginals(removed.entityKey);
  }
  renderEditQueue();
  if (pin) inspectPoint(pin[0], pin[1]);
  else drawOverlay();
}

function clearEditQueue(skipConfirm = false) {
  if (!editQueue.length) return;
  if (!skipConfirm && !window.confirm(`Discard ${editQueue.length} queued edit(s)?`)) return;
  for (const key of Array.from(entityOriginals.keys())) {
    restoreEntityVisualFromOriginals(key);
  }
  editQueue = [];
  renderEditQueue();
  if (pin) inspectPoint(pin[0], pin[1]);
  else drawOverlay();
}

function renderEditQueue() {
  const n = editQueue.length;
  const card = document.getElementById("queue-card");
  const listEl = document.getElementById("queue-list");
  const cntEl = document.getElementById("queue-count");
  const btn = document.getElementById("btn-apply-queue");
  const pill = document.getElementById("top-queue-pill");
  const pillTxt = document.getElementById("top-queue-text");
  if (cntEl) cntEl.textContent = String(n);
  if (card) card.style.display = n > 0 ? "block" : "none";
  if (pill) pill.style.display = n > 0 ? "inline-flex" : "none";
  if (pillTxt) pillTxt.textContent = `Queued (${n})`;
  if (btn) {
    btn.textContent = `Apply All Queued (${n})`;
    btn.disabled = n === 0 || !APP_CONFIG.server_mode;
  }
  if (listEl) {
    listEl.innerHTML = editQueue.map((op, i) =>
      `<div class="queue-item">` +
        `<span class="queue-item-txt" title="${escHtml(op.summary)}"><span class="queue-item-idx">${i + 1}.</span>${escHtml(op.summary)}</span>` +
        `<button type="button" class="road-wp-del" onclick="removeQueuedOp(${op.id})" title="Remove">×</button>` +
      `</div>`
    ).join("");
  }
}

async function applyQueuedEdits() {
  if (!editQueue.length) return;
  const statusEl = document.getElementById("queue-status");
  if (!APP_CONFIG.server_mode) {
    if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = "Start via --serve to apply queued edits."; }
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const summaryLines = editQueue.map((op, i) => `${i + 1}. ${op.summary}`).join("\n");
  if (!window.confirm(`Apply ${editQueue.length} queued edit(s) to ${targetSlot} in one batch (1 backup + atomic save)?\n\n${summaryLines}`)) return;

  const btn = document.getElementById("btn-apply-queue");
  if (btn) btn.disabled = true;
  if (statusEl) { statusEl.style.color = "var(--muted)"; statusEl.textContent = "Running backup & applying batch..."; }
  showSaveBanner("saving", `Backing up & applying ${editQueue.length} queued edits to ${targetSlot}...`);
  try {
    const ops = editQueue.map(op => ({ type: op.type, payload: op.payload }));
    const res = await fetch("/api/apply-batch", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot: targetSlot, operations: ops })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    entityOriginals.clear();
    const appliedN = editQueue.length;
    editQueue = [];
    editorLoaded = false;
    if (data.meta && data.blob_b64) {
      await loadGridPayload(data.meta, data.blob_b64, true);
    }
    syncCommitIndicators(data.commit_seq);
    renderEditQueue();
    const missedPipeDeletes = (data.results || []).filter(r => r.type === "delete_pipes" && !r.deleted_count).length;
    if (missedPipeDeletes > 0) {
      const warnMsg = `Backup OK · Applied batch${commitTag(data.commit_seq)}, but ${missedPipeDeletes} pipe delete(s) matched 0 pipes — reload the map and retry.`;
      if (statusEl) { statusEl.style.color = "var(--orange)"; statusEl.textContent = `⚠ ${warnMsg}`; }
      showSaveBanner("error", warnMsg);
    } else {
      const okMsg = `Backup OK · Applied ${appliedN} queued edit(s) to ${data.target_name || targetSlot}${commitTag(data.commit_seq)}`;
      if (statusEl) { statusEl.style.color = "var(--ok)"; statusEl.textContent = `✓ ${okMsg}`; }
      showSaveBanner("done", okMsg);
    }
  } catch (err) {
    if (statusEl) { statusEl.style.color = "var(--vermilion)"; statusEl.textContent = `✕ Batch failed: ${err.message}`; }
    showSaveBanner("error", `Batch apply failed: ${err.message}`);
    renderEditQueue();
  }
}

function renderSelectedEntityCard() {
  if (!selectedEntity) return "";
  const obj = getSelectedEntityObj(selectedEntity);
  if (!obj) return "";
  const kind = selectedEntity.kind;
  const angDegNum = Math.round(normalizeAngleDeg(((obj.yaw ?? obj.heading ?? 0) * 180) / Math.PI) * 10) / 10;
  const angDeg = angDegNum.toFixed(0);
  const wVal = Number(obj.width_m ?? (kind === "vehicle" ? 3.0 : 2.0)).toFixed(1);
  const lVal = Number(obj.length_m ?? (kind === "vehicle" ? 7.5 : 2.0)).toFixed(1);
  const yVal = Number(obj.y ?? 0).toFixed(1);

  let title = "Selected Item";
  let badgeHtml = "";
  const cardRows = [];
  let extraBtn = "";

  if (kind === "vehicle") {
    title = "Selected Machine";
    if (obj.active) badgeHtml = `<span style="font-size:10px;color:#ffea00;font-weight:700">ACTIVE</span>`;
    cardRows.push(["Name", escHtml(obj.name)]);
    cardRows.push(["Model", escHtml(obj.model || "—")]);
    cardRows.push(["Width × Length", `${wVal} × ${lVal} m`]);
    cardRows.push(["Heading", `${angDeg}°`]);
    cardRows.push(["Fuel", `${obj.fuel ?? 0}%`]);
    cardRows.push(["Payload", `${Number(obj.payload_m3 ?? 0).toFixed(2)} m³`]);
    const inRoad = roadSelectedVehicles.has(selectedEntity.idx);
    extraBtn = `<button type="button" style="flex:1;padding:4px 6px;font-size:10px" onclick="toggleVehicleInRoadBuilder(${selectedEntity.idx})">${inRoad ? "Remove from Road Builder" : "Add to Road Builder"}</button>`;
  } else if (kind === "wash_plant") {
    title = "Selected Wash Plant";
    badgeHtml = `<span style="font-size:10px;color:${obj.powered ? "#8ff0b4" : "#cbd5e1"};font-weight:700">${obj.powered ? "POWERED" : "OFF"}</span>`;
    const depProg = getWashPlantDeployProgress(obj);
    const depTxt = depProg > 0.05 ? `Deployed (${Math.round(depProg * 100)}%)` : "Transport (Folded)";
    const footprintTxt = depProg > 0.05 ? `6.4 × 20.4 m (deployed)` : `${wVal} × ${lVal} m`;
    cardRows.push(["Name", escHtml(obj.name)]);
    cardRows.push(["Stable ID", obj.stable_id ? `#${obj.stable_id}` : "—"]);
    cardRows.push(["Mode", escHtml(obj.mode || "—")]);
    cardRows.push(["Deployment", depTxt]);
    cardRows.push(["Power", `${Number(obj.power_kw ?? 0).toFixed(1)} kW`]);
    cardRows.push(["Water", `${Number(obj.water ?? 0).toFixed(3)} m³/s`]);
    cardRows.push(["Recovered Gold", `${Number(obj.recovered_gold_g ?? 0).toLocaleString()} g`]);
    cardRows.push(["Washed / Stacked", `${Number(obj.washed_m3 ?? 0).toFixed(1)} / ${Number(obj.stacked_m3 ?? 0).toFixed(1)} m³`]);
    cardRows.push(["Footprint", footprintTxt]);
    cardRows.push(["Yaw", `${angDeg}°`]);
    extraBtn = `<button type="button" style="flex:1;padding:4px 6px;font-size:10px" onclick="openWashPlantPadForSelected()">Deploy / Build Pad →</button>`;
  } else if (kind === "water_pump") {
    title = "Selected Water Pump";
    badgeHtml = `<span style="font-size:10px;color:${obj.switch_on ? "#8ff0b4" : "#cbd5e1"};font-weight:700">${obj.switch_on ? "ON" : "OFF"}</span>`;
    cardRows.push(["Name", `Water Pump #${obj.stable_id}`]);
    cardRows.push(["Kind", escHtml(obj.kind || "pump")]);
    cardRows.push(["Status", escHtml(obj.status || "—")]);
    cardRows.push(["Flow", `${Number(obj.flow_m3s ?? 0).toFixed(3)} m³/s`]);
    cardRows.push(["Transferred", `${Number(obj.transferred_m3 ?? 0).toFixed(1)} m³`]);
    cardRows.push(["Width × Length", `${wVal} × ${lVal} m`]);
    cardRows.push(["Yaw", `${angDeg}°`]);
  } else if (kind === "water_source") {
    const isEnabled = Boolean(obj.enabled);
    const isOcean = obj.source_kind === "ocean";
    title = "Selected Water Source";
    badgeHtml = `<span style="font-size:10px;color:${isEnabled ? "#56b4e9" : "#94a3b8"};font-weight:700">${isEnabled ? "ACTIVE" : "DISABLED"}</span>`;
    cardRows.push(["Name", escHtml(obj.name || "Water Source")]);
    cardRows.push(["Type", isOcean ? "Ocean Edge" : "Inland Spring / River"]);
    cardRows.push(["Flow Rate", `${Number(obj.flow_m3s ?? 0).toFixed(3)} m³/s`]);
    cardRows.push(["Radius", `${Number(obj.radius_m ?? 0).toFixed(2)} m`]);
    cardRows.push(["Max Surface", `${Number(obj.max_surface_m ?? 0).toFixed(2)} m`]);
  } else if (kind === "pipe") {
    const isSteel = String(obj.material || "").toLowerCase() === "steel";
    title = "Selected Pipe";
    badgeHtml = `<span style="font-size:10px;color:${isSteel ? "#56b4e9" : "#e2e8f0"};font-weight:700">${isSteel ? "STEEL" : "CONCRETE"}</span>`;
    cardRows.push(["Name", escHtml(obj.name || "Pipe")]);
    cardRows.push(["Material", isSteel ? "Steel" : "Concrete"]);
    cardRows.push(["Stable ID", obj.stable_id ? `#${obj.stable_id}` : "—"]);
    cardRows.push(["Length", `${Number(obj.length_m ?? 2.4).toFixed(1)} m`]);
    cardRows.push(["Elevation Y", `${yVal} m`]);
    cardRows.push(["Pitch", `${((Number(obj.pitch ?? 0) * 180) / Math.PI).toFixed(1)}°`]);
    cardRows.push(["Connected Joints", String(obj.joints_connected ?? 0)]);
    cardRows.push(["Yaw", `${angDeg}°`]);
  } else if (kind === "structure") {
    const stStyle = STRUCT_STYLE[obj.category];
    title = `Selected ${stStyle ? stStyle.label : "Structure"}`;
    cardRows.push(["Name", escHtml(obj.name)]);
    cardRows.push(["Kind", escHtml(obj.kind || "—")]);
    cardRows.push(["Stable ID", obj.stable_id ? `#${obj.stable_id}` : "—"]);
    cardRows.push(["Width × Length", `${wVal} × ${lVal} m`]);
    cardRows.push(["Yaw", `${angDeg}°`]);
    for (const pair of (obj.info || [])) {
      if (Array.isArray(pair) && pair.length >= 2) {
        cardRows.push([escHtml(pair[0]), escHtml(pair[1])]);
      }
    }
    if (obj.move_type === "trommel") {
      extraBtn = `<button type="button" style="flex:1;padding:4px 6px;font-size:10px" onclick="openWashPlantPadForSelected()">Deploy / Build Pad →</button>`;
    }
  }

  if (kind === "water_source") {
    cardRows.push(["Coordinates", `X ${Number(obj.x).toFixed(1)}, Z ${Number(obj.z).toFixed(1)}`]);
  } else {
    cardRows.push(["Coordinates", `X ${Number(obj.x).toFixed(1)}, Y ${yVal}, Z ${Number(obj.z).toFixed(1)}`]);
  }

  let wsAlertHtml = "";
  if (kind === "wash_plant" || kind === "structure" || kind === "vehicle") {
    const overlaps = findOverlappingWaterSources(obj);
    if (overlaps.length > 0) {
      const closest = overlaps[0];
      wsAlertHtml =
        `<div style="margin-top:6px;padding:6px 7px;background:rgba(213,94,0,0.16);border:1px solid rgba(230,159,0,0.65);border-radius:5px">` +
          `<div style="font-size:10px;font-weight:700;color:#fbbf24;margin-bottom:4px">⚠ ${overlaps.length} active water source(s) near/under this item</div>` +
          `<div style="font-size:10px;color:#e2e8f0;margin-bottom:5px">Closest: ${escHtml(closest.ws.name)} (${closest.dist.toFixed(1)} m away, ${Number(closest.ws.flow_m3s).toFixed(2)} m³/s)</div>` +
          `<div style="display:flex;gap:5px">` +
            `<button type="button" style="flex:1;padding:3px 6px;font-size:10px" onclick="selectWaterSourceByIdx(${closest.idx})">Select Source</button>` +
            `<button id="btn-ws-disable-overlap" type="button" class="danger-btn" style="flex:1;padding:3px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="disableOverlappingWaterSourcesNow()">Disable Overlapping (${overlaps.length})</button>` +
          `</div>` +
        `</div>`;
    }
  }

  let moveHtml = "";
  if (kind === "water_source") {
    const isEnabled = Boolean(obj.enabled);
    const toggleAction = isEnabled ? "disable" : "enable";
    const toggleLabel = isEnabled ? "Disable Source Now" : "Enable Source Now";
    const defaultFlow = Number(isEnabled ? obj.flow_m3s : (obj.default_flow_m3s || 0.8));
    moveHtml =
      `<div style="margin-top:6px;padding-top:6px;border-top:1px solid rgba(86,180,233,0.35)">` +
        `<div style="font-size:10px;color:#56b4e9;font-weight:700;margin-bottom:4px">WATER SOURCE CONTROLS</div>` +
        `<div class="move-grid">` +
          `<label class="move-dim"><span>Flow (m³/s)</span><input type="number" id="ws-edit-flow" step="0.1" min="0" value="${defaultFlow.toFixed(3)}" /></label>` +
          `<label class="move-dim"><span>Radius (m)</span><input type="number" id="ws-edit-radius" step="0.25" min="0.25" value="${Number(obj.radius_m ?? 2.25).toFixed(2)}" /></label>` +
        `</div>` +
        `<div class="move-grid" style="margin-top:4px">` +
          `<label class="move-dim" style="grid-column:1 / -1"><span>Max Surface (m)</span><input type="number" id="ws-edit-maxy" step="0.1" value="${Number(obj.max_surface_m ?? 0).toFixed(2)}" /></label>` +
        `</div>` +
        `<div class="action-pair" style="margin-top:6px">` +
          `<button type="button" class="queue-add-btn" style="padding:4px 6px;font-size:10px" onclick="queueEditWaterSource('update')">+ Queue</button>` +
          `<button id="btn-ws-update" type="button" class="export-btn" style="padding:4px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="applyEditWaterSourceNow('update')">Update Now</button>` +
        `</div>` +
        `<div class="action-pair" style="margin-top:5px">` +
          `<button type="button" class="queue-add-btn" style="padding:4px 6px;font-size:10px" onclick="queueEditWaterSource('${toggleAction}')">+ Queue</button>` +
          `<button id="btn-ws-toggle" type="button" class="${isEnabled ? "danger-btn" : "export-btn"}" style="padding:4px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="applyEditWaterSourceNow('${toggleAction}')">${toggleLabel}</button>` +
        `</div>` +
        `<div class="action-pair" style="margin-top:5px">` +
          `<button type="button" class="queue-add-btn" style="padding:4px 6px;font-size:10px" onclick="queueEditWaterSource('delete')">+ Queue</button>` +
          `<button id="btn-ws-delete" type="button" class="danger-btn" style="padding:4px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="applyEditWaterSourceNow('delete')">Delete Source Now</button>` +
        `</div>` +
        `<div style="font-size:10px;color:var(--muted);margin-top:5px">Disabling sets flow to 0 m³/s (reversible). Use Drain Water to clear any already-pooled water.</div>` +
        `<div class="export-meta" id="ws-edit-status" style="margin-top:3px"></div>` +
      `</div>`;
  } else if (isEntityMovable(kind, obj)) {
    const eKey = getEntityKey(kind, obj, selectedEntity.idx);
    const hasPending = entityOriginals.has(eKey);
    const isGoldRoom = obj.move_type === "gold_room";
    const isPipe = obj.move_type === "pipe";
    const qOp = editQueue.find(q => q.type === "entity_move" && q.entityKey === eKey);
    const moveIntChecked = qOp ? Boolean(qOp.payload?.move_interior ?? true) : true;
    const pipeAutoY = qOp ? Boolean(qOp.payload?.auto_ground_y ?? true) : true;
    const pipePitchDeg = Math.round(((Number(obj.pitch ?? 0) * 180) / Math.PI) * 10) / 10;
    const pipeMat = String(obj.material || "concrete").toLowerCase() === "steel" ? "steel" : "concrete";
    moveHtml =
      `<div style="margin-top:6px;padding-top:6px;border-top:1px solid rgba(255,234,0,0.25)">` +
        `<div style="display:flex;justify-content:space-between;align-items:center;font-size:10px;color:var(--accent);font-weight:700;margin-bottom:3px">` +
          `<span>MOVE &amp; TURN (DRAG ON MAP OR EDIT)</span>` +
          (hasPending ? `<span style="color:var(--cyan)">QUEUED</span>` : ``) +
        `</div>` +
        `<div class="move-grid">` +
          `<label class="move-dim"><span>X (m)</span><input type="number" id="ent-move-x" step="0.5" value="${Number(obj.x).toFixed(1)}" oninput="onSelectedEntityPoseInput()" /></label>` +
          `<label class="move-dim"><span>Z (m)</span><input type="number" id="ent-move-z" step="0.5" value="${Number(obj.z).toFixed(1)}" oninput="onSelectedEntityPoseInput()" /></label>` +
        `</div>` +
        (isPipe
          ? `<div class="move-grid" style="margin-top:4px">` +
              `<label class="move-dim"><span>Material</span><select id="ent-pipe-mat" onchange="onSelectedEntityPoseInput()" style="width:100%;background:var(--bg);color:var(--text);border:1px solid var(--border);border-radius:4px;padding:3px 4px;font-size:11px"><option value="concrete" ${pipeMat === "concrete" ? "selected" : ""}>Concrete</option><option value="steel" ${pipeMat === "steel" ? "selected" : ""}>Steel</option></select></label>` +
              `<label class="move-dim"><span>Pitch (°)</span><input type="number" id="ent-pipe-pitch" step="0.5" min="-45" max="45" value="${pipePitchDeg}" oninput="onSelectedEntityPoseInput()" /></label>` +
            `</div>` +
            `<div class="move-grid" style="margin-top:4px;align-items:end">` +
              `<label class="move-dim"><span>Y (m)</span><input type="number" id="ent-pipe-y" step="0.05" value="${Number(obj.y ?? 0).toFixed(2)}" ${pipeAutoY ? "disabled" : ""} oninput="onSelectedEntityPoseInput()" /></label>` +
              `<label style="display:flex;align-items:center;gap:5px;font-size:10px;color:var(--text);padding-bottom:4px;cursor:pointer"><input type="checkbox" id="ent-pipe-auto-y" ${pipeAutoY ? "checked" : ""} onchange="const el=document.getElementById('ent-pipe-y');if(el)el.disabled=this.checked;onSelectedEntityPoseInput();" /><span>Auto ground Y</span></label>` +
            `</div>`
          : ``) +
        `<div class="plan-angle-row" style="margin-top:5px">` +
          `<span>Turn</span>` +
          `<input type="range" id="ent-move-ang-slider" min="-180" max="180" step="1" value="${Math.round(angDegNum)}" oninput="setSelectedEntityAngleDeg(parseFloat(this.value))" />` +
          `<input type="number" id="ent-move-ang" min="-180" max="180" step="1" value="${angDegNum}" oninput="onSelectedEntityPoseInput()" style="width:54px" />` +
        `</div>` +
        `<div style="display:flex;gap:4px;margin-top:4px">` +
          `<button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeSelectedEntityAngle(-90)">-90°</button>` +
          `<button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeSelectedEntityAngle(90)">+90°</button>` +
          `<button type="button" style="flex:1;padding:2px 4px;font-size:10px" onclick="nudgeSelectedEntityAngle(180)">180°</button>` +
        `</div>` +
        (isGoldRoom
          ? `<label style="display:flex;align-items:center;gap:5px;font-size:10px;color:var(--text);margin-top:5px;cursor:pointer">` +
              `<input type="checkbox" id="ent-move-interior" ${moveIntChecked ? "checked" : ""} onchange="onSelectedEntityPoseInput()" />` +
              `<span>Co-move table &amp; gold pallet inside</span>` +
            `</label>`
          : ``) +
        `<div style="display:flex;gap:5px;margin-top:6px">` +
          `<button id="btn-apply-ent-move" type="button" class="export-btn" style="flex:1;padding:4px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="applyEntityMoveNow()">Apply Move Now</button>` +
          `<button type="button" style="padding:4px 7px;font-size:10px" ${hasPending ? "" : "disabled"} onclick="resetEntityPose('${escHtml(eKey)}')">Reset</button>` +
        `</div>` +
        (isPipe
          ? `<div class="action-pair" style="margin-top:5px">` +
              `<button type="button" class="queue-add-btn" style="padding:4px 6px;font-size:10px" onclick="queueDeleteSelectedPipe()">+ Queue</button>` +
              `<button id="btn-del-pipe" type="button" class="danger-btn" style="padding:4px 6px;font-size:10px" ${APP_CONFIG.server_mode ? "" : "disabled"} onclick="deleteSelectedPipeNow()">Delete Pipe Now</button>` +
            `</div>`
          : ``) +
        `<div class="export-meta" id="ent-move-status" style="margin-top:3px"></div>` +
      `</div>`;
  }

  return (
    `<div style="margin-bottom:8px;padding:7px 8px;background:rgba(255,234,0,0.08);border:1px solid rgba(255,234,0,0.45);border-radius:6px">` +
      `<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:4px">` +
        `<strong style="color:var(--accent);font-size:12px">${escHtml(title)}</strong>` +
        badgeHtml +
      `</div>` +
      cardRows.map(([k, v]) => `<div class="kv"><span class="k">${k}</span><span class="v">${v}</span></div>`).join("") +
      wsAlertHtml +
      moveHtml +
      `<div style="display:flex;gap:5px;margin-top:6px">` +
        extraBtn +
        `<button type="button" style="padding:4px 7px;font-size:10px" onclick="deselectEntity()">Deselect</button>` +
      `</div>` +
    `</div>`
  );
}

function inspectPoint(gx, gz) {
  pin = [gx, gz];
  const info = cellInfo(gx, gz);
  const gxInt = info.ix, gzInt = info.iz;
  const deltaStr = (info.delta >= 0 ? "+" : "") + info.delta.toFixed(2) + " m";
  const deltaColor = info.delta < -0.15 ? "var(--cyan)" : (info.delta > 0.15 ? "var(--orange)" : "var(--text)");

  const selectedEntityHtml = renderSelectedEntityCard();

  const rows = [
    ["Coordinates", `X ${info.wx.toFixed(0)}, Z ${info.wz.toFixed(0)}`],
    ["Current Elevation", `${info.ch.toFixed(2)} m`],
    ["Starting Elevation", `${info.bh.toFixed(2)} m`],
    ["Cut / Fill Delta", `<span style="color:${deltaColor}">${deltaStr}</span>`],
    ["Material Type", escHtml(formatMaterialName(info.mat))],
    ["Gold Grade", info.g > 0 ? `Grade ${info.g}` : "None"],
    ["Live Dig Depth", info.digDepth !== null ? `${info.digDepth.toFixed(2)} m` : (info.seamDugOut ? "Dug out" : "—")],
    ["Seam Thickness", info.remThk > 0.005 ? `${info.remThk.toFixed(2)} m` : (info.seamDugOut ? "0.00 m (dug out)" : "—")],
    ["Bottom of Gold", info.botDepth !== null ? `${info.botDepth.toFixed(2)} m` : "—"],
    ["Water Depth", info.wd > 0.01 ? `${info.wd.toFixed(2)} m` : "Dry"],
    ["Washed Tailings", info.tail > 0.01 ? `${info.tail.toFixed(2)} m` : "None"],
    ["Stockpile / Worked", (info.fl & 4) && (info.fl & 2) ? "Tailings + Stockpile" : ((info.fl & 4) ? "Washed Tailings" : ((info.fl & 2) ? "Stockpiled Paydirt" : ((info.fl & 1) ? "Machine-worked" : "Untouched")))]
  ];

  // Check if near a wash plant, borehole, vehicle, marker pole, pallet, pump, pipe, or hose
  const [wx, wz] = [info.wx, info.wz];
  let nearby = "";
  for (const wp of META.wash_plants) {
    if (Math.hypot(wp.x - wx, wp.z - wz) < 8) {
      nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:var(--vermilion)"><strong>${escHtml(wp.name)}</strong> · ${escHtml(wp.mode)} · ${wp.powered ? "Powered" : "Off"} · ${wp.water} m³/s · ${wp.recovered_gold_g.toLocaleString()} g</div>`;
    }
  }
  for (const b of META.bore_logs) {
    if (Math.hypot(b.x - wx, b.z - wz) < 6) {
      nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:var(--cyan)"><strong>Borehole #${b.id}</strong> · Depth ${b.depth} m · ${b.flag ? "Flagged" : "Unflagged"}</div>`;
      break;
    }
  }
  for (const v of META.vehicles) {
    if (Math.hypot(v.x - wx, v.z - wz) < 7) {
      const badge = v.active ? " · <strong>ACTIVE</strong>" : "";
      nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:var(--vermilion)"><strong>${escHtml(v.name)}</strong> (${escHtml(v.model)}) · Fuel ${v.fuel}%${badge}</div>`;
      break;
    }
  }
  let closestPole = null, closestDist = 3.5;
  for (const p of META.marker_poles) {
    const d = Math.hypot(p.x - wx, p.z - wz);
    if (d < closestDist) { closestDist = d; closestPole = { ...p, exported: false }; }
  }
  for (const p of exportedPoles) {
    const d = Math.hypot(p.x - wx, p.z - wz);
    if (d < closestDist) { closestDist = d; closestPole = { ...p, exported: true }; }
  }
  if (closestPole) {
    const col = closestPole.exported ? "var(--cyan)" : "#ffea00";
    const lbl = closestPole.exported ? "Exported Pole" : "Marker Pole";
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:${col}"><strong>${lbl} #${closestPole.stable_id}</strong> · X ${closestPole.x}, Y ${closestPole.y.toFixed(2)}, Z ${closestPole.z}</div>`;
  }
  let closestPallet = null, closestPalDist = 4.5;
  for (const p of (META.pallets || [])) {
    const d = Math.hypot(p.x - wx, p.z - wz);
    if (d < closestPalDist) { closestPalDist = d; closestPallet = p; }
  }
  if (closestPallet) {
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:#f5c2e0"><strong>${escHtml(closestPallet.label)}</strong> · ${escHtml(closestPallet.detail)} · X ${closestPallet.x}, Y ${closestPallet.y.toFixed(2)}, Z ${closestPallet.z}</div>`;
  }
  let closestPump = null, closestPumpDist = 6.0;
  for (const wpump of (META.water_pumps || [])) {
    const d = Math.hypot(wpump.x - wx, wpump.z - wz);
    if (d < closestPumpDist) { closestPumpDist = d; closestPump = wpump; }
  }
  if (closestPump) {
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:#38bdf8"><strong>Water Pump #${closestPump.stable_id}</strong> (${escHtml(closestPump.kind)}) · ${closestPump.switch_on ? "ON" : "OFF"} (${escHtml(closestPump.status || "—")}) · ${closestPump.flow_m3s} m³/s · ${closestPump.transferred_m3} m³</div>`;
  }
  let closestPipe = null, closestPipeDist = 4.0;
  for (const pc of (META.pipes || [])) {
    const d = Math.hypot(pc.x - wx, pc.z - wz);
    if (d < closestPipeDist) { closestPipeDist = d; closestPipe = pc; }
  }
  if (closestPipe) {
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:#cbd5e1"><strong>Pipe #${closestPipe.stable_id}</strong> (${escHtml(closestPipe.kind)}, ${escHtml(closestPipe.material)}) · ${closestPipe.length_m} m · ${closestPipe.joints_connected} joint(s) · Y ${closestPipe.y.toFixed(2)}</div>`;
  }
  let closestHose = null, closestHoseDist = 5.0;
  for (const h of (META.water_hoses || [])) {
    for (const pt of (h.points || [])) {
      const d = Math.hypot(pt[0] - wx, pt[1] - wz);
      if (d < closestHoseDist) { closestHoseDist = d; closestHose = h; }
    }
  }
  if (closestHose) {
    const hoseCol = closestHose.role === "input" ? "#38bdf8" : "#2dd4bf";
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:${hoseCol}"><strong>Water Hose #${closestHose.stable_id}</strong> (${escHtml(closestHose.role || "hose")}) · Pump #${closestHose.pump_id ?? "—"} · ${(closestHose.points || []).length} pts</div>`;
  }
  const closestStructByCat = {};
  for (const st of (META.structures || [])) {
    const d = (st.polygon && st.polygon.length >= 3 && pointInPolygonWorld(wx, wz, st.polygon, 2.0))
      ? 0
      : Math.hypot(st.x - wx, st.z - wz);
    if (d < 7.0) {
      const prev = closestStructByCat[st.category];
      if (!prev || d < prev.d) closestStructByCat[st.category] = { d, st };
    }
  }
  for (const cat of ["gold_room", "equipment", "brick", "building", "sheet_piling"]) {
    const hit = closestStructByCat[cat];
    if (!hit) continue;
    const st = hit.st;
    const stStyle = STRUCT_STYLE[cat];
    const infoTxt = (st.info || []).slice(0, 3).map(([k, v]) => `${escHtml(k)}: ${escHtml(v)}`).join(" · ");
    nearby += `<div style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border);color:${stStyle ? stStyle.labelColor : "#e2e8f0"}"><strong>${escHtml(st.name)}</strong> (${escHtml(st.kind)})${infoTxt ? " · " + infoTxt : ""}</div>`;
  }

  const soilSection = `<div id="inspector-soil" style="margin-top:6px;padding-top:6px;border-top:1px solid var(--border)">` +
    `<div style="font-size:10px;text-transform:uppercase;letter-spacing:0.6px;color:var(--muted);margin-bottom:4px">Soil State</div>` +
    (APP_CONFIG.server_mode
      ? `<div style="color:var(--muted);font-size:11px">Loading soil state...</div>`
      : `<div style="color:var(--muted);font-size:11px">Start via --serve to inspect live soil state.</div>`) +
    `</div>`;

  document.getElementById("inspector-body").innerHTML =
    selectedEntityHtml +
    rows.map(([k, v]) => `<div class="kv"><span class="k">${k}</span><span class="v">${v}</span></div>`).join("") + soilSection + nearby;
  drawOverlay();

  if (APP_CONFIG.server_mode) {
    const reqId = ++soilPointReqId;
    fetch(`/api/soil-point?gx=${gxInt}&gz=${gzInt}`)
      .then(res => res.json().then(d => ({ ok: res.ok, status: res.status, d })))
      .then(({ ok, status, d }) => {
        if (reqId !== soilPointReqId) return;
        const soilEl = document.getElementById("inspector-soil");
        if (!soilEl) return;
        if (!ok || !d || !d.ok) {
          soilEl.innerHTML = `<div style="font-size:10px;text-transform:uppercase;letter-spacing:0.6px;color:var(--muted);margin-bottom:4px">Soil State</div>` +
            `<div style="color:var(--vermilion);font-size:11px">Failed to load soil state: ${escHtml((d && d.error) || ("HTTP " + status))}</div>`;
          return;
        }
        renderPointSoil(soilEl, d);
      })
      .catch(err => {
        if (reqId !== soilPointReqId) return;
        const soilEl = document.getElementById("inspector-soil");
        if (!soilEl) return;
        soilEl.innerHTML = `<div style="font-size:10px;text-transform:uppercase;letter-spacing:0.6px;color:var(--muted);margin-bottom:4px">Soil State</div>` +
          `<div style="color:var(--vermilion);font-size:11px">Soil error: ${escHtml(err.message || String(err))}</div>`;
      });
  }
}

function plotSlice() {
  if (!sliceA || !sliceB) return;
  const planSliceChk = document.getElementById("plan-slice-enable");
  if (planSliceChk) planSliceChk.checked = false;
  sliceSource = "manual";
  const dist = Math.hypot(sliceB[0] - sliceA[0], sliceB[1] - sliceA[1]);
  const steps = Math.max(2, Math.round(dist));
  sliceSamples = [];
  sliceWaypoints = [];
  for (let s = 0; s <= steps; s++) {
    const t = s / steps;
    const gx = sliceA[0] + (sliceB[0] - sliceA[0]) * t;
    const gz = sliceA[1] + (sliceB[1] - sliceA[1]) * t;
    const info = cellInfo(gx, gz);
    info.dist = t * dist * CELL;
    sliceSamples.push(info);
  }
  const panel = document.getElementById("slice-panel");
  panel.classList.add("open");
  document.getElementById("slice-info").textContent =
    `(${sliceSamples[0].wx.toFixed(0)}, ${sliceSamples[0].wz.toFixed(0)}) → (${sliceSamples[steps].wx.toFixed(0)}, ${sliceSamples[steps].wz.toFixed(0)}) · ${(dist * CELL).toFixed(1)} m`;
  document.getElementById("slice-wrap").scrollLeft = 0;
  resizeCanvas();
  drawSliceChart(-1);
}

function computePlanSliceEndpoints(reg, axis, frac) {
  const f = Math.max(0.01, Math.min(0.99, frac));
  const clampPt = ([gx, gz]) => [Math.max(0, Math.min(W - 1, gx)), Math.max(0, Math.min(W - 1, gz))];
  if (reg.kind === "box") {
    const b = reg.box;
    const t = (f - 0.5) * 2;
    const c = Math.cos(b.angle), s = Math.sin(b.angle);
    const bcx = b.cx, bcz = b.cz, hw = b.hw + 1e-6, hh = b.hh + 1e-6;
    const insideFn = (x, z) => {
      const dx = x - bcx, dz = z - bcz;
      return Math.abs(dx * c + dz * s) <= hw && Math.abs(-dx * s + dz * c) <= hh;
    };
    if (axis === "u") {
      return {
        A: clampPt(planLocalToGrid(-b.hw, t * b.hh, b)),
        B: clampPt(planLocalToGrid(b.hw, t * b.hh, b)),
        sweepM: frac * b.hh * 2 * CELL,
        totalSweepM: b.hh * 2 * CELL,
        insideFn,
      };
    }
    return {
      A: clampPt(planLocalToGrid(t * b.hw, -b.hh, b)),
      B: clampPt(planLocalToGrid(t * b.hw, b.hh, b)),
      sweepM: frac * b.hw * 2 * CELL,
      totalSweepM: b.hw * 2 * CELL,
      insideFn,
    };
  }
  const poly = reg.polygon;
  const bb = polygonBBox(poly);
  const insideFn = (x, z) => pointInPolygonGrid(x, z, poly);
  const n = poly.length;
  if (axis === "u") {
    const zLine = bb.minZ + f * (bb.maxZ - bb.minZ);
    const xs = [];
    for (let i = 0; i < n; i++) {
      const pA = poly[i], pB = poly[(i + 1) % n];
      const dz = pB[1] - pA[1];
      if (Math.abs(dz) < 1e-9) continue;
      if ((pA[1] <= zLine && pB[1] > zLine) || (pB[1] <= zLine && pA[1] > zLine)) {
        const u = (zLine - pA[1]) / dz;
        xs.push(pA[0] + u * (pB[0] - pA[0]));
      }
    }
    let xMin = bb.minX, xMax = bb.maxX;
    if (xs.length >= 2) {
      xMin = Math.min(...xs);
      xMax = Math.max(...xs);
    }
    return {
      A: clampPt([xMin, zLine]),
      B: clampPt([xMax, zLine]),
      sweepM: frac * (bb.maxZ - bb.minZ) * CELL,
      totalSweepM: (bb.maxZ - bb.minZ) * CELL,
      insideFn,
    };
  }
  const xLine = bb.minX + f * (bb.maxX - bb.minX);
  const zs = [];
  for (let i = 0; i < n; i++) {
    const pA = poly[i], pB = poly[(i + 1) % n];
    const dx = pB[0] - pA[0];
    if (Math.abs(dx) < 1e-9) continue;
    if ((pA[0] <= xLine && pB[0] > xLine) || (pB[0] <= xLine && pA[0] > xLine)) {
      const u = (xLine - pA[0]) / dx;
      zs.push(pA[1] + u * (pB[1] - pA[1]));
    }
  }
  let zMin = bb.minZ, zMax = bb.maxZ;
  if (zs.length >= 2) {
    zMin = Math.min(...zs);
    zMax = Math.max(...zs);
  }
  return {
    A: clampPt([xLine, zMin]),
    B: clampPt([xLine, zMax]),
    sweepM: frac * (bb.maxX - bb.minX) * CELL,
    totalSweepM: (bb.maxX - bb.minX) * CELL,
    insideFn,
  };
}

function summarizeSliceGoldDepth(samples) {
  let minTop = Infinity, maxTop = -Infinity, maxBot = -Infinity, count = 0;
  for (const s of samples) {
    if (s.inPlan === false) continue;
    if (s.digDepth !== null && Number.isFinite(s.digDepth)) {
      count++;
      if (s.digDepth < minTop) minTop = s.digDepth;
      if (s.digDepth > maxTop) maxTop = s.digDepth;
      if (s.botDepth !== null && Number.isFinite(s.botDepth) && s.botDepth > maxBot) {
        maxBot = s.botDepth;
      }
    }
  }
  return count > 0 ? { count, minTop, maxTop, maxBot } : null;
}

function plotPlanSlice() {
  const enableEl = document.getElementById("plan-slice-enable");
  const axisEl = document.getElementById("plan-slice-axis");
  const posEl = document.getElementById("plan-slice-pos");
  const posLbl = document.getElementById("plan-slice-pos-lbl");
  const metaEl = document.getElementById("plan-slice-meta");
  const reg = getActivePlanRegion();
  const posPct = posEl ? (parseFloat(posEl.value) || 0) : 50;
  if (posLbl) posLbl.textContent = `${Math.round(posPct)}%`;
  if (!reg) {
    if (enableEl) { enableEl.checked = false; enableEl.disabled = true; }
    if (axisEl) axisEl.disabled = true;
    if (posEl) posEl.disabled = true;
    if (metaEl) metaEl.textContent = "Place a dig area to sweep a cross-section.";
    if (sliceSource === "plan") clearSlice();
    return;
  }
  if (enableEl) enableEl.disabled = false;
  if (axisEl) axisEl.disabled = false;
  if (posEl) posEl.disabled = false;
  if (!enableEl || !enableEl.checked) {
    if (metaEl) metaEl.textContent = "Check Live Slice or drag slider to plot depth across area.";
    if (sliceSource === "plan") clearSlice();
    return;
  }
  const axis = axisEl ? axisEl.value : "u";
  const ep = computePlanSliceEndpoints(reg, axis, posPct / 100);
  const dist = Math.hypot(ep.B[0] - ep.A[0], ep.B[1] - ep.A[1]);
  if (dist < 0.5) {
    if (metaEl) metaEl.textContent = `Pos ${ep.sweepM.toFixed(1)}/${ep.totalSweepM.toFixed(1)} m · Slice line too short.`;
    return;
  }
  sliceA = ep.A;
  sliceB = ep.B;
  sliceSource = "plan";
  sliceWaypoints = [];
  const steps = Math.max(2, Math.round(dist));
  sliceSamples = [];
  for (let s = 0; s <= steps; s++) {
    const t = s / steps;
    const gx = sliceA[0] + (sliceB[0] - sliceA[0]) * t;
    const gz = sliceA[1] + (sliceB[1] - sliceA[1]) * t;
    const info = cellInfo(gx, gz);
    info.dist = t * dist * CELL;
    info.inPlan = ep.insideFn(gx, gz);
    sliceSamples.push(info);
  }
  const goldSum = summarizeSliceGoldDepth(sliceSamples);
  if (metaEl) {
    metaEl.textContent = goldSum
      ? `Pos ${ep.sweepM.toFixed(1)}/${ep.totalSweepM.toFixed(1)} m · Top ${goldSum.minTop.toFixed(1)}–${goldSum.maxTop.toFixed(1)} m · Bot max ${goldSum.maxBot.toFixed(1)} m`
      : `Pos ${ep.sweepM.toFixed(1)}/${ep.totalSweepM.toFixed(1)} m · No remaining gold on line`;
  }
  const panel = document.getElementById("slice-panel");
  if (panel) panel.classList.add("open");
  const infoEl = document.getElementById("slice-info");
  if (infoEl) {
    infoEl.textContent =
      `Plan Dig Slice (${Math.round(posPct)}%) · (${sliceSamples[0].wx.toFixed(0)}, ${sliceSamples[0].wz.toFixed(0)}) → (${sliceSamples[steps].wx.toFixed(0)}, ${sliceSamples[steps].wz.toFixed(0)}) · ${(dist * CELL).toFixed(1)} m`;
  }
  const wrap = document.getElementById("slice-wrap");
  if (wrap) wrap.scrollLeft = 0;
  resizeCanvas();
  drawSliceChart(-1);
  drawOverlay();
}

function onPlanSliceToggle() {
  plotPlanSlice();
}

function onPlanSliceControlChange(autoEnable = false) {
  if (autoEnable && getActivePlanRegion()) {
    const enableEl = document.getElementById("plan-slice-enable");
    if (enableEl && !enableEl.checked) enableEl.checked = true;
  }
  plotPlanSlice();
}

function drawSliceGoldGradeLabels(g, goldBars, xOf, barW, L, R, T, B, cw, ch) {
  if (!goldBars.length) return;
  const runs = [];
  for (const b of goldBars) {
    const prevRun = runs.length ? runs[runs.length - 1] : null;
    if (prevRun && prevRun.endIdx + 1 === b.idx && prevRun.g === b.g && Boolean(prevRun.inPlan) === Boolean(b.inPlan)) {
      prevRun.endIdx = b.idx;
      prevRun.bars.push(b);
    } else {
      runs.push({ startIdx: b.idx, endIdx: b.idx, g: b.g, inPlan: b.inPlan, bars: [b] });
    }
  }

  g.save();
  // Subtle vertical dividers where adjacent gold grades change
  g.strokeStyle = "rgba(11, 14, 18, 0.35)";
  g.lineWidth = 1;
  for (let i = 1; i < runs.length; i++) {
    const prevRun = runs[i - 1];
    const run = runs[i];
    if (prevRun.endIdx + 1 !== run.startIdx) continue;
    const prevEnd = prevRun.bars[prevRun.bars.length - 1];
    const runStart = run.bars[0];
    const px = 0.5 * (xOf(prevRun.endIdx) + xOf(run.startIdx));
    const yTop = Math.min(prevEnd.pyTop, runStart.pyTop);
    const yBot = Math.max(prevEnd.pyBot, runStart.pyBot);
    g.beginPath();
    g.moveTo(px, yTop);
    g.lineTo(px, yBot);
    g.stroke();
  }

  g.font = "bold 10px sans-serif";
  g.textAlign = "center";
  g.textBaseline = "middle";
  let lastLabelRight = L - 2;
  for (const run of runs) {
    const xLeft = xOf(run.startIdx) - barW / 2;
    const xRight = xOf(run.endIdx) + barW / 2;
    const runW = xRight - xLeft;
    if (runW < 10) continue;
    const count = runW >= 120 ? Math.max(1, Math.floor(runW / 85)) : 1;
    const txt = (runW / count) >= 22 ? ("G" + run.g) : String(run.g);
    const tw = g.measureText(txt).width;
    const col = GRADE_COLORS[run.g];
    const fg = run.g <= 3 ? "#ffffff" : "#0b0e12";
    g.globalAlpha = run.inPlan === false ? 0.55 : 1.0;

    for (let k = 0; k < count; k++) {
      const b = run.bars[Math.min(run.bars.length - 1, Math.floor(((k + 0.5) / count) * run.bars.length))];
      const barH = b.pyBot - b.pyTop;
      const needsPill = barH < 13;
      const pillW = tw + 6;
      const halfW = (needsPill ? pillW : (tw + 2)) * 0.5;
      const cx = Math.max(L + halfW + 1, Math.min(cw - R - halfW - 1, xOf(b.idx)));
      if (cx - halfW < lastLabelRight + 2) continue;
      const cy = Math.max(T + 7, Math.min(ch - B - 7, 0.5 * (b.pyTop + b.pyBot)));
      if (needsPill) {
        g.fillStyle = `rgb(${col[0]},${col[1]},${col[2]})`;
        g.strokeStyle = "rgba(11, 14, 18, 0.85)";
        g.lineWidth = 1;
        g.fillRect(cx - pillW / 2, cy - 6, pillW, 12);
        g.strokeRect(cx - pillW / 2, cy - 6, pillW, 12);
      }
      g.fillStyle = fg;
      g.fillText(txt, cx, cy + 0.5);
      lastLabelRight = cx + halfW;
    }
  }
  g.restore();
}

function drawSliceChart(hoverIdx) {
  const c = document.getElementById("slice-canvas");
  const wrap = document.getElementById("slice-wrap");
  if (!sliceSamples.length || !wrap) return;
  const wrapW = Math.max(200, wrap.clientWidth);
  const wrapH = Math.max(100, wrap.clientHeight);
  const L = 44, R = 14, T = 14, B = 24;
  const depthMode = (document.getElementById("slice-ymode")?.value || "elev") === "depth";
  const scaleEl = document.getElementById("slice-scale");
  const pxPerM = scaleEl ? parseFloat(scaleEl.value) : 0;
  const totalDist = sliceSamples[sliceSamples.length - 1].dist || 1;
  const targetW = pxPerM > 0 ? Math.max(wrapW, Math.round(L + R + totalDist * pxPerM)) : wrapW;
  c.width = targetW;
  c.height = wrapH;
  c.style.width = targetW + "px";
  const g = c.getContext("2d");

  const pw = c.width - L - R, ph = c.height - T - B;
  const xOf = idx => L + (idx / Math.max(1, sliceSamples.length - 1)) * pw;
  const barW = Math.max(1.5, pw / sliceSamples.length + 0.5);

  g.fillStyle = "#0f1318"; g.fillRect(0, 0, c.width, c.height);

  const goldBars = [];
  let yOf;
  if (depthMode) {
    let minD = 0, maxD = 2.0;
    for (const s of sliceSamples) {
      const startD = s.ch - s.bh;
      if (startD < minD) minD = startD;
      if (startD > maxD) maxD = startD;
      if (s.wd > 0.05 && -s.wd < minD) minD = -s.wd;
      if (s.g > 0 && s.remThk > 0.005) {
        const seamBotD = s.ch - (s.st - s.thk);
        if (seamBotD > maxD) maxD = seamBotD;
      }
      if (s.plannedH != null && Number.isFinite(s.plannedH)) {
        const planD = s.ch - s.plannedH;
        if (planD < minD) minD = planD;
        if (planD > maxD) maxD = planD;
      }
    }
    const span0 = Math.max(0.5, maxD - minD);
    minD -= (minD < -0.05 ? Math.max(0.5, span0 * 0.12) : Math.max(0.4, maxD * 0.08));
    maxD += Math.max(0.8, span0 * 0.12);
    yOf = val => T + ((val - minD) / (maxD - minD)) * ph;

    // Horizontal depth gridlines anchored at 0m (current ground surface)
    const dSpan = maxD - minD;
    const niceSteps = [0.5, 1, 2, 5, 10, 20];
    let stepD = 20;
    for (const ns of niceSteps) {
      if (dSpan / ns <= 6) { stepD = ns; break; }
    }
    const dec = stepD < 1 ? 1 : 0;
    g.font = "10px monospace";
    const firstTick = Math.ceil(minD / stepD) * stepD;
    for (let d = firstTick; d <= maxD + 1e-6; d += stepD) {
      const dv = Math.abs(d) < 1e-6 ? 0 : d;
      const py = yOf(dv);
      if (py < T - 1 || py > c.height - B + 1) continue;
      g.strokeStyle = dv === 0 ? "rgba(255,234,0,0.25)" : "rgba(255,255,255,0.08)";
      g.fillStyle = dv === 0 ? "#ffea00" : "#8b98a8";
      g.beginPath(); g.moveTo(L, py); g.lineTo(c.width - R, py); g.stroke();
      const lbl = dv === 0 ? "0m" : (dv > 0 ? `${dv.toFixed(dec)}m` : `+${Math.abs(dv).toFixed(dec)}m`);
      g.fillText(lbl, 4, py + 3);
    }

    // Vertical distance ticks along X axis
    g.strokeStyle = "rgba(255,255,255,0.08)"; g.fillStyle = "#8b98a8"; g.font = "10px monospace";
    const candidates = [1, 2, 5, 10, 20, 25, 50, 100, 200];
    let tickStep = Math.max(1, Math.ceil(totalDist / 6));
    for (const cand of candidates) {
      if ((cand / totalDist) * pw >= 65) { tickStep = cand; break; }
    }
    for (let d = 0; d <= totalDist + 1e-6; d += tickStep) {
      const px = L + Math.min(1, d / totalDist) * pw;
      g.beginPath(); g.moveTo(px, T); g.lineTo(px, c.height - B); g.stroke();
      g.textAlign = px > c.width - 24 ? "right" : "center";
      g.fillText(`${Math.round(d)}m`, px, c.height - 6);
    }
    g.textAlign = "left";

    // Earth fill below current ground surface (0m)
    const y0 = yOf(0);
    g.fillStyle = "rgba(110, 120, 134, 0.35)";
    g.fillRect(L, y0, pw, Math.max(0, yOf(maxD) - y0));

    // Gold seam & water vertical bars in depth-below-surface coordinates
    sliceSamples.forEach((s, idx) => {
      if (s.g > 0 && s.remThk > 0.005) {
        const col = GRADE_COLORS[s.g];
        const topD = Math.max(0, s.ch - s.st);
        const botD = Math.max(topD, s.ch - (s.st - s.thk));
        const pyTop = yOf(topD);
        const rectH = Math.max(2, yOf(botD) - pyTop);
        g.fillStyle = `rgba(${col[0]},${col[1]},${col[2]},0.9)`;
        g.fillRect(xOf(idx) - barW / 2, pyTop, barW, rectH);
        goldBars.push({ idx, g: s.g, pyTop, pyBot: pyTop + rectH, inPlan: s.inPlan !== false });
      }
      if (s.wd > 0.05) {
        g.fillStyle = "rgba(18, 92, 235, 0.65)";
        const yTop = yOf(-s.wd);
        g.fillRect(xOf(idx) - barW / 2, yTop, barW, Math.max(1.5, y0 - yTop));
      }
    });

    // Subtle dim overlay for segments outside concave plan polygon
    g.fillStyle = "rgba(10, 14, 20, 0.45)";
    sliceSamples.forEach((s, idx) => {
      if (s.inPlan === false) {
        g.fillRect(xOf(idx) - barW / 2, T, barW, ph);
      }
    });

    // Starting terrain dashed line relative to current surface
    g.strokeStyle = "rgba(255,255,255,0.55)";
    g.lineWidth = 1.5;
    g.setLineDash([5, 4]);
    g.beginPath();
    sliceSamples.forEach((s, idx) => {
      const py = yOf(s.ch - s.bh);
      idx === 0 ? g.moveTo(xOf(idx), py) : g.lineTo(xOf(idx), py);
    });
    g.stroke();
    g.setLineDash([]);

    // Current dug surface line (flat 0m reference)
    g.strokeStyle = "#ffea00";
    g.lineWidth = 2;
    g.beginPath();
    g.moveTo(L, y0);
    g.lineTo(c.width - R, y0);
    g.stroke();

    // Planned road profile dashed line (if active)
    if (sliceSamples.some(s => s.plannedH != null && Number.isFinite(s.plannedH))) {
      g.strokeStyle = "#56b4e9";
      g.lineWidth = 2.2;
      g.setLineDash([6, 4]);
      g.beginPath();
      let started = false;
      sliceSamples.forEach((s, idx) => {
        if (s.plannedH != null && Number.isFinite(s.plannedH)) {
          const py = yOf(s.ch - s.plannedH);
          if (!started) { g.moveTo(xOf(idx), py); started = true; }
          else g.lineTo(xOf(idx), py);
        }
      });
      g.stroke();
      g.setLineDash([]);
    }
  } else {
    let minY = Infinity, maxY = -Infinity;
    for (const s of sliceSamples) {
      minY = Math.min(minY, s.ch, s.bh, s.thk > 0 ? s.st - s.thk : s.ch);
      maxY = Math.max(maxY, s.ch + s.wd, s.bh);
      if (s.plannedH != null && Number.isFinite(s.plannedH)) {
        minY = Math.min(minY, s.plannedH);
        maxY = Math.max(maxY, s.plannedH);
      }
    }
    const padY = Math.max(1.5, (maxY - minY) * 0.15);
    minY -= padY; maxY += padY;
    yOf = val => T + (1 - (val - minY) / (maxY - minY)) * ph;

    // Horizontal elevation gridlines
    g.strokeStyle = "rgba(255,255,255,0.08)"; g.fillStyle = "#8b98a8"; g.font = "10px monospace";
    for (let k = 0; k <= 4; k++) {
      const val = minY + (k / 4) * (maxY - minY);
      const py = yOf(val);
      g.beginPath(); g.moveTo(L, py); g.lineTo(c.width - R, py); g.stroke();
      g.fillText(val.toFixed(1) + "m", 4, py + 3);
    }

    // Vertical distance ticks along X axis
    const candidates = [1, 2, 5, 10, 20, 25, 50, 100, 200];
    let tickStep = Math.max(1, Math.ceil(totalDist / 6));
    for (const cand of candidates) {
      if ((cand / totalDist) * pw >= 65) { tickStep = cand; break; }
    }
    for (let d = 0; d <= totalDist + 1e-6; d += tickStep) {
      const px = L + Math.min(1, d / totalDist) * pw;
      g.beginPath(); g.moveTo(px, T); g.lineTo(px, c.height - B); g.stroke();
      g.textAlign = px > c.width - 24 ? "right" : "center";
      g.fillText(`${Math.round(d)}m`, px, c.height - 6);
    }
    g.textAlign = "left";

    // Earth fill under current terrain
    g.beginPath();
    g.moveTo(xOf(0), yOf(minY));
    sliceSamples.forEach((s, idx) => g.lineTo(xOf(idx), yOf(s.ch)));
    g.lineTo(xOf(sliceSamples.length - 1), yOf(minY));
    g.closePath();
    g.fillStyle = "rgba(110, 120, 134, 0.35)";
    g.fill();

    // Gold seam vertical bars
    sliceSamples.forEach((s, idx) => {
      if (s.g > 0 && s.remThk > 0.005) {
        const col = GRADE_COLORS[s.g];
        const topY = Math.min(s.ch, s.st);
        const botY = s.st - s.thk;
        if (topY > botY) {
          const pyTop = yOf(topY);
          const rectH = Math.max(2, yOf(botY) - pyTop);
          g.fillStyle = `rgba(${col[0]},${col[1]},${col[2]},0.9)`;
          g.fillRect(xOf(idx) - barW / 2, pyTop, barW, rectH);
          goldBars.push({ idx, g: s.g, pyTop, pyBot: pyTop + rectH, inPlan: s.inPlan !== false });
        }
      }
      if (s.wd > 0.05) {
        g.fillStyle = "rgba(18, 92, 235, 0.65)";
        g.fillRect(xOf(idx) - barW / 2, yOf(s.ch + s.wd), barW, Math.max(1.5, yOf(s.ch) - yOf(s.ch + s.wd)));
      }
    });

    // Subtle dim overlay for segments outside concave plan polygon
    g.fillStyle = "rgba(10, 14, 20, 0.45)";
    sliceSamples.forEach((s, idx) => {
      if (s.inPlan === false) {
        g.fillRect(xOf(idx) - barW / 2, T, barW, ph);
      }
    });

    // Starting terrain dashed line
    g.strokeStyle = "rgba(255,255,255,0.55)";
    g.lineWidth = 1.5;
    g.setLineDash([5, 4]);
    g.beginPath();
    sliceSamples.forEach((s, idx) => idx === 0 ? g.moveTo(xOf(idx), yOf(s.bh)) : g.lineTo(xOf(idx), yOf(s.bh)));
    g.stroke();
    g.setLineDash([]);

    // Current dug surface line
    g.strokeStyle = "#ffea00";
    g.lineWidth = 2;
    g.beginPath();
    sliceSamples.forEach((s, idx) => idx === 0 ? g.moveTo(xOf(idx), yOf(s.ch)) : g.lineTo(xOf(idx), yOf(s.ch)));
    g.stroke();

    // Planned road profile dashed line (if active)
    if (sliceSamples.some(s => s.plannedH != null && Number.isFinite(s.plannedH))) {
      g.strokeStyle = "#56b4e9";
      g.lineWidth = 2.2;
      g.setLineDash([6, 4]);
      g.beginPath();
      let started = false;
      sliceSamples.forEach((s, idx) => {
        if (s.plannedH != null && Number.isFinite(s.plannedH)) {
          if (!started) { g.moveTo(xOf(idx), yOf(s.plannedH)); started = true; }
          else g.lineTo(xOf(idx), yOf(s.plannedH));
        }
      });
      g.stroke();
      g.setLineDash([]);
    }
  }

  drawSliceGoldGradeLabels(g, goldBars, xOf, barW, L, R, T, B, c.width, c.height);

  // Waypoint markers P1, P2, ... (for multi-waypoint road previews)
  if (sliceWaypoints && sliceWaypoints.length > 0 && totalDist > 1e-6) {
    g.save();
    g.strokeStyle = "rgba(255, 234, 0, 0.35)";
    g.fillStyle = "rgba(255, 234, 0, 0.9)";
    g.lineWidth = 1;
    g.setLineDash([3, 3]);
    g.font = "bold 9px sans-serif";
    g.textAlign = "center";
    for (let wi = 0; wi < sliceWaypoints.length; wi++) {
      const wp = sliceWaypoints[wi];
      const wx = L + Math.max(0, Math.min(1, wp.dist / totalDist)) * pw;
      g.beginPath();
      g.moveTo(wx, T);
      g.lineTo(wx, c.height - B);
      g.stroke();
      const lx = Math.max(L + 10, Math.min(c.width - R - 10, wx));
      g.fillText(wp.label || `P${wi + 1}`, lx, T + 10);
    }
    g.restore();
  }

  const hoverEl = document.getElementById("slice-hover");
  if (hoverIdx >= 0 && hoverIdx < sliceSamples.length) {
    const s = sliceSamples[hoverIdx];
    const hx = xOf(hoverIdx);
    g.strokeStyle = "rgba(255,255,255,0.6)";
    g.lineWidth = 1;
    g.beginPath(); g.moveTo(hx, T); g.lineTo(hx, c.height - B); g.stroke();
    const roadTxt = (s.plannedH != null && Number.isFinite(s.plannedH))
      ? ` · Road ${s.plannedH.toFixed(2)}m (${(s.plannedH - s.ch >= 0 ? "+" : "") + (s.plannedH - s.ch).toFixed(2)}m)`
      : "";
    const goldTxt = s.digDepth !== null
      ? `G${s.g} · Top ${s.digDepth.toFixed(2)}m · Thk ${s.remThk.toFixed(2)}m · Bot ${s.botDepth.toFixed(2)}m`
      : (s.seamDugOut ? `G${s.g} · Dug out` : "No gold");
    const outTxt = s.inPlan === false ? " · Outside area" : "";
    if (hoverEl) {
      hoverEl.textContent =
        `@${s.dist.toFixed(0)}m (X ${s.wx.toFixed(0)}, Z ${s.wz.toFixed(0)}) · Elev ${s.ch.toFixed(2)}m (Δ ${(s.delta>=0?"+":"")+s.delta.toFixed(2)}m) · ${goldTxt}${outTxt}${roadTxt}`;
    }
  } else if (hoverEl) {
    const goldSum = summarizeSliceGoldDepth(sliceSamples);
    hoverEl.textContent = goldSum
      ? `Gold Top ${goldSum.minTop.toFixed(1)}–${goldSum.maxTop.toFixed(1)}m · Bot max ${goldSum.maxBot.toFixed(1)}m (hover for detail)`
      : "No remaining gold along slice";
  }
}

function clearSlice() {
  sliceA = null; sliceB = null; sliceSamples = []; sliceWaypoints = []; sliceSource = null;
  const planSliceChk = document.getElementById("plan-slice-enable");
  if (planSliceChk) planSliceChk.checked = false;
  const metaEl = document.getElementById("plan-slice-meta");
  if (metaEl && getActivePlanRegion()) {
    metaEl.textContent = "Check Live Slice or drag slider to plot depth across area.";
  }
  const hoverEl = document.getElementById("slice-hover");
  if (hoverEl) hoverEl.textContent = "";
  document.getElementById("slice-panel").classList.remove("open");
  resizeCanvas();
  drawOverlay();
}

function normalizeAngleDeg(deg) {
  let d = deg;
  while (d > 180) d -= 360;
  while (d < -180) d += 360;
  return d === 0 ? 0 : d;
}

function planLocalToGrid(lx, lz, b = planBox) {
  const c = Math.cos(b.angle), s = Math.sin(b.angle);
  return [b.cx + lx * c - lz * s, b.cz + lx * s + lz * c];
}

function planGridToLocal(gx, gz, b = planBox) {
  const dx = gx - b.cx, dz = gz - b.cz;
  const c = Math.cos(b.angle), s = Math.sin(b.angle);
  return [dx * c + dz * s, -dx * s + dz * c];
}

function getPlanCorners(b = planBox) {
  return [
    planLocalToGrid(-b.hw, -b.hh, b),
    planLocalToGrid(b.hw, -b.hh, b),
    planLocalToGrid(b.hw, b.hh, b),
    planLocalToGrid(-b.hw, b.hh, b)
  ];
}

function getPlanRotateHandleScreen(b = planBox) {
  const [nx, nz] = planLocalToGrid(0, -b.hh, b);
  const [mx, my] = gridToScreen(nx, nz);
  return [mx + Math.sin(b.angle) * 22, my - Math.cos(b.angle) * 22];
}

function samplePlanPolygon(pointsGrid, smooth = false) {
  if (!pointsGrid || pointsGrid.length < 3) return [];
  if (!smooth) return pointsGrid.map(p => [p[0], p[1]]);
  const n = pointsGrid.length;
  const out = [];
  const evalCR = (p0, p1, p2, p3, u) => {
    const knotDist = (a, b) => Math.max(1e-4, Math.sqrt(Math.hypot(b[0] - a[0], b[1] - a[1])));
    const t0 = 0;
    const t1 = t0 + knotDist(p0, p1);
    const t2 = t1 + knotDist(p1, p2);
    const t3 = t2 + knotDist(p2, p3);
    const tv = t1 + u * (t2 - t1);
    const lerpPt = (a, b, ta, tb) => {
      const d = tb - ta;
      if (Math.abs(d) < 1e-9) return [a[0], a[1]];
      const w0 = (tb - tv) / d, w1 = (tv - ta) / d;
      return [a[0] * w0 + b[0] * w1, a[1] * w0 + b[1] * w1];
    };
    const A1 = lerpPt(p0, p1, t0, t1);
    const A2 = lerpPt(p1, p2, t1, t2);
    const A3 = lerpPt(p2, p3, t2, t3);
    const B1 = lerpPt(A1, A2, t0, t2);
    const B2 = lerpPt(A2, A3, t1, t3);
    return lerpPt(B1, B2, t1, t2);
  };
  for (let i = 0; i < n; i++) {
    const p0 = pointsGrid[(i - 1 + n) % n];
    const p1 = pointsGrid[i];
    const p2 = pointsGrid[(i + 1) % n];
    const p3 = pointsGrid[(i + 2) % n];
    const chordM = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]) * CELL;
    const steps = Math.max(3, Math.min(28, Math.ceil(chordM / 1.5)));
    for (let s = 0; s < steps; s++) {
      out.push(s === 0 ? [p1[0], p1[1]] : evalCR(p0, p1, p2, p3, s / steps));
    }
  }
  return out;
}

function pointInPolygonGrid(px, pz, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const [xi, zi] = poly[i];
    const [xj, zj] = poly[j];
    const intersect = ((zi > pz) !== (zj > pz)) &&
      (px < (xj - xi) * (pz - zi) / ((zj - zi) || 1e-12) + xi);
    if (intersect) inside = !inside;
  }
  return inside;
}

function polygonBBox(poly) {
  let minX = Infinity, maxX = -Infinity, minZ = Infinity, maxZ = -Infinity;
  for (const [gx, gz] of poly) {
    if (gx < minX) minX = gx;
    if (gx > maxX) maxX = gx;
    if (gz < minZ) minZ = gz;
    if (gz > maxZ) maxZ = gz;
  }
  return {
    minX, maxX, minZ, maxZ,
    cx: 0.5 * (minX + maxX),
    cz: 0.5 * (minZ + maxZ),
    hw: Math.max(0.5, 0.5 * (maxX - minX)),
    hh: Math.max(0.5, 0.5 * (maxZ - minZ)),
  };
}

function getActivePlanRegion() {
  if (planShapeMode === "box") {
    return planBox ? { kind: "box", box: planBox } : null;
  }
  if (planPoints.length >= 3) {
    return {
      kind: "polygon",
      polygon: samplePlanPolygon(planPoints, planShapeMode === "poly_smooth"),
      rawPoints: planPoints,
    };
  }
  return null;
}

function getActivePlanRegionPayload() {
  const reg = getActivePlanRegion();
  if (!reg) return null;
  if (reg.kind === "polygon") {
    return { polygon: reg.polygon.map(([gx, gz]) => [Math.round(gx * 1000) / 1000, Math.round(gz * 1000) / 1000]) };
  }
  const b = reg.box;
  return { cx: b.cx, cz: b.cz, hw: b.hw, hh: b.hh, angle: b.angle };
}

function describeRegionPayload(rp) {
  if (!rp) return "area";
  if (Array.isArray(rp.polygon)) return `${rp.polygon.length}-pt polygon`;
  const wM = Math.round((rp.hw || 0) * 2 * CELL);
  const hM = Math.round((rp.hh || 0) * 2 * CELL);
  return `${wM}×${hM}m box`;
}

function hitTestPlanPin(clientX, clientY) {
  if (planShapeMode === "box" || !planPoints.length) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  for (let i = planPoints.length - 1; i >= 0; i--) {
    const [sx, sy] = gridToScreen(planPoints[i][0], planPoints[i][1]);
    if (Math.hypot(px - sx, py - sy) <= 11) return i;
  }
  return null;
}

function hitTestPlanEdge(clientX, clientY) {
  if (planShapeMode === "box" || planPoints.length < 2) return null;
  if (hitTestPlanPin(clientX, clientY) !== null) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  const n = planPoints.length;
  const edgeCount = n >= 3 ? n : n - 1;
  let bestDist = 8.0, bestEdgeIdx = null;
  for (let i = 0; i < edgeCount; i++) {
    const a = gridToScreen(planPoints[i][0], planPoints[i][1]);
    const b = gridToScreen(planPoints[(i + 1) % n][0], planPoints[(i + 1) % n][1]);
    const dx = b[0] - a[0], dy = b[1] - a[1];
    const len2 = dx * dx + dy * dy;
    const t = len2 > 1e-6 ? Math.max(0, Math.min(1, ((px - a[0]) * dx + (py - a[1]) * dy) / len2)) : 0;
    const d = Math.hypot(px - (a[0] + dx * t), py - (a[1] + dy * t));
    if (d <= bestDist) {
      bestDist = d;
      bestEdgeIdx = i;
    }
  }
  return bestEdgeIdx !== null ? { insertIdx: bestEdgeIdx } : null;
}

function renderPlanWaypointsList() {
  const listEl = document.getElementById("plan-waypoints-list");
  if (!listEl) return;
  if (!planPoints.length) {
    listEl.innerHTML = `<div style="font-size:11px;color:var(--muted);padding:2px">Click map to add dig boundary points (3+ needed).</div>`;
    return;
  }
  listEl.innerHTML = planPoints.map(([gx, gz], i) => {
    const [wx, wz] = gridToWorld(gx, gz);
    const info = cellInfo(gx, gz);
    const badgeCls = i === 0 ? "start" : "";
    const wxStr = (Math.round(wx * 10) / 10).toString();
    const wzStr = (Math.round(wz * 10) / 10).toString();
    return `<div class="road-wp-row">` +
      `<span class="road-wp-badge ${badgeCls}">${i + 1}</span>` +
      `<input type="number" step="0.5" value="${wxStr}" title="Pt ${i + 1} X (m)" onchange="updatePlanWaypointCoord(${i}, 0, this.value)" />` +
      `<input type="number" step="0.5" value="${wzStr}" title="Pt ${i + 1} Z (m)" onchange="updatePlanWaypointCoord(${i}, 1, this.value)" />` +
      `<span class="road-wp-elev" id="plan-wp-elev-${i}">${info.ch.toFixed(1)}m</span>` +
      `<button type="button" class="road-wp-del" onclick="removePlanPoint(${i})" title="Remove Pt ${i + 1}">×</button>` +
    `</div>`;
  }).join("");
}

function updatePlanWaypointCoord(idx, axis, valStr) {
  if (idx < 0 || idx >= planPoints.length) return;
  const num = parseFloat(valStr);
  if (!Number.isFinite(num)) { renderPlanWaypointsList(); return; }
  const [curWx, curWz] = gridToWorld(planPoints[idx][0], planPoints[idx][1]);
  const wx = axis === 0 ? num : curWx;
  const wz = axis === 1 ? num : curWz;
  const [gx, gz] = worldToGrid(wx, wz);
  planPoints[idx] = [Math.max(0, Math.min(W - 1, gx)), Math.max(0, Math.min(W - 1, gz))];
  computePlan(true);
  drawOverlay();
}

function removePlanPoint(idx) {
  if (idx < 0 || idx >= planPoints.length) return;
  planPoints.splice(idx, 1);
  planPointDragIdx = null;
  computePlan();
  drawOverlay();
}

function undoPlanPoint() {
  if (planShapeMode === "box") return;
  if (!planPoints.length) return;
  planPoints.pop();
  planPointDragIdx = null;
  computePlan();
  drawOverlay();
}

function convertBoxToPlanPoints() {
  if (!planBox) return;
  planPoints = getPlanCorners(planBox).map(([gx, gz]) => [gx, gz]);
  planShapeMode = "poly_straight";
  const sel = document.getElementById("plan-shape-mode");
  if (sel) sel.value = "poly_straight";
  planBox = null;
  planA = null;
  updatePlanShapeUi();
  computePlan();
  drawOverlay();
  saveUiPrefs();
}

function updatePlanShapeUi() {
  const isBox = planShapeMode === "box";
  const polyCtrl = document.getElementById("plan-poly-controls");
  const boxCtrl = document.getElementById("plan-box-controls");
  const undoBtn = document.getElementById("btn-plan-undo");
  const convBtn = document.getElementById("btn-plan-convert");
  if (polyCtrl) polyCtrl.style.display = isBox ? "none" : "block";
  if (boxCtrl) boxCtrl.style.display = (isBox && planBox) ? "block" : "none";
  if (undoBtn) undoBtn.style.display = isBox ? "none" : "inline-block";
  if (convBtn) convBtn.style.display = (isBox && planBox) ? "inline-block" : "none";
  const optU = document.getElementById("plan-slice-opt-u");
  const optV = document.getElementById("plan-slice-opt-v");
  if (optU) optU.textContent = isBox ? "Along Width (sweep Length)" : "West → East (sweep N–S)";
  if (optV) optV.textContent = isBox ? "Along Length (sweep Width)" : "North → South (sweep W–E)";
  updateModeHint();
}

function onPlanShapeModeChange() {
  const sel = document.getElementById("plan-shape-mode");
  const next = sel ? sel.value : "poly_straight";
  const prev = planShapeMode;
  planShapeMode = next;
  if (next === "box" && prev !== "box" && planPoints.length >= 3 && !planBox) {
    const bb = polygonBBox(planPoints);
    planBox = { cx: bb.cx, cz: bb.cz, hw: bb.hw, hh: bb.hh, angle: 0 };
  } else if (next !== "box" && prev === "box" && planBox && planPoints.length === 0) {
    planPoints = getPlanCorners(planBox).map(([gx, gz]) => [gx, gz]);
  }
  updatePlanShapeUi();
  computePlan();
  drawOverlay();
  saveUiPrefs();
}

function computeBoxPoles() {
  const reg = getActivePlanRegion();
  if (!reg) return [];
  const ring = reg.kind === "polygon" ? reg.polygon : getPlanCorners(reg.box);
  const corners = ring.map(([gx, gz]) => gridToWorld(gx, gz));
  const spacingEl = document.getElementById("pole-spacing");
  const spacing = spacingEl ? parseFloat(spacingEl.value) : 5;
  const raw = [];
  for (let e = 0; e < corners.length; e++) {
    const [sx, sz] = corners[e];
    const [ex, ez] = corners[(e + 1) % corners.length];
    const dx = ex - sx, dz = ez - sz;
    const len = Math.hypot(dx, dz);
    const heading = Math.atan2(dx, dz);
    const steps = (spacing > 0 && len > spacing * 1.1) ? Math.max(1, Math.round(len / spacing)) : 1;
    for (let s = 0; s < steps; s++) {
      const t = s / steps;
      raw.push({
        x: Math.round((sx + dx * t) * 100) / 100,
        z: Math.round((sz + dz * t) * 100) / 100,
        heading: Math.round(heading * 1000) / 1000
      });
    }
  }
  const poles = [];
  for (const p of raw) {
    if (!poles.some(q => Math.hypot(q.x - p.x, q.z - p.z) < 0.25)) poles.push(p);
  }
  return poles;
}

function hitTestPlanBox(clientX, clientY) {
  if (!planBox) return null;
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  const [rx, ry] = getPlanRotateHandleScreen(planBox);
  if (Math.hypot(px - rx, py - ry) <= 11) return "rotate";
  const sc = getPlanCorners(planBox).map(([gx, gz]) => gridToScreen(gx, gz));
  const names = ["nw", "ne", "se", "sw"];
  for (let k = 0; k < 4; k++) {
    if (Math.hypot(px - sc[k][0], py - sc[k][1]) <= 10) return names[k];
  }
  const [gx, gz] = screenToGrid(clientX, clientY);
  const [lx, lz] = planGridToLocal(gx, gz, planBox);
  const tol = 8 / zoom;
  if (Math.abs(lz + planBox.hh) <= tol && lx >= -planBox.hw - tol && lx <= planBox.hw + tol) return "n";
  if (Math.abs(lz - planBox.hh) <= tol && lx >= -planBox.hw - tol && lx <= planBox.hw + tol) return "s";
  if (Math.abs(lx + planBox.hw) <= tol && lz >= -planBox.hh - tol && lz <= planBox.hh + tol) return "w";
  if (Math.abs(lx - planBox.hw) <= tol && lz >= -planBox.hh - tol && lz <= planBox.hh + tol) return "e";
  if (Math.abs(lx) <= planBox.hw && Math.abs(lz) <= planBox.hh) return "move";
  return null;
}

function cursorForHandle(h) {
  if (h === "rotate") return (planDrag && planDrag.handle === "rotate") ? "grabbing" : "grab";
  if (h === "move") return "move";
  const baseDeg = { e: 0, w: 0, se: 45, nw: 45, s: 90, n: 90, sw: 135, ne: 135 }[h];
  if (baseDeg === undefined) return "crosshair";
  const ang = planBox ? (planBox.angle * 180 / Math.PI) : 0;
  const sector = Math.round((((baseDeg + ang) % 180) + 180) % 180 / 45) % 4;
  return ["ew-resize", "nwse-resize", "ns-resize", "nesw-resize"][sector];
}

function syncPlanInputs(skipActive) {
  if (!planBox) return;
  const [wcx, wcz] = gridToWorld(planBox.cx, planBox.cz);
  const rawAng = Math.round(normalizeAngleDeg(planBox.angle * 180 / Math.PI) * 10) / 10;
  const angDeg = rawAng === 0 ? 0 : rawAng;
  const vals = {
    "plan-cx": Math.round(wcx * 10) / 10,
    "plan-cz": Math.round(wcz * 10) / 10,
    "plan-w": Math.round((planBox.hw * 2 * CELL) * 10) / 10,
    "plan-h": Math.round((planBox.hh * 2 * CELL) * 10) / 10,
    "plan-angle": angDeg,
    "plan-angle-slider": Math.round(angDeg)
  };
  for (const [id, val] of Object.entries(vals)) {
    const el = document.getElementById(id);
    if (el && (!skipActive || document.activeElement !== el)) el.value = val;
  }
}

function setPlanAngleDeg(deg) {
  if (!planBox || isNaN(deg)) return;
  planBox = { ...planBox, angle: normalizeAngleDeg(deg) * Math.PI / 180 };
  computePlan(true);
  drawOverlay();
}

function applyPlanInputs() {
  const cx = parseFloat(document.getElementById("plan-cx").value);
  const cz = parseFloat(document.getElementById("plan-cz").value);
  let w = parseFloat(document.getElementById("plan-w").value);
  let h = parseFloat(document.getElementById("plan-h").value);
  const angEl = document.getElementById("plan-angle");
  const angDeg = angEl ? parseFloat(angEl.value) : 0;
  if (isNaN(cx) || isNaN(cz) || isNaN(w) || isNaN(h) || isNaN(angDeg)) return;
  const maxSpan = (W - 1) * CELL;
  w = Math.max(1, Math.min(maxSpan, w));
  h = Math.max(1, Math.min(maxSpan, h));
  const [rawCx, rawCz] = worldToGrid(cx, cz);
  planBox = {
    cx: Math.max(0, Math.min(W - 1, rawCx)),
    cz: Math.max(0, Math.min(W - 1, rawCz)),
    hw: (w / CELL) / 2,
    hh: (h / CELL) / 2,
    angle: normalizeAngleDeg(angDeg) * Math.PI / 180
  };
  planA = null;
  computePlan(true);
  drawOverlay();
}

function updatePlanPreview() {
  const poles = computeBoxPoles();
  const btn = document.getElementById("btn-export-poles");
  const qBtn = document.getElementById("btn-queue-poles");
  if (btn) {
    btn.textContent = `Export Marker Poles (${poles.length})`;
    btn.disabled = poles.length === 0 || !APP_CONFIG.server_mode;
  }
  if (qBtn) {
    qBtn.disabled = poles.length === 0;
  }
  drawOverlay();
}

function queueMarkerPoles() {
  const poles = computeBoxPoles();
  if (!poles.length) return;
  queueOperation("export_poles", "Marker Poles", `Export ${poles.length} marker pole(s)`, { poles });
  const st = document.getElementById("export-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued ${poles.length} marker pole(s).`; }
}

async function exportMarkerPoles() {
  const statusEl = document.getElementById("export-status");
  const poles = computeBoxPoles();
  if (!poles.length) return;
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to enable save export.";
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : APP_CONFIG.export_save;
  const btn = document.getElementById("btn-export-poles");
  btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = `Running backup & exporting ${poles.length} poles...`;
  showSaveBanner("saving", `Backing up & exporting ${poles.length} marker poles to ${targetSlot}...`);
  try {
    const res = await fetch("/api/export-poles", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ poles, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    const added = data.added_poles || [];
    if (APP_CONFIG.export_save === APP_CONFIG.source_save) {
      exportedPoles = exportedPoles.concat(added);
    } else {
      exportedPoles = added;
    }
    if (typeof data.total_poles === "number") {
      document.getElementById("cnt-poles").textContent = data.total_poles;
    }
    syncCommitIndicators(data.commit_seq);
    const firstId = added.length ? added[0].stable_id : "";
    const lastId = added.length ? added[added.length - 1].stable_id : "";
    const idRange = added.length ? ` (#${firstId}..#${lastId})` : "";
    const msg = `Backup OK · Exported ${data.added_count} poles${idRange} to ${targetSlot}${commitTag(data.commit_seq)}`;
    statusEl.style.color = "var(--ok)";
    statusEl.textContent = `✓ ${msg}`;
    showSaveBanner("done", msg);
    drawOverlay();
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Export failed: ${err.message}`;
    showSaveBanner("error", `Export poles failed: ${err.message}`);
  } finally {
    btn.disabled = false;
  }
}

function queueDeletePallets() {
  const list = META.pallets || [];
  const pipeCnt = list.filter(p => p.category === "pipe").length;
  const supTotal = pipeCnt + list.filter(p => p.category === "supply").length;
  const allTotal = supTotal + list.filter(p => p.category === "gold").length;
  const pmode = document.getElementById("pallet-delete-mode")?.value || "pipe";
  const targetCnt = pmode === "pipe" ? pipeCnt : (pmode === "supply" ? supTotal : allTotal);
  if (targetCnt === 0) return;
  const lbl = pmode === "pipe" ? "pipe" : (pmode === "supply" ? "supply" : "all");
  queueOperation("delete_pallets", "Delete Pallets", `Delete ${targetCnt} ${lbl} pallet(s)`, { mode: pmode });
  const st = document.getElementById("pallet-delete-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued delete ${lbl} pallets.`; }
}

function updatePalletCleanupUI() {
  const list = META.pallets || [];
  const pipeCnt = list.filter(p => p.category === "pipe").length;
  const supOtherCnt = list.filter(p => p.category === "supply").length;
  const goldCnt = list.filter(p => p.category === "gold").length;
  const supTotal = pipeCnt + supOtherCnt;
  const allTotal = supTotal + goldCnt;

  document.getElementById("cnt-pallets").textContent = allTotal;
  document.getElementById("pallet-summary").textContent =
    `Pipe: ${pipeCnt} · Other Supply: ${supOtherCnt} · Gold: ${goldCnt}`;

  const sel = document.getElementById("pallet-delete-mode");
  for (const opt of sel.options) {
    if (opt.value === "pipe") opt.textContent = `Pipe pallets only (${pipeCnt})`;
    else if (opt.value === "supply") opt.textContent = `All supply pallets — excl. gold (${supTotal})`;
    else if (opt.value === "all") opt.textContent = `All pallets — incl. gold (${allTotal})`;
  }

  const mode = sel.value;
  const targetCnt = mode === "pipe" ? pipeCnt : (mode === "supply" ? supTotal : allTotal);
  const btnLbl = mode === "pipe"
    ? `Delete Pipe Pallets (${targetCnt})`
    : (mode === "supply" ? `Delete Supply Pallets (${targetCnt})` : `Delete All Pallets (${targetCnt})`);
  const btn = document.getElementById("btn-delete-pallets");
  btn.textContent = btnLbl;
  btn.disabled = targetCnt === 0;
  const qBtn = document.getElementById("btn-queue-pallets");
  if (qBtn) qBtn.disabled = targetCnt === 0;
}

async function deletePallets() {
  const statusEl = document.getElementById("pallet-delete-status");
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to delete pallets.";
    return;
  }
  const list = META.pallets || [];
  const pipeCnt = list.filter(p => p.category === "pipe").length;
  const supOtherCnt = list.filter(p => p.category === "supply").length;
  const goldPallets = list.filter(p => p.category === "gold");
  const goldCnt = goldPallets.length;
  const supTotal = pipeCnt + supOtherCnt;
  const allTotal = supTotal + goldCnt;

  const mode = document.getElementById("pallet-delete-mode").value;
  const targetCnt = mode === "pipe" ? pipeCnt : (mode === "supply" ? supTotal : allTotal);
  if (targetCnt === 0) return;

  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const scopeLabel = mode === "pipe" ? "pipe pallet(s)" : (mode === "supply" ? "supply pallet(s)" : "pallet(s)");
  let msg = `Delete ${targetCnt} ${scopeLabel} from ${targetSlot}? A backup will run first.`;
  if (mode === "all" && goldCnt > 0) {
    const totalGold = goldPallets.reduce((acc, p) => acc + (p.gold_grams || 0), 0);
    msg += `\n\nWARNING: This includes ${goldCnt} Gold Concentrate Pallet(s) (${totalGold.toLocaleString()} g gold)!`;
  }
  if (!window.confirm(msg)) return;

  const btn = document.getElementById("btn-delete-pallets");
  btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = "Running backup & deleting pallets...";
  showSaveBanner("saving", `Backing up & deleting ${targetCnt} ${scopeLabel} from ${targetSlot}...`);
  try {
    const res = await fetch("/api/delete-pallets", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ mode, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (Array.isArray(data.pallets)) {
      META.pallets = data.pallets;
      META.stats.pallets = data.pallets.length;
    }
    syncCommitIndicators(data.commit_seq);
    updatePalletCleanupUI();
    drawOverlay();
    statusEl.style.color = data.deleted_count > 0 ? "var(--ok)" : "var(--muted)";
    const okMsg = data.deleted_count > 0
      ? `Backup OK · Deleted ${data.deleted_count} pallet(s) from ${data.target_name}${commitTag(data.commit_seq)}`
      : `No matching pallets found in ${data.target_name}.`;
    statusEl.textContent = data.deleted_count > 0 ? `✓ ${okMsg}` : okMsg;
    showSaveBanner("done", okMsg);
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Delete failed: ${err.message}`;
    showSaveBanner("error", `Delete pallets failed: ${err.message}`);
  } finally {
    updatePalletCleanupUI();
  }
}

function computePlan(skipInputSync = false) {
  const card = document.getElementById("planner-card");
  updatePlanShapeUi();
  if (planShapeMode !== "box") {
    const wpListEl = document.getElementById("plan-waypoints-list");
    const focusInside = wpListEl && wpListEl.contains(document.activeElement);
    if (!skipInputSync && !focusInside) {
      renderPlanWaypointsList();
    } else {
      planPoints.forEach(([gx, gz], i) => {
        const el = document.getElementById(`plan-wp-elev-${i}`);
        if (el) el.textContent = `${cellInfo(gx, gz).ch.toFixed(1)}m`;
      });
    }
  }
  const reg = getActivePlanRegion();
  if (!reg) {
    lastPlanWetCells = 0; lastPlanTailingsCells = 0; lastPlanTailingsM3 = 0; lastPlanMinH = null; lastPlanMaxH = null;
    if (card) card.style.display = (mode === "plan" || planPoints.length > 0) ? "block" : "none";
    const bodyEl = document.getElementById("planner-body");
    if (bodyEl) {
      bodyEl.innerHTML = planShapeMode === "box"
        ? `<div style="font-size:11px;color:var(--muted);margin-bottom:4px">Click two opposite corners on the map to draw a dig box.</div>`
        : `<div style="font-size:11px;color:var(--muted);margin-bottom:4px">${planPoints.length} point(s) placed — need at least 3 to form a dig area.</div>`;
    }
    const drainBtn = document.getElementById("btn-drain-water");
    if (drainBtn) { drainBtn.textContent = "Drain Water in Area (0)"; drainBtn.disabled = true; }
    const qDrainBtn = document.getElementById("btn-queue-drain");
    if (qDrainBtn) qDrainBtn.disabled = true;
    const tailBtn = document.getElementById("btn-clear-tailings");
    if (tailBtn) { tailBtn.textContent = "Clear & Flatten Tailings (0)"; tailBtn.disabled = true; }
    const qTailBtn = document.getElementById("btn-queue-tailings");
    if (qTailBtn) qTailBtn.disabled = true;
    const statsEl = document.getElementById("plan-soil-stats");
    if (statsEl) statsEl.textContent = "Place a dig area to inspect soil state.";
    updateSoilLevelInfo();
    updatePlanPreview();
    updateSoilApplyBtn();
    plotPlanSlice();
    return;
  }

  let x0, x1, z0, z1;
  let insideFn;
  let sizeLabel, sizeValue, extraRow;
  if (reg.kind === "box") {
    const b = reg.box;
    const corners = getPlanCorners(b);
    let minX = corners[0][0], maxX = corners[0][0], minZ = corners[0][1], maxZ = corners[0][1];
    for (let k = 1; k < 4; k++) {
      minX = Math.min(minX, corners[k][0]);
      maxX = Math.max(maxX, corners[k][0]);
      minZ = Math.min(minZ, corners[k][1]);
      maxZ = Math.max(maxZ, corners[k][1]);
    }
    x0 = Math.max(0, Math.floor(minX));
    x1 = Math.max(0, Math.min(W - 1, Math.ceil(maxX)));
    z0 = Math.max(0, Math.floor(minZ));
    z1 = Math.max(0, Math.min(W - 1, Math.ceil(maxZ)));
    const c = Math.cos(b.angle), s = Math.sin(b.angle);
    const bcx = b.cx, bcz = b.cz, hw = b.hw + 1e-6, hh = b.hh + 1e-6;
    insideFn = (x, z) => {
      const dx = x - bcx, dz = z - bcz;
      return Math.abs(dx * c + dz * s) <= hw && Math.abs(-dx * s + dz * c) <= hh;
    };
    const boxW = Math.round(Math.max(CELL, b.hw * 2 * CELL) * 10) / 10;
    const boxH = Math.round(Math.max(CELL, b.hh * 2 * CELL) * 10) / 10;
    const rawAng = Math.round(normalizeAngleDeg(b.angle * 180 / Math.PI) * 10) / 10;
    sizeLabel = "Box Size";
    sizeValue = `${boxW} × ${boxH} m`;
    extraRow = ["Rotation", `${rawAng === 0 ? 0 : rawAng}°`];
  } else {
    const poly = reg.polygon;
    const bb = polygonBBox(poly);
    x0 = Math.max(0, Math.floor(bb.minX));
    x1 = Math.max(0, Math.min(W - 1, Math.ceil(bb.maxX)));
    z0 = Math.max(0, Math.floor(bb.minZ));
    z1 = Math.max(0, Math.min(W - 1, Math.ceil(bb.maxZ)));
    insideFn = (x, z) => pointInPolygonGrid(x, z, poly);
    let perimM = 0;
    for (let k = 0; k < poly.length; k++) {
      const pA = poly[k], pB = poly[(k + 1) % poly.length];
      perimM += Math.hypot(pB[0] - pA[0], pB[1] - pA[1]) * CELL;
    }
    sizeLabel = "Polygon Points";
    sizeValue = `${reg.rawPoints.length} pts (${planShapeMode === "poly_smooth" ? "smooth" : "straight"})`;
    extraRow = ["Perimeter", `${perimM.toFixed(1)} m`];
  }

  let cellCount = 0, cutM3 = 0, fillM3 = 0, obM3 = 0, payM3 = 0, g8M3 = 0, wetCells = 0, waterM3 = 0, tailCells = 0, tailM3 = 0;
  let goldCells = 0, minTopDepth = Infinity, maxTopDepth = -Infinity, sumTopDepth = 0, minBotDepth = Infinity, maxBotDepth = -Infinity, sumBotDepth = 0;
  let minH = Infinity, maxH = -Infinity;

  for (let z = z0; z <= z1; z++) {
    for (let x = x0; x <= x1; x++) {
      if (!insideFn(x, z)) continue;
      cellCount++;
      const i = z * W + x;
      const ch = curH[i] * 0.01, bh = baseH[i] * 0.01;
      minH = Math.min(minH, ch);
      maxH = Math.max(maxH, ch);
      const d = ch - bh;
      if (d < 0) cutM3 += (-d) * CELL * CELL; else fillM3 += d * CELL * CELL;
      const wd = waterD[i] * 0.01;
      if (wd > 0.01) { wetCells++; waterM3 += wd * CELL * CELL; }
      const td = tailD ? tailD[i] * 0.01 : 0;
      if (td > 0) { tailCells++; tailM3 += td * CELL * CELL; }
      const gr = gradeArr[i], thk = seamThk[i] * 0.01;
      if (gr > 0 && thk > 0.02) {
        const st = seamTop[i] * 0.01;
        const remTop = Math.min(ch, st);
        const remBot = st - thk;
        const remThk = Math.max(0, remTop - remBot);
        if (remThk > 0) {
          obM3 += Math.max(0, ch - st) * CELL * CELL;
          payM3 += remThk * CELL * CELL;
          if (gr === 8) g8M3 += remThk * CELL * CELL;
          const topD = Math.max(0, ch - st);
          const botD = Math.max(topD, ch - remBot);
          goldCells++;
          if (topD < minTopDepth) minTopDepth = topD;
          if (topD > maxTopDepth) maxTopDepth = topD;
          sumTopDepth += topD;
          if (botD < minBotDepth) minBotDepth = botD;
          if (botD > maxBotDepth) maxBotDepth = botD;
          sumBotDepth += botD;
        }
      }
    }
  }
  lastPlanWetCells = wetCells;
  lastPlanTailingsCells = tailCells;
  lastPlanTailingsM3 = tailM3;
  lastPlanMinH = (cellCount > 0 && Number.isFinite(minH)) ? minH : null;
  lastPlanMaxH = (cellCount > 0 && Number.isFinite(maxH)) ? maxH : null;
  const area = Math.round(cellCount * CELL * CELL);
  if (card) card.style.display = "block";
  const rows = [
    [sizeLabel, `${sizeValue} (${area.toLocaleString()} m²)`],
    extraRow,
    ["Already Cut", `${Math.round(cutM3).toLocaleString()} m³`],
    ["Already Filled", `${Math.round(fillM3).toLocaleString()} m³`],
    ["Remaining Overburden", `${Math.round(obM3).toLocaleString()} m³`],
    ["Remaining Paydirt", `${Math.round(payM3).toLocaleString()} m³`],
    ["Remaining Grade 8", `<span style="color:var(--accent)">${Math.round(g8M3).toLocaleString()} m³</span>`],
    ["Depth to Gold", goldCells > 0 ? `${minTopDepth.toFixed(1)}–${maxTopDepth.toFixed(1)} m (avg ${(sumTopDepth / goldCells).toFixed(1)} m)` : "No gold"],
    ["Bottom of Gold", goldCells > 0 ? `${minBotDepth.toFixed(1)}–${maxBotDepth.toFixed(1)} m (avg ${(sumBotDepth / goldCells).toFixed(1)} m)` : "No gold"],
    ["Water in Area", wetCells > 0 ? `${Math.round(waterM3).toLocaleString()} m³ (${wetCells} cells)` : "Dry"],
    ["Washed Tailings", tailCells > 0 ? `${Math.round(tailM3).toLocaleString()} m³ (${tailCells} cells)` : "None"]
  ];
  document.getElementById("planner-body").innerHTML =
    rows.map(([k, v]) => `<div class="kv"><span class="k">${k}</span><span class="v">${v}</span></div>`).join("");
  document.getElementById("export-status").textContent = "";
  const drainBtn = document.getElementById("btn-drain-water");
  if (drainBtn) {
    drainBtn.textContent = `Drain Water in Area (${wetCells})`;
    drainBtn.disabled = wetCells === 0 || !APP_CONFIG.server_mode;
  }
  const qDrainBtn = document.getElementById("btn-queue-drain");
  if (qDrainBtn) qDrainBtn.disabled = wetCells === 0;
  const tailBtn = document.getElementById("btn-clear-tailings");
  if (tailBtn) {
    tailBtn.textContent = `Clear & Flatten Tailings (${tailCells})`;
    tailBtn.disabled = (tailCells === 0 || !APP_CONFIG.server_mode);
  }
  const qTailBtn = document.getElementById("btn-queue-tailings");
  if (qTailBtn) qTailBtn.disabled = tailCells === 0;
  updateSoilLevelInfo();
  if (reg.kind === "box") syncPlanInputs(skipInputSync);
  updatePlanPreview();
  plotPlanSlice();
  scheduleBoxSoilStats();
}

function clearPlan() {
  planA = null; planBox = null; planDrag = null;
  planPoints = []; planPointDragIdx = null;
  const planSliceChk = document.getElementById("plan-slice-enable");
  if (planSliceChk) planSliceChk.checked = false;
  if (sliceSource === "plan") clearSlice();
  lastPlanWetCells = 0; lastPlanTailingsCells = 0; lastPlanTailingsM3 = 0; lastPlanMinH = null; lastPlanMaxH = null;
  if (soilBoxTimer) { clearTimeout(soilBoxTimer); soilBoxTimer = null; }
  soilBoxReqId++;
  if (mapCanvas) mapCanvas.style.cursor = "crosshair";
  const card = document.getElementById("planner-card");
  if (card) card.style.display = mode === "plan" ? "block" : "none";
  document.getElementById("export-status").textContent = "";
  const drainEl = document.getElementById("drain-status");
  if (drainEl) drainEl.textContent = "";
  const tailEl = document.getElementById("tailings-status");
  if (tailEl) tailEl.textContent = "";
  const soilStatsEl = document.getElementById("plan-soil-stats");
  if (soilStatsEl) soilStatsEl.textContent = "Inspecting area...";
  const soilStatusEl = document.getElementById("soil-edit-status");
  if (soilStatusEl) soilStatusEl.textContent = "";
  const buriedCntEl = document.getElementById("soil-buried-cnt");
  if (buriedCntEl) buriedCntEl.textContent = "0";
  const levelInfoEl = document.getElementById("soil-level-info");
  if (levelInfoEl) levelInfoEl.textContent = "";
  if (mode === "plan") computePlan();
  else {
    updatePlanShapeUi();
    updateSoilApplyBtn();
    drawOverlay();
  }
}

function updateSoilLevelInfo() {
  const levelInfoEl = document.getElementById("soil-level-info");
  if (!levelInfoEl) return;
  if (lastPlanMinH === null || lastPlanMaxH === null || !Number.isFinite(lastPlanMinH) || !Number.isFinite(lastPlanMaxH)) {
    levelInfoEl.textContent = "";
    return;
  }
  const gm = document.getElementById("soil-grade-mode")?.value || "none";
  const diff = Math.max(0, lastPlanMaxH - lastPlanMinH);
  if (gm === "level_high") {
    levelInfoEl.textContent = `Flat pad to ${lastPlanMaxH.toFixed(2)} m (max fill ${diff.toFixed(2)} m)`;
  } else if (gm === "slope_fit") {
    levelInfoEl.textContent = `Fits perimeter slope across ${lastPlanMinH.toFixed(2)}–${lastPlanMaxH.toFixed(2)} m`;
  } else if (gm === "slope_ramp") {
    const sdir = document.getElementById("soil-slope-dir")?.value || "north_south";
    const anchor = document.getElementById("soil-slope-anchor")?.value || "match_ends";
    const deg = parseFloat(document.getElementById("soil-slope-angle")?.value || "6") || 0;
    const dirLabel = { north_south: "N→S", south_north: "S→N", west_east: "W→E", east_west: "E→W" }[sdir] || sdir;
    levelInfoEl.textContent = anchor === "match_ends"
      ? `Directional ramp ${dirLabel} matching box edges (${lastPlanMinH.toFixed(2)}–${lastPlanMaxH.toFixed(2)} m)`
      : `Directional ramp ${dirLabel} at ${deg.toFixed(1)}° (${anchor} anchored)`;
  } else {
    levelInfoEl.textContent = `Box Elev ${lastPlanMinH.toFixed(2)}–${lastPlanMaxH.toFixed(2)} m (Δ ${diff.toFixed(2)} m)`;
  }
}

function onSlopeControlsChange() {
  const anchorEl = document.getElementById("soil-slope-anchor");
  const angEl = document.getElementById("soil-slope-angle");
  const pctEl = document.getElementById("soil-slope-pct");
  const anchor = anchorEl ? anchorEl.value : "match_ends";
  if (angEl) angEl.disabled = anchor === "match_ends";
  const deg = Math.max(0, Math.min(30, parseFloat(angEl?.value || "6") || 0));
  if (pctEl) {
    pctEl.textContent = anchor === "match_ends"
      ? "auto from edges"
      : `${(Math.tan(deg * Math.PI / 180) * 100).toFixed(1)}% grade`;
  }
  updateSoilLevelInfo();
  updateSoilApplyBtn();
  drawOverlay();
}

function onGradeModeChange() {
  const gm = document.getElementById("soil-grade-mode")?.value || "none";
  const blendRow = document.getElementById("soil-blend-row");
  if (blendRow) blendRow.style.display = gm === "none" ? "none" : "grid";
  const slopeCtrls = document.getElementById("soil-slope-controls");
  if (slopeCtrls) slopeCtrls.style.display = gm === "slope_ramp" ? "flex" : "none";
  if (gm === "slope_ramp") onSlopeControlsChange();
  else {
    updateSoilLevelInfo();
    updateSoilApplyBtn();
    drawOverlay();
  }
}

function initSoilEditFields() {
  const matContainer = document.getElementById("soil-material-field");
  const container = document.getElementById("soil-edit-fields");
  if (!container) return;
  const matRow = `<div class="soil-edit-row">` +
    `<label><input type="checkbox" id="soil-chk-material_id" onchange="updateSoilApplyBtn()" /><span>Material Type</span></label>` +
    `<select id="soil-val-material_id" onchange="const c=document.getElementById('soil-chk-material_id');if(c)c.checked=true;const g=document.getElementById('soil-grade-mode');if(g&&g.value==='none'){g.value='slope_fit';onGradeModeChange();}else{updateSoilApplyBtn();}">${SOIL_MATERIALS.map(m => `<option value="${m.id}">${m.name} (${m.id})</option>`).join("")}</select>` +
    `<span class="unit">0–6</span>` +
  `</div>`;
  if (matContainer) {
    matContainer.innerHTML = matRow;
  }
  container.innerHTML = (matContainer ? "" : matRow) + SOIL_EDIT_META.map(m =>
    `<div class="soil-edit-row">` +
      `<label><input type="checkbox" id="soil-chk-${m.key}" onchange="updateSoilApplyBtn()" /><span>${m.label}</span></label>` +
      `<input type="number" id="soil-val-${m.key}" min="${m.min}" max="${m.max}" step="${m.step}" ` +
        `oninput="const c=document.getElementById('soil-chk-${m.key}');if(c&&this.value!==''){c.checked=true;}updateSoilApplyBtn();" />` +
      `<span class="unit">${m.unit}</span>` +
    `</div>`
  ).join("");
  onGradeModeChange();
}

function updateSoilApplyBtn() {
  const btn = document.getElementById("btn-apply-soil");
  const qBtn = document.getElementById("btn-queue-soil");
  const hasReg = Boolean(getActivePlanRegion());
  let anyChecked = Boolean(
    document.getElementById("soil-clear-buried")?.checked ||
    (document.getElementById("soil-grade-mode")?.value || "none") !== "none" ||
    document.getElementById("soil-chk-material_id")?.checked
  );
  if (!anyChecked) {
    for (const m of SOIL_EDIT_META) {
      if (document.getElementById(`soil-chk-${m.key}`)?.checked) {
        anyChecked = true;
        break;
      }
    }
  }
  if (btn) btn.disabled = !hasReg || !APP_CONFIG.server_mode || !anyChecked;
  if (qBtn) qBtn.disabled = !hasReg || !anyChecked;
}

function applySoilPreset(name) {
  const preset = SOIL_PRESETS[name];
  if (!preset) return;
  for (const m of SOIL_EDIT_META) {
    const chk = document.getElementById(`soil-chk-${m.key}`);
    const inp = document.getElementById(`soil-val-${m.key}`);
    if (!chk || !inp) continue;
    if (Object.prototype.hasOwnProperty.call(preset, m.key)) {
      chk.checked = true;
      inp.value = String(preset[m.key]);
    } else {
      chk.checked = false;
    }
  }
  const matChk = document.getElementById("soil-chk-material_id");
  if (matChk) matChk.checked = false;
  const clearChk = document.getElementById("soil-clear-buried");
  if (clearChk) clearChk.checked = false;
  const gmSel = document.getElementById("soil-grade-mode");
  if (gmSel) gmSel.value = "none";
  onGradeModeChange();
  saveUiPrefs();
}

function scheduleBoxSoilStats() {
  if (soilBoxTimer) { clearTimeout(soilBoxTimer); soilBoxTimer = null; }
  const statsEl = document.getElementById("plan-soil-stats");
  if (!getActivePlanRegion()) return;
  if (!APP_CONFIG.server_mode) {
    if (statsEl) statsEl.textContent = "Start via --serve to inspect & edit soil state.";
    updateSoilApplyBtn();
    return;
  }
  if (statsEl) statsEl.textContent = "Inspecting soil in area...";
  soilBoxTimer = setTimeout(() => {
    soilBoxTimer = null;
    fetchBoxSoilStats();
  }, 120);
}

async function fetchBoxSoilStats() {
  const rp = getActivePlanRegionPayload();
  if (!rp || !APP_CONFIG.server_mode) return;
  const reqId = ++soilBoxReqId;
  const statsEl = document.getElementById("plan-soil-stats");
  try {
    const res = await fetch("/api/soil-box-stats", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(rp)
    });
    const data = await res.json();
    if (reqId !== soilBoxReqId) return;
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    renderBoxSoilStats(data);
  } catch (err) {
    if (reqId !== soilBoxReqId) return;
    if (statsEl) {
      statsEl.innerHTML = `<span style="color:var(--vermilion)">Failed to load soil stats: ${escHtml(err.message || String(err))}</span>`;
    }
  }
}

function formatMaterialSummary(mats) {
  if (!mats) return "—";
  let entries = [];
  if (Array.isArray(mats)) {
    for (const item of mats) {
      if (Array.isArray(item) && item.length >= 2) entries.push([item[0], Number(item[1])]);
      else if (item && typeof item === "object") entries.push([item.material_id ?? item.id ?? "?", Number(item.count ?? 0)]);
    }
  } else if (typeof mats === "object") {
    entries = Object.entries(mats).map(([k, v]) => [k, Number(v)]);
  }
  entries = entries.filter(([, cnt]) => Number.isFinite(cnt) && cnt > 0).sort((a, b) => b[1] - a[1]);
  if (!entries.length) return "—";
  const top = entries.slice(0, 4).map(([id, cnt]) => `${formatMaterialName(id)} × ${cnt}`).join(", ");
  return entries.length > 4 ? `${top}, +${entries.length - 4} more` : top;
}

function renderBoxSoilStats(data) {
  const statsEl = document.getElementById("plan-soil-stats");
  if (!statsEl) return;
  const fieldMap = data.fields || data.stats || data;
  const rowsHtml = SOIL_EDIT_META.map(m => {
    const st = fieldMap[m.key];
    if (!st || !Number.isFinite(Number(st.avg))) {
      return `<tr><td>${m.label}</td><td>—</td><td>—</td></tr>`;
    }
    const avg = Number(st.avg);
    const min = Number(st.min);
    const max = Number(st.max);
    const fmt = v => m.isInt ? String(Math.round(v)) : v.toFixed(m.digits);
    const chk = document.getElementById(`soil-chk-${m.key}`);
    const inp = document.getElementById(`soil-val-${m.key}`);
    if (chk && inp && !chk.checked) {
      inp.value = String(m.isInt ? Math.round(avg) : Number(avg.toFixed(m.digits)));
    }
    return `<tr><td>${m.label}</td><td>${fmt(avg)}</td><td>${fmt(min)}–${fmt(max)}</td></tr>`;
  }).join("");

  const buried = data.buried || {};
  const buriedCells = Number(buried.cells || 0);
  const buriedCntEl = document.getElementById("soil-buried-cnt");
  if (buriedCntEl) buriedCntEl.textContent = String(buriedCells);
  const buriedLayers = buried.total_layers ?? buried.layers ?? null;
  const buriedDepth = buried.total_depth_m ?? buried.max_depth_m ?? null;
  const buriedStr = buriedCells > 0
    ? `${buriedCells} cell(s)` +
      (buriedLayers != null ? `, ${buriedLayers} layer(s)` : "") +
      (buriedDepth != null ? `, ${Number(buriedDepth).toFixed(2)} m` : "")
    : "None";

  const matSummary = formatMaterialSummary(data.material_counts ?? data.material_ids);
  const matChk = document.getElementById("soil-chk-material_id");
  const matSel = document.getElementById("soil-val-material_id");
  if (matChk && matSel && !matChk.checked && data.material_counts && typeof data.material_counts === "object") {
    const sorted = Object.entries(data.material_counts)
      .map(([k, v]) => [Number(k), Number(v)])
      .filter(([id, cnt]) => Number.isInteger(id) && id >= 0 && id <= 6 && Number.isFinite(cnt) && cnt > 0)
      .sort((a, b) => b[1] - a[1]);
    if (sorted.length > 0) {
      matSel.value = String(sorted[0][0]);
    }
  }
  const t = data.tailings || {};
  const tailStr = t.cells > 0
    ? `${t.cells} cell(s), ${t.total_layers} layer(s), ${Number(t.total_volume_m3 || 0).toFixed(1)} m³ (max ${Number(t.max_thickness_m || 0).toFixed(2)} m)`
    : "None";

  statsEl.innerHTML =
    `<table class="soil-stats-tbl">` +
      `<thead><tr><th>Property</th><th>Avg</th><th>Min–Max</th></tr></thead>` +
      `<tbody>${rowsHtml}</tbody>` +
    `</table>` +
    `<div style="margin-top:4px;font-size:11px">` +
      `<div class="kv"><span class="k">Material Types</span><span class="v">${escHtml(matSummary)}</span></div>` +
      `<div class="kv"><span class="k">Washed Tailings</span><span class="v">${escHtml(tailStr)}</span></div>` +
      `<div class="kv"><span class="k">Buried Layers</span><span class="v">${escHtml(buriedStr)}</span></div>` +
    `</div>`;
  updateSoilApplyBtn();
}

function collectSoilEditRequest() {
  const statusEl = document.getElementById("soil-edit-status");
  const rp = getActivePlanRegionPayload();
  if (!rp) return null;
  const edits = {};
  const summaryParts = [];
  const matChk = document.getElementById("soil-chk-material_id");
  const matSel = document.getElementById("soil-val-material_id");
  if (matChk && matChk.checked && matSel) {
    const mid = parseInt(matSel.value, 10);
    if (Number.isInteger(mid) && mid >= 0 && mid <= 6) {
      edits.material_id = mid;
      summaryParts.push(`Material=${formatMaterialName(mid)}`);
    }
  }
  for (const m of SOIL_EDIT_META) {
    const chk = document.getElementById(`soil-chk-${m.key}`);
    const inp = document.getElementById(`soil-val-${m.key}`);
    if (!chk || !chk.checked || !inp) continue;
    const rawVal = parseFloat(inp.value);
    if (!Number.isFinite(rawVal)) {
      if (statusEl) {
        statusEl.style.color = "var(--vermilion)";
        statusEl.textContent = `Invalid numeric value for ${m.label}.`;
      }
      return null;
    }
    const clamped = Math.max(m.min, Math.min(m.max, m.isInt ? Math.round(rawVal) : rawVal));
    edits[m.key] = clamped;
    summaryParts.push(`${m.label}=${clamped}`);
  }
  const clearBuried = Boolean(document.getElementById("soil-clear-buried")?.checked);
  if (clearBuried) summaryParts.push("Clear buried layers");
  const gradeMode = document.getElementById("soil-grade-mode")?.value || "none";
  const rawBlend = parseFloat(document.getElementById("soil-edge-blend")?.value || "0");
  const edgeBlendM = (gradeMode !== "none" && Number.isFinite(rawBlend)) ? Math.max(0, Math.min(15, rawBlend)) : 0;
  const slopeDir = document.getElementById("soil-slope-dir")?.value || "north_south";
  const slopeAnchor = document.getElementById("soil-slope-anchor")?.value || "match_ends";
  const rawSlopeDeg = parseFloat(document.getElementById("soil-slope-angle")?.value || "6");
  const slopeAngleDeg = Number.isFinite(rawSlopeDeg) ? Math.max(0, Math.min(30, rawSlopeDeg)) : 6.0;
  if (gradeMode === "slope_fit") summaryParts.push(`Natural slope (${edgeBlendM} m blend)`);
  else if (gradeMode === "level_high") summaryParts.push(`Level to highest (${edgeBlendM} m blend)`);
  else if (gradeMode === "slope_ramp") {
    const dirTxt = { north_south: "N→S", south_north: "S→N", west_east: "W→E", east_west: "E→W" }[slopeDir] || slopeDir;
    const angTxt = slopeAnchor === "match_ends" ? "match ends" : `${slopeAngleDeg}° ${slopeAnchor}`;
    summaryParts.push(`Directional slope ${dirTxt} (${angTxt}, ${edgeBlendM} m blend)`);
  }
  if (!Object.keys(edits).length && !clearBuried && gradeMode === "none") return null;
  return {
    rp,
    edits,
    clearBuried,
    gradeMode,
    edgeBlendM,
    slopeDir,
    slopeAngleDeg,
    slopeAnchor,
    summaryParts,
    payload: {
      ...rp,
      edits,
      clear_buried_layers: clearBuried,
      grade_mode: gradeMode,
      edge_blend_m: edgeBlendM,
      level_to_high: gradeMode === "level_high",
      slope_dir: slopeDir,
      slope_angle_deg: slopeAngleDeg,
      slope_anchor: slopeAnchor,
    },
  };
}

function queueSoilEdit() {
  const req = collectSoilEditRequest();
  if (!req) return;
  queueOperation(
    "soil_edit",
    "Soil Edit",
    `Soil (${describeRegionPayload(req.rp)}): ${req.summaryParts.join(", ")}`,
    req.payload
  );
  const statusEl = document.getElementById("soil-edit-status");
  if (statusEl) { statusEl.style.color = "var(--cyan)"; statusEl.textContent = "Queued soil edit."; }
}

async function applySoilEditsInBox() {
  const statusEl = document.getElementById("soil-edit-status");
  const req = collectSoilEditRequest();
  if (!req) return;
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to edit soil.";
    return;
  }
  const { edits, clearBuried, gradeMode, summaryParts, payload } = req;
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const rewriteNote = (
    Object.prototype.hasOwnProperty.call(edits, "turf") ||
    Object.prototype.hasOwnProperty.call(edits, "material_id") ||
    clearBuried ||
    gradeMode !== "none"
  )
    ? " Note: modifying turf, material type, leveling, or buried layers updates fine tiles and rewrites the terrain section."
    : "";
  if (!window.confirm(`Apply soil edits (${summaryParts.join(", ")}) to ${describeRegionPayload(req.rp)} in ${targetSlot}? A backup will run first.${rewriteNote}`)) return;

  const btn = document.getElementById("btn-apply-soil");
  btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = "Running backup & applying soil edits...";
  showSaveBanner("saving", `Backing up & applying soil edits to ${targetSlot}...`);
  try {
    const res = await fetch("/api/soil-box-edit", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...payload, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    const edited = Number(data.edited_cells || 0);
    const blended = Number(data.blended_cells || 0);
    const blendNote = blended > 0 ? ` + ${blended} blend cell(s)` : "";
    const fineCnt = Number(data.fine_tiles_updated || 0);
    const fineNote = fineCnt > 0 ? `, ${fineCnt} fine tile(s)` : "";
    const resGradeMode = data.grade_mode || (data.level_to_high ? "level_high" : "none");
    const resBlendM = Number(data.edge_blend_m || 0);
    const skirtNote = resBlendM > 0 ? ` (${resBlendM} m skirt)` : "";
    let gradeNote = "";
    if (resGradeMode === "level_high" && data.target_height_m != null) {
      gradeNote = `, leveled to ${Number(data.target_height_m).toFixed(2)} m${skirtNote}`;
    } else if (resGradeMode === "slope_fit") {
      const slopeTxt = data.slope_deg != null ? ` (${Number(data.slope_deg).toFixed(1)}°)` : "";
      gradeNote = `, natural slope${slopeTxt}${skirtNote}`;
    } else if (resGradeMode === "slope_ramp") {
      const slopeTxt = data.slope_deg != null ? ` (${Number(data.slope_deg).toFixed(1)}°)` : "";
      gradeNote = `, directional slope${slopeTxt}${skirtNote}`;
    }
    const okMsg = edited > 0
      ? `Backup OK · Edited ${edited} cell(s)${blendNote}${fineNote}${gradeNote} in ${data.target_name || targetSlot}${commitTag(data.commit_seq)}`
      : `No cells modified in ${data.target_name || targetSlot}.`;
    syncCommitIndicators(data.commit_seq);
    editorLoaded = false;
    if (data.meta && data.blob_b64) {
      await loadGridPayload(data.meta, data.blob_b64, true);
      syncCommitIndicators(data.commit_seq);
      if (data.box_stats) {
        renderBoxSoilStats(data.box_stats);
      }
    } else {
      if (data.material_id_applied != null && Array.isArray(data.edited_grid_cells) && matArr) {
        const midApplied = Number(data.material_id_applied);
        for (const [gx, gz] of data.edited_grid_cells) {
          matArr[gz * W + gx] = midApplied;
        }
        renderBase();
      }
      if (data.box_stats) {
        renderBoxSoilStats(data.box_stats);
      }
      if (pin) {
        inspectPoint(pin[0], pin[1]);
      }
    }
    statusEl.style.color = edited > 0 ? "var(--ok)" : "var(--muted)";
    statusEl.textContent = edited > 0 ? `✓ ${okMsg}` : okMsg;
    showSaveBanner("done", okMsg);
    updateSoilApplyBtn();
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Soil edit failed: ${err.message}`;
    showSaveBanner("error", `Soil edit failed: ${err.message}`);
    updateSoilApplyBtn();
  }
}

function queueClearTailings() {
  const rp = getActivePlanRegionPayload();
  if (!rp || !lastPlanTailingsCells) return;
  queueOperation("clear_tailings", "Clear Tailings", `Clear tailings in ${describeRegionPayload(rp)} (${lastPlanTailingsCells} cells)`, rp);
  const st = document.getElementById("tailings-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued clear tailings (${lastPlanTailingsCells} cells).`; }
}

async function clearTailingsInBox() {
  const statusEl = document.getElementById("tailings-status");
  const rp = getActivePlanRegionPayload();
  if (!rp || !lastPlanTailingsCells) return;
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to clear tailings.";
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const tailCells = lastPlanTailingsCells;
  const tailM3 = lastPlanTailingsM3;
  if (!window.confirm(`Clear & flatten ${tailCells} tailings cell(s) (~${Math.round(tailM3).toLocaleString()} m³) in ${targetSlot} down to baseline terrain? A backup will run first.`)) return;

  const btn = document.getElementById("btn-clear-tailings");
  btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = `Running backup & clearing ${tailCells} tailings cell(s)...`;
  showSaveBanner("saving", `Backing up & clearing ${tailCells} tailings cell(s) in ${targetSlot}...`);
  try {
    const res = await fetch("/api/clear-tailings", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...rp, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    const cleared = Number(data.cleared_cells || 0);
    const okMsg = cleared > 0
      ? `Backup OK · Cleared ${cleared} cell(s) (${Number(data.removed_tailings_m3 || 0).toFixed(1)} m³ tailings, ${Number(data.flattened_volume_m3 || 0).toFixed(1)} m³ flattened, ${data.removed_layers || 0} layer(s)) in ${data.target_name || targetSlot}${commitTag(data.commit_seq)}`
      : `No tailings cells cleared in ${data.target_name || targetSlot}.`;
    syncCommitIndicators(data.commit_seq);
    editorLoaded = false;
    if (data.meta && data.blob_b64) {
      await loadGridPayload(data.meta, data.blob_b64, true);
    }
    syncCommitIndicators(data.commit_seq);
    if (data.box_stats) {
      renderBoxSoilStats(data.box_stats);
    }
    statusEl.style.color = cleared > 0 ? "var(--ok)" : "var(--muted)";
    statusEl.textContent = cleared > 0 ? `✓ ${okMsg}` : okMsg;
    showSaveBanner("done", okMsg);
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Clear tailings failed: ${err.message}`;
    showSaveBanner("error", `Clear tailings failed: ${err.message}`);
    if (btn) btn.disabled = (lastPlanTailingsCells === 0 || !APP_CONFIG.server_mode);
  }
}

function queueDrainWater() {
  const rp = getActivePlanRegionPayload();
  if (!rp || !lastPlanWetCells) return;
  queueOperation("drain_water", "Drain Water", `Drain water in ${describeRegionPayload(rp)} (${lastPlanWetCells} cells)`, rp);
  const st = document.getElementById("drain-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued drain water (${lastPlanWetCells} cells).`; }
}

async function drainWaterInBox() {
  const statusEl = document.getElementById("drain-status");
  const rp = getActivePlanRegionPayload();
  if (!rp || !lastPlanWetCells) return;
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to drain water.";
    return;
  }
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const wetCells = lastPlanWetCells;
  if (!window.confirm(`Drain ${wetCells} wet cell(s) from ${targetSlot}? A backup will run first.`)) return;

  const btn = document.getElementById("btn-drain-water");
  btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = `Running backup & draining ${wetCells} cell(s)...`;
  showSaveBanner("saving", `Backing up & draining ${wetCells} wet cell(s) in ${targetSlot}...`);
  try {
    const res = await fetch("/api/drain-water", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...rp, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    for (const [gx, gz] of (data.drained_grid_cells || [])) {
      waterD[gz * W + gx] = 0;
    }
    syncCommitIndicators(data.commit_seq);
    editorLoaded = false;
    renderBase();
    computePlan();
    const okMsg = data.drained_cells > 0
      ? `Backup OK · Drained ${data.drained_cells} cell(s) (${data.drained_m3} m³) in ${data.target_name}${commitTag(data.commit_seq)}`
      : `No wet cells found in ${data.target_name}.`;
    statusEl.style.color = data.drained_cells > 0 ? "var(--ok)" : "var(--muted)";
    statusEl.textContent = data.drained_cells > 0 ? `✓ ${okMsg}` : okMsg;
    showSaveBanner("done", okMsg);
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Drain failed: ${err.message}`;
    showSaveBanner("error", `Drain water failed: ${err.message}`);
    btn.disabled = lastPlanWetCells === 0;
  }
}

function getWidestSelectedMachineWidth() {
  const vehs = META.vehicles || [];
  let maxW = 0;
  for (const idx of roadSelectedVehicles) {
    const v = vehs[idx];
    if (v) maxW = Math.max(maxW, Number(v.width_m || 3.0));
  }
  return maxW;
}

function getLongestSelectedMachineLength() {
  const vehs = META.vehicles || [];
  let maxL = 0;
  for (const idx of roadSelectedVehicles) {
    const v = vehs[idx];
    if (v) maxL = Math.max(maxL, Number(v.length_m || 7.5));
  }
  return maxL;
}

function selectDefaultRoadMachine(vehs) {
  roadSelectedVehicles.clear();
  let bestIdx = -1, bestScore = -1;
  vehs.forEach((v, i) => {
    const w = Number(v.width_m || 3.0);
    const m = (v.model || "").toLowerCase();
    const isHaulOrGrader = /^(dt-|ah-|mg-|wl-|dz-|ex-)/.test(m);
    const score = (v.active ? 100 : 0) + (isHaulOrGrader ? 20 : 0) + w;
    if (score > bestScore) { bestScore = score; bestIdx = i; }
  });
  if (bestIdx >= 0) roadSelectedVehicles.add(bestIdx);
}

function populateRoadMachineList(resetSelection = false) {
  const listEl = document.getElementById("road-machine-list");
  if (!listEl) return;
  const vehs = META.vehicles || [];
  if (savedRoadMachineKeys !== null) {
    const keys = savedRoadMachineKeys;
    savedRoadMachineKeys = null;
    roadSelectedVehicles.clear();
    const used = new Set();
    const unmatched = [];
    for (const key of keys) {
      const idx = vehs.findIndex((v, i) => !used.has(i) && getVehiclePrefKey(v, i) === key);
      if (idx >= 0) {
        used.add(idx);
        roadSelectedVehicles.add(idx);
      } else {
        unmatched.push(key);
      }
    }
    for (const key of unmatched) {
      const pipeIdx = key.indexOf("|");
      const mnKey = pipeIdx >= 0 ? key.slice(pipeIdx + 1) : key;
      const idx = vehs.findIndex((v, i) => !used.has(i) && getVehicleModelNameKey(v) === mnKey);
      if (idx >= 0) {
        used.add(idx);
        roadSelectedVehicles.add(idx);
      }
    }
    if (keys.length > 0 && roadSelectedVehicles.size === 0 && vehs.length > 0) {
      selectDefaultRoadMachine(vehs);
    }
  } else if (resetSelection || (roadSelectedVehicles.size === 0 && vehs.length > 0)) {
    selectDefaultRoadMachine(vehs);
  } else {
    for (const idx of Array.from(roadSelectedVehicles)) {
      if (idx < 0 || idx >= vehs.length) roadSelectedVehicles.delete(idx);
    }
  }
  if (!vehs.length) {
    listEl.innerHTML = `<div style="font-size:11px;color:var(--muted)">No vehicles in save.</div>`;
  } else {
    listEl.innerHTML = vehs.map((v, i) => {
      const chk = roadSelectedVehicles.has(i) ? "checked" : "";
      return `<div class="road-machine-item">` +
        `<label title="${escHtml(v.name)} (${escHtml(v.model)})">` +
          `<input type="checkbox" id="road-veh-${i}" ${chk} onchange="onRoadMachineToggle(${i}, this.checked)" />` +
          `<span class="name">${escHtml(v.name)}</span>` +
        `</label>` +
        `<span style="color:var(--muted);flex-shrink:0">${Number(v.width_m || 3.0).toFixed(1)}m</span>` +
      `</div>`;
    }).join("");
  }
  if (!roadWidthManual) recalcRoadWidthFromMachines();
}

function onRoadMachineToggle(idx, checked) {
  if (checked) roadSelectedVehicles.add(idx);
  else roadSelectedVehicles.delete(idx);
  roadWidthManual = false;
  recalcRoadWidthFromMachines();
  updateRoadPreview();
  saveUiPrefs();
}

function selectRoadMachines(which) {
  const vehs = META.vehicles || [];
  roadSelectedVehicles.clear();
  if (which === "all") {
    vehs.forEach((_, i) => roadSelectedVehicles.add(i));
  } else if (which === "widest" && vehs.length > 0) {
    let bestIdx = 0, bestW = -1;
    vehs.forEach((v, i) => {
      const w = Number(v.width_m || 3.0);
      if (w > bestW) { bestW = w; bestIdx = i; }
    });
    roadSelectedVehicles.add(bestIdx);
  }
  roadWidthManual = false;
  populateRoadMachineList(false);
  updateRoadPreview();
  saveUiPrefs();
}

function recalcRoadWidthFromMachines() {
  const widthEl = document.getElementById("road-width");
  if (!widthEl) return;
  const maxW = getWidestSelectedMachineWidth();
  const clearM = Math.max(0, parseFloat(document.getElementById("road-clearance")?.value || "1.5") || 0);
  if (maxW > 0) {
    const raw = maxW + 2 * clearM;
    const rounded = Math.max(3, Math.min(40, Math.ceil(raw * 2) / 2));
    widthEl.value = String(rounded);
  }
}

function onRoadClearanceOrMachinesChange() {
  roadWidthManual = false;
  recalcRoadWidthFromMachines();
  saveActiveBranchControls();
  updateRoadPreview();
  saveUiPrefs();
}

function onRoadWidthManualInput() {
  roadWidthManual = true;
  saveActiveBranchControls();
  updateRoadPreview();
  saveUiPrefs();
}

function onRoadBranchControlChange() {
  saveActiveBranchControls();
  updateRoadPreview();
}

function onRoadProfileChange() {
  const rm = document.getElementById("road-mode")?.value || "constant_grade";
  const lvl = document.getElementById("road-level-controls");
  const pln = document.getElementById("road-planned-controls");
  if (lvl) lvl.style.display = rm === "level_flat" ? "flex" : "none";
  if (pln) pln.style.display = rm === "planned_slope" ? "flex" : "none";
  saveActiveBranchControls();
  updateRoadPreview();
}

function createRoadBranch(name, parentBranch = null, baseBr = null) {
  const src = baseBr || roadBranches[activeRoadIdx] || {};
  return {
    name,
    waypoints: [],
    parentBranch,
    attachStart: parentBranch !== null,
    endParentBranch: null,
    attachEnd: false,
    roadWidthM: Number(src.roadWidthM || parseFloat(document.getElementById("road-width")?.value || "7") || 7),
    curveMode: src.curveMode || document.getElementById("road-curve-mode")?.value || "smooth",
    roadMode: src.roadMode || document.getElementById("road-mode")?.value || "constant_grade",
    maxSlopeDeg: Number(src.maxSlopeDeg != null ? src.maxSlopeDeg : (parseFloat(document.getElementById("road-max-slope")?.value || "6") || 6)),
    plannedSlopeDeg: Number(src.plannedSlopeDeg != null ? src.plannedSlopeDeg : (parseFloat(document.getElementById("road-planned-slope")?.value || "0") || 0)),
    levelAnchor: src.levelAnchor || document.getElementById("road-level-anchor")?.value || "high",
  };
}

function syncActiveRoadRef() {
  if (!roadBranches.length) {
    roadBranches = [createRoadBranch("Main", null)];
    activeRoadIdx = 0;
  }
  if (activeRoadIdx < 0 || activeRoadIdx >= roadBranches.length) activeRoadIdx = 0;
  roadPoints = roadBranches[activeRoadIdx].waypoints;
}

function saveActiveBranchControls() {
  const br = roadBranches[activeRoadIdx];
  if (!br) return;
  const cm = document.getElementById("road-curve-mode");
  const rw = document.getElementById("road-width");
  const rm = document.getElementById("road-mode");
  const ms = document.getElementById("road-max-slope");
  const ps = document.getElementById("road-planned-slope");
  const la = document.getElementById("road-level-anchor");
  if (cm) br.curveMode = cm.value || "smooth";
  if (rw) br.roadWidthM = Math.max(3, Math.min(40, parseFloat(rw.value || "7") || 7));
  if (rm) br.roadMode = rm.value || "constant_grade";
  if (ms) br.maxSlopeDeg = parseFloat(ms.value || "6") || 6;
  if (ps) br.plannedSlopeDeg = parseFloat(ps.value || "0") || 0;
  if (la) br.levelAnchor = la.value || "high";
}

function loadActiveBranchControls() {
  const br = roadBranches[activeRoadIdx];
  if (!br) return;
  const cm = document.getElementById("road-curve-mode");
  const rw = document.getElementById("road-width");
  const rm = document.getElementById("road-mode");
  const ms = document.getElementById("road-max-slope");
  const ps = document.getElementById("road-planned-slope");
  const la = document.getElementById("road-level-anchor");
  if (cm) cm.value = br.curveMode || "smooth";
  if (rw) rw.value = String(br.roadWidthM || 7);
  if (rm) rm.value = br.roadMode || "constant_grade";
  if (ms) ms.value = String(br.maxSlopeDeg != null ? br.maxSlopeDeg : 6);
  if (ps) ps.value = String(br.plannedSlopeDeg != null ? br.plannedSlopeDeg : 0);
  if (la) la.value = br.levelAnchor || "high";
  const lvl = document.getElementById("road-level-controls");
  const pln = document.getElementById("road-planned-controls");
  if (lvl) lvl.style.display = br.roadMode === "level_flat" ? "flex" : "none";
  if (pln) pln.style.display = br.roadMode === "planned_slope" ? "flex" : "none";
}

function renderRoadBranchesBar() {
  const bar = document.getElementById("road-branches-bar");
  if (!bar) return;
  const mainReady = roadBranches[0] && roadBranches[0].waypoints.length >= 2;
  const pills = roadBranches.map((br, i) => {
    const cls = i === activeRoadIdx ? "road-branch-pill active" : "road-branch-pill";
    const delBtn = i > 0
      ? `<button type="button" class="br-del" title="Delete ${br.name}" onclick="event.stopPropagation(); deleteRoadBranch(${i})">×</button>`
      : "";
    return `<button type="button" class="${cls}" onclick="selectRoadBranch(${i})">${br.name} (${br.waypoints.length})${delBtn}</button>`;
  }).join("");
  bar.innerHTML = pills +
    `<button type="button" class="road-branch-add" onclick="addRoadBranch()" ${mainReady ? "" : "disabled"} title="Add a branch road snapped off Main or another branch">+ Branch</button>`;
}

function selectRoadBranch(idx) {
  if (idx < 0 || idx >= roadBranches.length) return;
  saveActiveBranchControls();
  activeRoadIdx = idx;
  roadDragIdx = null;
  syncActiveRoadRef();
  loadActiveBranchControls();
  updateRoadPreview();
}

function addRoadBranch() {
  if (!roadBranches[0] || roadBranches[0].waypoints.length < 2) return;
  saveActiveBranchControls();
  const baseBr = roadBranches[activeRoadIdx];
  const nextNum = roadBranches.length;
  roadBranches.push(createRoadBranch(`Branch ${nextNum}`, null, baseBr));
  activeRoadIdx = roadBranches.length - 1;
  roadDragIdx = null;
  syncActiveRoadRef();
  loadActiveBranchControls();
  updateRoadPreview();
}

function deleteRoadBranch(idx) {
  if (idx <= 0 || idx >= roadBranches.length) return;
  roadBranches.splice(idx, 1);
  // Adjust or detach child branch references
  for (let i = 1; i < roadBranches.length; i++) {
    const br = roadBranches[i];
    if (br.parentBranch === idx) { br.parentBranch = null; br.attachStart = false; }
    else if (br.parentBranch !== null && br.parentBranch > idx) br.parentBranch -= 1;
    if (br.endParentBranch === idx) { br.endParentBranch = null; br.attachEnd = false; }
    else if (br.endParentBranch !== null && br.endParentBranch > idx) br.endParentBranch -= 1;
    br.name = `Branch ${i}`;
  }
  if (activeRoadIdx >= roadBranches.length) activeRoadIdx = roadBranches.length - 1;
  else if (activeRoadIdx > idx) activeRoadIdx -= 1;
  roadDragIdx = null;
  syncActiveRoadRef();
  loadActiveBranchControls();
  updateRoadPreview();
}

function projectPointOntoRoadCenterline(gx, gz, branchIdx) {
  const br = roadBranches[branchIdx];
  if (!br || br.waypoints.length < 2) return null;
  const cl = sampleRoadCenterline(br.waypoints, br.curveMode || "smooth");
  const pts = cl.samples;
  if (pts.length < 2) return null;
  let bestD2 = Infinity;
  let bestGx = gx, bestGz = gz, bestS = 0;
  for (let k = 0; k < pts.length - 1; k++) {
    const a = pts[k], b = pts[k + 1];
    const dx = b.gx - a.gx, dz = b.gz - a.gz;
    const len2 = dx * dx + dz * dz;
    const t = len2 > 1e-9 ? Math.max(0, Math.min(1, ((gx - a.gx) * dx + (gz - a.gz) * dz) / len2)) : 0;
    const px = a.gx + dx * t, pz = a.gz + dz * t;
    const d2 = (gx - px) * (gx - px) + (gz - pz) * (gz - pz);
    if (d2 < bestD2) {
      bestD2 = d2;
      bestGx = px; bestGz = pz;
      bestS = a.dist + t * (b.dist - a.dist);
    }
  }
  return { gx: bestGx, gz: bestGz, s: bestS, distM: Math.sqrt(bestD2) * CELL };
}

function hitTestOtherRoad(clientX, clientY, maxIdxExclusive = roadBranches.length, excludeIdx = -1, pxTol = 18) {
  const rect = mapCanvas.getBoundingClientRect();
  const px = clientX - rect.left, py = clientY - rect.top;
  let best = null;
  let bestPx = Infinity;
  const upper = Math.min(maxIdxExclusive, roadBranches.length);
  for (let bi = 0; bi < upper; bi++) {
    if (bi === excludeIdx) continue;
    const br = roadBranches[bi];
    if (!br || br.waypoints.length < 2) continue;
    const cl = sampleRoadCenterline(br.waypoints, br.curveMode || "smooth");
    if (cl.samples.length < 2) continue;
    const halfPx = 0.5 * (br.roadWidthM / CELL) * zoom;
    const tol = Math.max(pxTol, halfPx + 4);
    let prevS = gridToScreen(cl.samples[0].gx, cl.samples[0].gz);
    for (let k = 1; k < cl.samples.length; k++) {
      const curS = gridToScreen(cl.samples[k].gx, cl.samples[k].gz);
      const dx = curS[0] - prevS[0], dy = curS[1] - prevS[1];
      const len2 = dx * dx + dy * dy;
      const t = len2 > 1e-6 ? Math.max(0, Math.min(1, ((px - prevS[0]) * dx + (py - prevS[1]) * dy) / len2)) : 0;
      const d = Math.hypot(px - (prevS[0] + dx * t), py - (prevS[1] + dy * t));
      if (d <= tol && d < bestPx) {
        const a = cl.samples[k - 1], b = cl.samples[k];
        bestPx = d;
        best = {
          branchIdx: bi,
          gx: a.gx + (b.gx - a.gx) * t,
          gz: a.gz + (b.gz - a.gz) * t,
          s: a.dist + t * (b.dist - a.dist),
        };
      }
      prevS = curS;
    }
  }
  return best;
}

function resnapChildBranches(changedIdx = 0) {
  for (let i = Math.max(1, changedIdx + 1); i < roadBranches.length; i++) {
    const br = roadBranches[i];
    if (br.attachStart && br.parentBranch !== null && br.parentBranch >= changedIdx && br.waypoints.length >= 1) {
      const proj = projectPointOntoRoadCenterline(br.waypoints[0][0], br.waypoints[0][1], br.parentBranch);
      if (proj) br.waypoints[0] = [proj.gx, proj.gz];
    }
    if (br.attachEnd && br.endParentBranch !== null && br.endParentBranch >= changedIdx && br.waypoints.length >= 2) {
      const li = br.waypoints.length - 1;
      const proj = projectPointOntoRoadCenterline(br.waypoints[li][0], br.waypoints[li][1], br.endParentBranch);
      if (proj) br.waypoints[li] = [proj.gx, proj.gz];
    }
  }
}

function samplePlannedHeightAtS(profileSamples, plannedHeights, sVal) {
  if (!profileSamples.length || !plannedHeights.length) return 0;
  if (sVal <= 0) return plannedHeights[0];
  const last = profileSamples.length - 1;
  if (sVal >= profileSamples[last].dist) return plannedHeights[last];
  for (let k = 1; k <= last; k++) {
    if (profileSamples[k].dist >= sVal) {
      const s0 = profileSamples[k - 1].dist, s1 = profileSamples[k].dist;
      const t = s1 > s0 + 1e-6 ? (sVal - s0) / (s1 - s0) : 0;
      return plannedHeights[k - 1] + t * (plannedHeights[k] - plannedHeights[k - 1]);
    }
  }
  return plannedHeights[last];
}

function evalRoadNetworkProfiles() {
  const blendM = Math.max(0, Math.min(15, parseFloat(document.getElementById("road-blend")?.value || "4") || 0));
  const results = [];
  for (let bi = 0; bi < roadBranches.length; bi++) {
    const br = roadBranches[bi];
    if (!br || br.waypoints.length < 2) {
      results.push(null);
      continue;
    }
    const cl = sampleRoadCenterline(br.waypoints, br.curveMode || "smooth");
    const samples = cl.samples.map(pt => {
      const info = cellInfo(pt.gx, pt.gz);
      info.gx = pt.gx; info.gz = pt.gz; info.wx = pt.wx; info.wz = pt.wz; info.dist = pt.dist;
      return info;
    });
    const wpHeights = br.waypoints.map(([gx, gz]) => cellInfo(gx, gz).ch);
    let startAttachInfo = null;
    let endAttachInfo = null;
    if (br.attachStart && br.parentBranch !== null && results[br.parentBranch]) {
      const pRes = results[br.parentBranch];
      const proj = projectPointOntoRoadCenterline(br.waypoints[0][0], br.waypoints[0][1], br.parentBranch);
      if (proj) {
        wpHeights[0] = samplePlannedHeightAtS(pRes.samples, pRes.planned, proj.s);
        startAttachInfo = { parentName: roadBranches[br.parentBranch].name, s: proj.s, h: wpHeights[0] };
      }
    }
    if (br.attachEnd && br.endParentBranch !== null && results[br.endParentBranch]) {
      const pRes = results[br.endParentBranch];
      const li = br.waypoints.length - 1;
      const proj = projectPointOntoRoadCenterline(br.waypoints[li][0], br.waypoints[li][1], br.endParentBranch);
      if (proj) {
        wpHeights[li] = samplePlannedHeightAtS(pRes.samples, pRes.planned, proj.s);
        endAttachInfo = { parentName: roadBranches[br.endParentBranch].name, s: proj.s, h: wpHeights[li] };
      }
    }
    const planned = evalRoadProfileHeights(
      samples, br.roadMode, br.maxSlopeDeg, br.plannedSlopeDeg, br.levelAnchor, cl.waypointS, wpHeights
    );
    samples.forEach((s, idx) => { s.plannedH = planned[idx]; });
    let peakGrade = 0;
    for (let k = 1; k < samples.length; k++) {
      const ds = samples[k].dist - samples[k - 1].dist;
      if (ds > 1e-4) peakGrade = Math.max(peakGrade, Math.abs(samples[k].plannedH - samples[k - 1].plannedH) / ds);
    }
    results.push({ cl, samples, planned, peakGrade, startAttachInfo, endAttachInfo, blendM });
  }
  return results;
}

function renderRoadWaypointsList() {
  const listEl = document.getElementById("road-waypoints-list");
  if (!listEl) return;
  if (!roadPoints.length) {
    listEl.innerHTML = `<div style="font-size:11px;color:var(--muted);padding:2px">No waypoints yet.</div>`;
    return;
  }
  const n = roadPoints.length;
  listEl.innerHTML = roadPoints.map(([gx, gz], i) => {
    const [wx, wz] = gridToWorld(gx, gz);
    const info = cellInfo(gx, gz);
    const badgeCls = i === 0 ? "start" : (i === n - 1 && n > 1 ? "end" : "");
    const wxStr = (Math.round(wx * 10) / 10).toString();
    const wzStr = (Math.round(wz * 10) / 10).toString();
    return `<div class="road-wp-row">` +
      `<span class="road-wp-badge ${badgeCls}">${i + 1}</span>` +
      `<input type="number" step="0.5" value="${wxStr}" title="P${i + 1} X (m)" onchange="updateRoadWaypointCoord(${i}, 0, this.value)" />` +
      `<input type="number" step="0.5" value="${wzStr}" title="P${i + 1} Z (m)" onchange="updateRoadWaypointCoord(${i}, 1, this.value)" />` +
      `<span class="road-wp-elev" id="road-wp-elev-${i}">${info.ch.toFixed(1)}m</span>` +
      `<button type="button" class="road-wp-del" onclick="removeRoadPoint(${i})" title="Remove P${i + 1}">×</button>` +
    `</div>`;
  }).join("");
}

function updateRoadWaypointCoord(idx, axis, valStr) {
  if (idx < 0 || idx >= roadPoints.length) return;
  const num = parseFloat(valStr);
  if (!Number.isFinite(num)) { renderRoadWaypointsList(); return; }
  const [curWx, curWz] = gridToWorld(roadPoints[idx][0], roadPoints[idx][1]);
  const wx = axis === 0 ? num : curWx;
  const wz = axis === 1 ? num : curWz;
  const [gx, gz] = worldToGrid(wx, wz);
  let ngx = Math.max(0, Math.min(W - 1, gx));
  let ngz = Math.max(0, Math.min(W - 1, gz));
  const br = roadBranches[activeRoadIdx];
  if (idx === 0 && br.attachStart && br.parentBranch !== null) {
    const proj = projectPointOntoRoadCenterline(ngx, ngz, br.parentBranch);
    if (proj) { ngx = proj.gx; ngz = proj.gz; }
  } else if (idx === roadPoints.length - 1 && roadPoints.length > 1 && br.attachEnd && br.endParentBranch !== null) {
    const proj = projectPointOntoRoadCenterline(ngx, ngz, br.endParentBranch);
    if (proj) { ngx = proj.gx; ngz = proj.gz; }
  }
  roadPoints[idx] = [ngx, ngz];
  resnapChildBranches(activeRoadIdx);
  updateRoadPreview(false);
}

function removeRoadPoint(idx) {
  if (idx < 0 || idx >= roadPoints.length) return;
  const br = roadBranches[activeRoadIdx];
  roadPoints.splice(idx, 1);
  if (idx === 0 && br.attachStart) { br.attachStart = false; br.parentBranch = null; }
  if (idx === roadPoints.length && br.attachEnd) { br.attachEnd = false; br.endParentBranch = null; }
  roadDragIdx = null;
  resnapChildBranches(activeRoadIdx);
  updateRoadPreview();
}

function undoRoadPoint() {
  if (!roadPoints.length) return;
  const br = roadBranches[activeRoadIdx];
  if (roadPoints.length === 1 && br.attachStart) { br.attachStart = false; br.parentBranch = null; }
  if (roadPoints.length >= 2 && br.attachEnd) { br.attachEnd = false; br.endParentBranch = null; }
  roadPoints.pop();
  roadDragIdx = null;
  resnapChildBranches(activeRoadIdx);
  updateRoadPreview();
}

function reverseRoadPoints() {
  if (roadPoints.length < 2) return;
  const br = roadBranches[activeRoadIdx];
  roadPoints.reverse();
  const tmpA = br.attachStart, tmpP = br.parentBranch;
  br.attachStart = br.attachEnd; br.parentBranch = br.endParentBranch;
  br.attachEnd = tmpA; br.endParentBranch = tmpP;
  roadDragIdx = null;
  resnapChildBranches(activeRoadIdx);
  updateRoadPreview();
}

function clearRoad() {
  roadBranches = [createRoadBranch("Main", null)];
  activeRoadIdx = 0;
  syncActiveRoadRef();
  roadDragIdx = null;
  sliceWaypoints = [];
  renderRoadBranchesBar();
  renderRoadWaypointsList();
  const sumEl = document.getElementById("road-summary");
  if (sumEl) sumEl.textContent = "Click two or more waypoints on the map to lay out a road.";
  const stEl = document.getElementById("road-status");
  if (stEl) stEl.textContent = "";
  const btn = document.getElementById("btn-build-road");
  if (btn) btn.disabled = true;
  if (mode !== "road") {
    const card = document.getElementById("road-card");
    if (card) card.style.display = "none";
  } else {
    sliceSamples = [];
    document.getElementById("slice-panel").classList.remove("open");
    resizeCanvas();
  }
  drawOverlay();
}

function sampleRoadCenterline(pointsGrid, curveMode = "smooth") {
  const n = pointsGrid ? pointsGrid.length : 0;
  if (n < 2) {
    return {
      samples: [],
      waypointS: n === 1 ? [0] : [],
      lengthM: 0,
      minTurnRadiusM: null,
    };
  }
  const isSmooth = curveMode !== "segmented";
  const samples = [];
  const waypointS = [0];
  let totalDist = 0;

  const evalCentripetalCatmullRom = (p0, p1, p2, p3, u) => {
    const knotDist = (a, b) => Math.max(1e-4, Math.sqrt(Math.hypot(b[0] - a[0], b[1] - a[1])));
    const t0 = 0;
    const t1 = t0 + knotDist(p0, p1);
    const t2 = t1 + knotDist(p1, p2);
    const t3 = t2 + knotDist(p2, p3);
    const tv = t1 + u * (t2 - t1);
    const lerpPt = (a, b, ta, tb) => {
      const d = tb - ta;
      if (Math.abs(d) < 1e-9) return [a[0], a[1]];
      const w0 = (tb - tv) / d, w1 = (tv - ta) / d;
      return [a[0] * w0 + b[0] * w1, a[1] * w0 + b[1] * w1];
    };
    const A1 = lerpPt(p0, p1, t0, t1);
    const A2 = lerpPt(p1, p2, t1, t2);
    const A3 = lerpPt(p2, p3, t2, t3);
    const B1 = lerpPt(A1, A2, t0, t2);
    const B2 = lerpPt(A2, A3, t1, t3);
    return lerpPt(B1, B2, t1, t2);
  };

  const pushSample = (gx, gz, segIdx) => {
    if (samples.length > 0) {
      const prev = samples[samples.length - 1];
      totalDist += Math.hypot(gx - prev.gx, gz - prev.gz) * CELL;
    }
    const [wx, wz] = gridToWorld(gx, gz);
    samples.push({ gx, gz, wx, wz, dist: totalDist, segIdx });
  };

  for (let i = 0; i < n - 1; i++) {
    const p1 = pointsGrid[i];
    const p2 = pointsGrid[i + 1];
    const chordM = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]) * CELL;

    if (!isSmooth) {
      const steps = Math.max(2, Math.ceil(chordM / 0.75));
      for (let s = (i === 0 ? 0 : 1); s <= steps; s++) {
        const u = s / steps;
        pushSample(p1[0] + (p2[0] - p1[0]) * u, p1[1] + (p2[1] - p1[1]) * u, i);
      }
      waypointS.push(totalDist);
    } else {
      const p0 = i > 0 ? pointsGrid[i - 1] : [2 * p1[0] - p2[0], 2 * p1[1] - p2[1]];
      const p3 = i + 2 < n ? pointsGrid[i + 2] : [2 * p2[0] - p1[0], 2 * p2[1] - p1[1]];
      // Estimate curve arc speed to guarantee every step <= 0.75 m even on tight bends
      const preK = Math.max(10, Math.ceil(chordM / 0.72));
      let maxStepM = 0;
      let prevPt = p1;
      for (let k = 1; k <= preK; k++) {
        const pt = evalCentripetalCatmullRom(p0, p1, p2, p3, k / preK);
        const stepM = Math.hypot(pt[0] - prevPt[0], pt[1] - prevPt[1]) * CELL;
        if (stepM > maxStepM) maxStepM = stepM;
        prevPt = pt;
      }
      const steps = Math.max(4, Math.ceil((maxStepM * preK) / 0.72));
      for (let s = (i === 0 ? 0 : 1); s <= steps; s++) {
        const u = s / steps;
        const pt = s === 0 ? p1 : (s === steps ? p2 : evalCentripetalCatmullRom(p0, p1, p2, p3, u));
        pushSample(pt[0], pt[1], i);
      }
      waypointS.push(totalDist);
    }
  }

  let minTurnRadiusM = null;
  if (isSmooth && n >= 3 && samples.length >= 3) {
    let minR = Infinity;
    for (let k = 1; k < samples.length - 1; k++) {
      const A = samples[k - 1], B = samples[k], C = samples[k + 1];
      const a = Math.hypot(B.wx - A.wx, B.wz - A.wz);
      const b = Math.hypot(C.wx - B.wx, C.wz - B.wz);
      const c = Math.hypot(C.wx - A.wx, C.wz - A.wz);
      if (a < 1e-3 || b < 1e-3 || c < 1e-3) continue;
      const area2 = Math.abs((B.wx - A.wx) * (C.wz - A.wz) - (B.wz - A.wz) * (C.wx - A.wx));
      if (area2 > 1e-5 * a * b) {
        const r = (a * b * c) / (2 * area2);
        if (r < minR) minR = r;
      }
    }
    if (Number.isFinite(minR)) minTurnRadiusM = minR;
  }

  return { samples, waypointS, lengthM: totalDist, minTurnRadiusM };
}

function evalRoadProfileHeights(samples, roadMode, maxSlopeDeg, plannedSlopeDeg, levelAnchor, waypointS = null, wpHeights = null) {
  if (!samples.length) return [];
  const L = samples[samples.length - 1].dist;
  const hA = wpHeights && wpHeights.length ? wpHeights[0] : samples[0].ch;
  const hB = wpHeights && wpHeights.length ? wpHeights[wpHeights.length - 1] : samples[samples.length - 1].ch;
  if (L <= 1e-4) return samples.map(() => hA);
  if (roadMode === "planned_slope") {
    const clampedPlan = Math.max(-20, Math.min(20, plannedSlopeDeg || 0));
    const slope = Math.tan(clampedPlan * Math.PI / 180);
    return samples.map(s => hA + slope * s.dist);
  }
  if (roadMode === "level_flat") {
    const clampedMax = Math.max(1, Math.min(20, maxSlopeDeg || 6));
    const maxG = Math.tan(clampedMax * Math.PI / 180);
    const hTarget = levelAnchor === "avg" ? 0.5 * (hA + hB) : Math.max(hA, hB);
    return samples.map(s => {
      const d = s.dist;
      const lo = Math.max(hA - d * maxG, hB - (L - d) * maxG);
      const hi = Math.min(hA + d * maxG, hB + (L - d) * maxG);
      return lo <= hi
        ? Math.max(lo, Math.min(hi, hTarget))
        : hA + (hB - hA) * (d / L);
    });
  }
  if (roadMode === "waypoint_grades" && waypointS && wpHeights && waypointS.length >= 2 && wpHeights.length === waypointS.length) {
    const wn = waypointS.length;
    const raw = new Array(samples.length);
    let span = 0;
    for (let i = 0; i < samples.length; i++) {
      const d = samples[i].dist;
      while (span < wn - 2 && d > waypointS[span + 1]) span++;
      const s0 = waypointS[span], s1 = waypointS[span + 1];
      const sl = s1 - s0;
      const t = sl > 1e-6 ? Math.max(0, Math.min(1, (d - s0) / sl)) : 0;
      raw[i] = wpHeights[span] + t * (wpHeights[span + 1] - wpHeights[span]);
    }
    let minSpanM = Infinity;
    for (let j = 0; j < wn - 1; j++) {
      const sp = waypointS[j + 1] - waypointS[j];
      if (sp > 1e-4 && sp < minSpanM) minSpanM = sp;
    }
    const winM = Number.isFinite(minSpanM) ? Math.min(6.0, 0.25 * minSpanM) : 0;
    if (winM > 1e-3 && samples.length >= 3) {
      const smoothed = new Array(samples.length);
      smoothed[0] = wpHeights[0];
      smoothed[samples.length - 1] = wpHeights[wn - 1];
      let lo = 0, hi = 0, sum = 0;
      for (let i = 1; i < samples.length - 1; i++) {
        const d = samples[i].dist;
        while (hi < samples.length && samples[hi].dist <= d + winM) { sum += raw[hi]; hi++; }
        while (lo < hi && samples[lo].dist < d - winM) { sum -= raw[lo]; lo++; }
        const cnt = hi - lo;
        smoothed[i] = cnt > 0 ? sum / cnt : raw[i];
      }
      return smoothed;
    }
    raw[0] = wpHeights[0];
    raw[raw.length - 1] = wpHeights[wn - 1];
    return raw;
  }
  return samples.map(s => hA + (hB - hA) * (s.dist / L));
}

function updateRoadPreview(syncInputs = true) {
  syncActiveRoadRef();
  const card = document.getElementById("road-card");
  const anyPts = roadBranches.some(b => b.waypoints.length > 0) || roadBranches.length > 1;
  if (card && (mode === "road" || anyPts)) card.style.display = "block";
  renderRoadBranchesBar();
  const wpListEl = document.getElementById("road-waypoints-list");
  const focusInsideList = wpListEl && wpListEl.contains(document.activeElement);
  if (syncInputs && !focusInsideList) {
    renderRoadWaypointsList();
  } else {
    roadPoints.forEach(([gx, gz], i) => {
      const el = document.getElementById(`road-wp-elev-${i}`);
      if (el) el.textContent = `${cellInfo(gx, gz).ch.toFixed(1)}m`;
    });
  }

  const sumEl = document.getElementById("road-summary");
  const btn = document.getElementById("btn-build-road");
  const qBtn = document.getElementById("btn-queue-road");
  const activeBr = roadBranches[activeRoadIdx];
  const mainOk = roadBranches[0] && roadBranches[0].waypoints.length >= 2 &&
    sampleRoadCenterline(roadBranches[0].waypoints, roadBranches[0].curveMode || "smooth").lengthM >= 4;

  if (roadPoints.length === 0) {
    sliceWaypoints = [];
    if (sumEl) {
      sumEl.textContent = activeRoadIdx > 0
        ? `Click near Main (or another branch) to snap ${activeBr.name}'s junction start, then click to extend it.`
        : "Click two or more waypoints on the map to lay out a road.";
    }
    if (btn) btn.disabled = !APP_CONFIG.server_mode || !mainOk;
    if (qBtn) qBtn.disabled = !mainOk;
    drawOverlay();
    return;
  }
  if (roadPoints.length === 1) {
    sliceWaypoints = [];
    const [p1Wx, p1Wz] = gridToWorld(roadPoints[0][0], roadPoints[0][1]);
    const jNote = activeBr.attachStart && activeBr.parentBranch !== null
      ? ` (snapped to ${roadBranches[activeBr.parentBranch].name})`
      : "";
    if (sumEl) sumEl.textContent = `${activeBr.name} start set at X ${p1Wx.toFixed(1)}, Z ${p1Wz.toFixed(1)}${jNote}. Click map to add Waypoint 2.`;
    if (btn) btn.disabled = !APP_CONFIG.server_mode || !mainOk;
    if (qBtn) qBtn.disabled = !mainOk;
    drawOverlay();
    return;
  }

  const netProfiles = evalRoadNetworkProfiles();
  const actProf = netProfiles[activeRoadIdx];
  if (!actProf) { drawOverlay(); return; }
  const { cl, samples, planned, peakGrade, startAttachInfo, endAttachInfo } = actProf;
  const lenM = cl.lengthM;
  const roadW = Math.max(3, Math.min(40, activeBr.roadWidthM || 7));

  const peakDeg = Math.atan(peakGrade) * 180 / Math.PI;
  const peakPct = peakGrade * 100;
  const badgeCls = peakDeg <= 7 ? "easy" : (peakDeg <= 11 ? "mod" : "steep");
  const badgeTxt = peakDeg <= 7 ? "Easy" : (peakDeg <= 11 ? "Moderate" : "Steep");

  // Estimate cut/fill across active branch corridor
  const hwG = (roadW * 0.5) / CELL;
  const hwG2 = hwG * hwG;
  const padG = Math.ceil(hwG + 1);
  const corridorCells = new Map();
  for (let k = 0; k < samples.length - 1; k++) {
    const a = samples[k], b = samples[k + 1];
    const minGx = Math.max(0, Math.floor(Math.min(a.gx, b.gx) - padG));
    const maxGx = Math.min(W - 1, Math.ceil(Math.max(a.gx, b.gx) + padG));
    const minGz = Math.max(0, Math.floor(Math.min(a.gz, b.gz) - padG));
    const maxGz = Math.min(W - 1, Math.ceil(Math.max(a.gz, b.gz) + padG));
    const segDx = b.gx - a.gx, segDz = b.gz - a.gz;
    const segLen2 = segDx * segDx + segDz * segDz;
    const h0 = a.plannedH, dhSeg = b.plannedH - a.plannedH;
    for (let z = minGz; z <= maxGz; z++) {
      for (let x = minGx; x <= maxGx; x++) {
        const t = segLen2 > 1e-6 ? Math.max(0, Math.min(1, ((x - a.gx) * segDx + (z - a.gz) * segDz) / segLen2)) : 0;
        const dx = x - (a.gx + segDx * t), dz = z - (a.gz + segDz * t);
        const d2 = dx * dx + dz * dz;
        if (d2 > hwG2) continue;
        const ci = z * W + x;
        const prev = corridorCells.get(ci);
        if (!prev || d2 < prev.d2) {
          corridorCells.set(ci, { d2, targetH: h0 + dhSeg * t });
        }
      }
    }
  }
  let estCut = 0, estFill = 0;
  for (const [ci, entry] of corridorCells) {
    const curCellH = curH[ci] * 0.01;
    const dh = entry.targetH - curCellH;
    if (dh > 0) estFill += dh * CELL * CELL;
    else estCut += (-dh) * CELL * CELL;
  }

  const maxMachW = getWidestSelectedMachineWidth();
  const widthNote = maxMachW > 0
    ? `${roadW.toFixed(1)} m (vs ${maxMachW.toFixed(1)} m machine)`
    : `${roadW.toFixed(1)} m`;
  const maxMachL = getLongestSelectedMachineLength();
  let turnRadiusHtml = "—";
  if (cl.minTurnRadiusM !== null) {
    const warnings = [];
    if (cl.minTurnRadiusM < roadW * 0.55) {
      warnings.push(`<span class="road-badge mod" title="Turn radius smaller than half road width — overlap smoothly blended">Tight (blended)</span>`);
    } else if (maxMachL > 0 && cl.minTurnRadiusM < 1.2 * maxMachL) {
      warnings.push(`<span class="road-badge steep" title="Tight for selected machine (${maxMachL.toFixed(1)} m long)">Tight (&lt;${(1.2 * maxMachL).toFixed(1)} m)</span>`);
    }
    turnRadiusHtml = `${cl.minTurnRadiusM.toFixed(1)} m${warnings.length ? " " + warnings.join(" ") : ""}`;
  }

  const jctRows = [];
  if (startAttachInfo) {
    jctRows.push(`<div class="kv"><span class="k">Start Junction</span><span class="v" style="color:var(--cyan)">Locked to ${startAttachInfo.parentName} @ ${startAttachInfo.s.toFixed(1)} m (${startAttachInfo.h.toFixed(1)} m elev)</span></div>`);
  }
  if (endAttachInfo) {
    jctRows.push(`<div class="kv"><span class="k">End Junction</span><span class="v" style="color:var(--cyan)">Locked to ${endAttachInfo.parentName} @ ${endAttachInfo.s.toFixed(1)} m (${endAttachInfo.h.toFixed(1)} m elev)</span></div>`);
  }
  const activeCount = netProfiles.filter(Boolean).length;
  const totalNetLen = netProfiles.reduce((acc, p) => acc + (p ? p.cl.lengthM : 0), 0);
  const netRow = activeCount > 1
    ? `<div class="kv"><span class="k">Network Total</span><span class="v">${activeCount} roads · ${totalNetLen.toFixed(1)} m total</span></div>`
    : "";

  const hA0 = samples[0].ch, hB0 = samples[samples.length - 1].ch;
  const pA = planned[0], pB = planned[planned.length - 1];
  if (sumEl) {
    sumEl.innerHTML =
      netRow +
      jctRows.join("") +
      `<div class="kv"><span class="k">${activeBr.name}</span><span class="v">${roadPoints.length} pts · ${lenM.toFixed(1)} m</span></div>` +
      `<div class="kv"><span class="k">Road Width</span><span class="v">${widthNote}</span></div>` +
      `<div class="kv"><span class="k">Start → End Elev</span><span class="v">${hA0.toFixed(1)} → ${hB0.toFixed(1)} m (plan ${pA.toFixed(1)} → ${pB.toFixed(1)} m)</span></div>` +
      `<div class="kv"><span class="k">Peak Slope</span><span class="v">${peakDeg.toFixed(1)}° (${peakPct.toFixed(1)}%) <span class="road-badge ${badgeCls}">${badgeTxt}</span></span></div>` +
      `<div class="kv"><span class="k">Min Turn Radius</span><span class="v">${turnRadiusHtml}</span></div>` +
      `<div class="kv"><span class="k">Est. Cut / Fill</span><span class="v">${Math.round(estCut).toLocaleString()} / ${Math.round(estFill).toLocaleString()} m³</span></div>`;
  }
  if (btn) btn.disabled = !APP_CONFIG.server_mode || !mainOk;
  if (qBtn) qBtn.disabled = !mainOk;

  // Live cross-section chart preview for active branch
  const planSliceChk = document.getElementById("plan-slice-enable");
  if (planSliceChk) planSliceChk.checked = false;
  sliceSource = "road";
  sliceSamples = samples;
  sliceWaypoints = cl.waypointS.map((d, idx) => ({
    dist: d,
    label: (idx === 0 && startAttachInfo) || (idx === cl.waypointS.length - 1 && endAttachInfo) ? "Jct" : ("P" + (idx + 1)),
  }));
  const panel = document.getElementById("slice-panel");
  if (panel) panel.classList.add("open");
  const sliceInfoEl = document.getElementById("slice-info");
  if (sliceInfoEl) {
    const [sWx, sWz] = gridToWorld(roadPoints[0][0], roadPoints[0][1]);
    const [eWx, eWz] = gridToWorld(roadPoints[roadPoints.length - 1][0], roadPoints[roadPoints.length - 1][1]);
    sliceInfoEl.textContent = `${activeBr.name} (${roadPoints.length} pts: ${sWx.toFixed(0)}, ${sWz.toFixed(0)} → ${eWx.toFixed(0)}, ${eWz.toFixed(0)}) · ${lenM.toFixed(1)} m (blue = planned road)`;
  }
  resizeCanvas();
  drawSliceChart(-1);
  drawOverlay();
}

function collectRoadRequestPayload() {
  saveActiveBranchControls();
  const main = roadBranches[0];
  if (!main || main.waypoints.length < 2) return null;
  const mainLenM = sampleRoadCenterline(main.waypoints, main.curveMode || "smooth").lengthM;
  if (mainLenM < 4) return null;

  const edgeBlendM = Math.max(0, Math.min(15, parseFloat(document.getElementById("road-blend")?.value || "4") || 0));
  const matRaw = document.getElementById("road-material")?.value ?? "4";
  const materialId = matRaw === "-1" ? null : parseInt(matRaw, 10);
  const firmRoad = Boolean(document.getElementById("road-firm")?.checked);
  const clearBuried = Boolean(document.getElementById("road-clear-buried")?.checked);

  // Build compacted valid branch list with remapped parent indices
  const idxMap = new Map([[0, 0]]);
  const outBranches = [];
  let totalLenM = mainLenM;
  for (let i = 1; i < roadBranches.length; i++) {
    const br = roadBranches[i];
    if (!br || br.waypoints.length < 2) continue;
    const bLen = sampleRoadCenterline(br.waypoints, br.curveMode || "smooth").lengthM;
    if (bLen < 4) continue;
    const pMapped = br.parentBranch !== null && idxMap.has(br.parentBranch) ? idxMap.get(br.parentBranch) : null;
    const epMapped = br.endParentBranch !== null && idxMap.has(br.endParentBranch) ? idxMap.get(br.endParentBranch) : null;
    idxMap.set(i, outBranches.length + 1);
    totalLenM += bLen;
    outBranches.push({
      waypoints: br.waypoints.map(p => [p[0], p[1]]),
      parent_branch: pMapped,
      attach_start: Boolean(br.attachStart && pMapped !== null),
      end_parent_branch: epMapped,
      attach_end: Boolean(br.attachEnd && epMapped !== null),
      road_width_m: Math.max(3, Math.min(40, br.roadWidthM || main.roadWidthM)),
      curve_mode: br.curveMode || main.curveMode,
      road_mode: br.roadMode || main.roadMode,
      max_slope_deg: br.maxSlopeDeg != null ? br.maxSlopeDeg : main.maxSlopeDeg,
      planned_slope_deg: br.plannedSlopeDeg != null ? br.plannedSlopeDeg : main.plannedSlopeDeg,
      level_anchor: br.levelAnchor || main.levelAnchor,
    });
  }

  return {
    lenM: totalLenM,
    mainLenM,
    branchCount: 1 + outBranches.length,
    curveMode: main.curveMode,
    roadWidthM: main.roadWidthM,
    roadMode: main.roadMode,
    edgeBlendM,
    payload: {
      waypoints: main.waypoints.map(p => [p[0], p[1]]),
      curve_mode: main.curveMode,
      road_width_m: main.roadWidthM,
      road_mode: main.roadMode,
      max_slope_deg: main.maxSlopeDeg,
      planned_slope_deg: main.plannedSlopeDeg,
      level_anchor: main.levelAnchor,
      edge_blend_m: edgeBlendM,
      material_id: materialId,
      firm_road: firmRoad,
      clear_buried_layers: clearBuried,
      branches: outBranches.length ? outBranches : undefined,
    },
  };
}

function queueBuildRoad() {
  const req = collectRoadRequestPayload();
  if (!req) return;
  const brNote = req.branchCount > 1 ? `Network (${req.branchCount} roads, ${req.lenM.toFixed(0)}m total)` : `Road (${req.payload.waypoints.length} pts, ${req.lenM.toFixed(0)}m × ${req.roadWidthM.toFixed(1)}m)`;
  queueOperation("build_road", "Build Road", brNote, req.payload);
  const st = document.getElementById("road-status");
  if (st) { st.style.color = "var(--cyan)"; st.textContent = `Queued ${brNote}.`; }
}

async function buildRoadInSave() {
  const statusEl = document.getElementById("road-status");
  const req = collectRoadRequestPayload();
  if (!req) return;
  if (!APP_CONFIG.server_mode) {
    statusEl.style.color = "var(--orange)";
    statusEl.textContent = "Start via python mine_manager.py --serve to build roads.";
    return;
  }
  const { lenM, branchCount, curveMode, roadWidthM, roadMode, edgeBlendM, payload } = req;
  const slotSel = document.getElementById("slot-select");
  const targetSlot = slotSel && slotSel.value ? slotSel.value : (APP_CONFIG.export_save || APP_CONFIG.source_save);
  const desc = branchCount > 1
    ? `road network (${branchCount} roads, ${lenM.toFixed(1)} m total, ${edgeBlendM} m blend)`
    : `${lenM.toFixed(1)} m × ${roadWidthM.toFixed(1)} m ${curveMode} road (${payload.waypoints.length} waypoints, ${roadMode}, ${edgeBlendM} m blend)`;

  if (!window.confirm(`Build ${desc} in ${targetSlot}? A backup will run first.`)) return;

  const btn = document.getElementById("btn-build-road");
  if (btn) btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = "Running backup & building road...";
  showSaveBanner("saving", `Backing up & building ${branchCount > 1 ? branchCount + "-road network" : lenM.toFixed(1) + " m road"} in ${targetSlot}...`);
  try {
    const res = await fetch("/api/build-road", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...payload, slot: targetSlot })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    syncCommitIndicators(data.commit_seq);
    editorLoaded = false;
    if (data.meta && data.blob_b64) {
      const savedBranches = roadBranches.map(b => ({ ...b, waypoints: b.waypoints.map(p => [p[0], p[1]]) }));
      const savedActiveIdx = activeRoadIdx;
      await loadGridPayload(data.meta, data.blob_b64, true);
      roadBranches = savedBranches;
      activeRoadIdx = savedActiveIdx;
      syncActiveRoadRef();
      loadActiveBranchControls();
      syncCommitIndicators(data.commit_seq);
      updateRoadPreview();
    }
    const edited = Number(data.edited_cells || 0);
    const fineCnt = Number(data.fine_tiles_updated || 0);
    const brTxt = branchCount > 1 ? ` ${branchCount}-road network` : " road";
    const okMsg = edited > 0
      ? `Backup OK · Built${brTxt} (${edited} cells${fineCnt ? `, ${fineCnt} fine tiles` : ""}) in ${data.target_name || targetSlot}${commitTag(data.commit_seq)}`
      : `No road cells modified in ${data.target_name || targetSlot}.`;
    statusEl.style.color = edited > 0 ? "var(--ok)" : "var(--muted)";
    statusEl.textContent = edited > 0 ? `✓ ${okMsg}` : okMsg;
    showSaveBanner("done", okMsg);
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Build road failed: ${err.message}`;
    showSaveBanner("error", `Build road failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = !(roadBranches[0] && roadBranches[0].waypoints.length >= 2 && APP_CONFIG.server_mode);
  }
}

function findShallowSpots() {
  const minGrade = parseInt(document.getElementById("fl-min-grade").value, 10);
  const maxDepthVal = parseFloat(document.getElementById("fl-max-depth").value);
  const maxDepth = maxDepthVal >= 30 ? 5.0 : maxDepthVal;
  const dryOnly = document.getElementById("fl-dry").checked;
  const bucketSize = 24;
  const buckets = new Map();

  for (let z = 0; z < W; z++) {
    for (let x = 0; x < W; x++) {
      const i = z * W + x;
      const g = gradeArr[i], thk = seamThk[i] * 0.01;
      if (g < minGrade || thk < 0.15) continue;
      if (dryOnly && waterD[i] * 0.01 > 0.05) continue;
      const d = Math.max(0, (curH[i] - seamTop[i]) * 0.01);
      if (d > maxDepth) continue;
      const key = `${Math.floor(x / bucketSize)},${Math.floor(z / bucketSize)}`;
      const cur = buckets.get(key);
      if (!cur || d < cur.d || (d === cur.d && g > cur.g)) {
        buckets.set(key, { x, z, g, d, thk, count: (cur ? cur.count : 0) + 1 });
      } else {
        cur.count++;
      }
    }
  }
  const spots = Array.from(buckets.values())
    .filter(s => s.count >= 6)
    .sort((a, b) => a.d - b.d || b.g - a.g)
    .slice(0, 12);

  const el = document.getElementById("spot-list");
  if (!spots.length) {
    el.innerHTML = `<div style="color:var(--muted);font-size:11px;padding:4px">No matching spots found.</div>`;
    return;
  }
  el.innerHTML = spots.map(s => {
    const [wx, wz] = gridToWorld(s.x, s.z);
    return `<div class="spot-item" onclick="jumpTo(${s.x}, ${s.z})">
      <span><strong>G${s.g}</strong> · ${s.d.toFixed(1)} m deep · ${s.count} m²</span>
      <span style="color:var(--muted)">X${wx.toFixed(0)} Z${wz.toFixed(0)}</span>
    </div>`;
  }).join("");
}

function jumpTo(gx, gz) {
  camX = gx; camY = gz;
  zoom = Math.max(zoom, 4);
  inspectPoint(gx, gz);
}
function jumpToInput() {
  const wx = parseFloat(document.getElementById("jump-x").value);
  const wz = parseFloat(document.getElementById("jump-z").value);
  if (!isNaN(wx) && !isNaN(wz)) {
    const [gx, gz] = worldToGrid(wx, wz);
    jumpTo(gx, gz);
  }
}
function fitMap() {
  camX = W / 2; camY = W / 2;
  zoom = Math.min(mapCanvas.width, mapCanvas.height) / W * 0.96;
  drawOverlay();
}
function zoomBy(factor) {
  zoom = Math.max(0.4, Math.min(40, zoom * factor));
  drawOverlay();
}
function resizeCanvas() {
  const wrap = document.getElementById("map-wrap");
  mapCanvas.width = wrap.clientWidth;
  mapCanvas.height = wrap.clientHeight;
  drawOverlay();
  if (sliceSamples.length) drawSliceChart(-1);
}

function populateSlotSelect(slots, activeName) {
  const sel = document.getElementById("slot-select");
  const btn = document.getElementById("btn-reload-slot");
  const statusEl = document.getElementById("slot-status");
  if (!sel) return;
  const list = (slots && slots.length) ? slots : [{ name: activeName, size_mb: null }];
  sel.innerHTML = list.map(item => {
    const lbl = item.size_mb !== null && item.size_mb !== undefined
      ? `${item.name} (${item.size_mb} MB)` : item.name;
    return `<option value="${item.name}">${lbl}</option>`;
  }).join("");
  sel.value = activeName;
  sel.disabled = !APP_CONFIG.server_mode;
  if (btn) btn.disabled = !APP_CONFIG.server_mode;
  if (statusEl && !APP_CONFIG.server_mode) {
    statusEl.textContent = "Static";
  }
}

async function loadGridPayload(meta, b64, preserveCamera) {
  const prevW = W;
  META = meta;
  W = META.width; HALF = META.size_m / 2; CELL = META.cell_m;

  document.getElementById("title").textContent = `${META.map_name} — Live Save`;
  const fmtTag = META.save_format_version ? ` · Save v${META.save_format_version}` : "";
  document.getElementById("subtitle").textContent =
    `${META.save_name}${fmtTag} · ${META.difficulty} (${META.gold_multiplier}× gold) · ${META.elapsed_hours} hrs`;

  const s = META.stats;
  document.getElementById("kpis").innerHTML = [
    [s.total_cut_m3.toLocaleString() + " m³", "Excavated (Cut)"],
    [s.total_fill_m3.toLocaleString() + " m³", "Spoil / Fill"],
    [s.dug_cells.toLocaleString() + " m²", "Dug Footprint"],
    [s.stockpile_cells.toLocaleString() + " m²", "Paydirt Stockpiles"]
  ].map(([v, l]) => `<div class="kpi"><div class="v">${v}</div><div class="l">${l}</div></div>`).join("");

  document.getElementById("cnt-bore").textContent = s.boreholes;
  document.getElementById("cnt-wp").textContent = s.wash_plants;
  document.getElementById("cnt-veh").textContent = s.vehicles;
  document.getElementById("cnt-poles").textContent = s.marker_poles;
  const cntPipesEl = document.getElementById("cnt-pipes");
  if (cntPipesEl) cntPipesEl.textContent = (s.pipes || 0) + (s.water_hoses || 0) + (s.water_pumps || 0);
  const cntWsEl = document.getElementById("cnt-water-sources");
  if (cntWsEl) {
    const wsTot = s.water_sources || 0;
    const wsAct = s.water_sources_active ?? 0;
    cntWsEl.textContent = wsTot > 0 ? `${wsAct}/${wsTot}` : "0";
  }
  const cntMap = {
    "cnt-gold-room": s.structures_gold_room || 0,
    "cnt-sheet-piling": s.structures_sheet_piling || 0,
    "cnt-bricks": s.structures_brick || 0,
    "cnt-equip": s.structures_equipment || 0,
    "cnt-buildings": s.structures_building || 0,
  };
  for (const [elId, val] of Object.entries(cntMap)) {
    const el = document.getElementById(elId);
    if (el) el.textContent = val;
  }
  document.getElementById("cnt-pallets").textContent = s.pallets || 0;
  document.getElementById("cnt-marks").textContent = s.markings;
  const cntTailEl = document.getElementById("cnt-tailings");
  if (cntTailEl) cntTailEl.textContent = s.tailings_cells || 0;
  document.getElementById("pallet-delete-status").textContent = "";
  const drainStatusEl = document.getElementById("drain-status");
  if (drainStatusEl) drainStatusEl.textContent = "";
  const tailStatusEl = document.getElementById("tailings-status");
  if (tailStatusEl) tailStatusEl.textContent = "";
  const soilStatusEl = document.getElementById("soil-edit-status");
  if (soilStatusEl) soilStatusEl.textContent = "";
  const roadStatusEl = document.getElementById("road-status");
  if (roadStatusEl) roadStatusEl.textContent = "";
  syncCommitIndicators(META.commit_seq);
  updatePalletCleanupUI();
  populateRoadMachineList(prevW !== W || !preserveCamera);
  populateWpTargetSelect();
  document.getElementById("export-target").textContent =
    `→ ${APP_CONFIG.export_save || APP_CONFIG.source_save || "slot-01.groundwork-simulator"}`;

  document.getElementById("grade-legend").innerHTML =
    GRADE_COLORS.slice(1).map((c, i) => {
      const fg = i < 3 ? "#ffffff" : "#0b0e12";
      return `<span class="g-chip" style="background:rgb(${c[0]},${c[1]},${c[2]});color:${fg}">${i + 1}</span>`;
    }).join("");

  const ab = await decompressBlob(b64);
  const n = W * W;
  let off = 0;
  curH = new Int16Array(ab, off, n); off += n * 2;
  let hMinCm = Infinity, hMaxCm = -Infinity;
  for (let i = 0; i < n; i++) {
    const hv = curH[i];
    if (hv < hMinCm) hMinCm = hv;
    if (hv > hMaxCm) hMaxCm = hv;
  }
  elevMinM = Number.isFinite(hMinCm) ? hMinCm * 0.01 : 0;
  elevMaxM = Number.isFinite(hMaxCm) ? hMaxCm * 0.01 : 40;
  topoCache = null;
  updateTopoMeta();
  baseH = new Int16Array(ab, off, n); off += n * 2;
  seamTop = new Int16Array(ab, off, n); off += n * 2;
  seamThk = new Uint16Array(ab, off, n); off += n * 2;
  waterD = new Uint16Array(ab, off, n); off += n * 2;
  tailD = new Uint16Array(ab, off, n); off += n * 2;
  gradeArr = new Uint8Array(ab, off, n); off += n;
  flagsArr = new Uint8Array(ab, off, n); off += n;
  matArr = new Uint8Array(ab, off, n);

  if (!offCanvas || offCanvas.width !== W) {
    offCanvas = document.createElement("canvas");
    offCanvas.width = W; offCanvas.height = W;
    offCtx = offCanvas.getContext("2d");
    imgData = offCtx.createImageData(W, W);
  }
  exportedPoles = [];
  selectedEntity = null;
  pin = null;
  sliceA = null; sliceB = null; sliceSamples = []; sliceWaypoints = []; sliceSource = null;
  const planSliceChk = document.getElementById("plan-slice-enable");
  if (planSliceChk) planSliceChk.checked = false;
  document.getElementById("slice-panel").classList.remove("open");
  document.getElementById("inspector-body").innerHTML = `<span style="color:var(--muted)">Click anywhere on the map.</span>`;
  document.getElementById("spot-list").innerHTML = "";

  if (!preserveCamera || prevW !== W) {
    const wrap = document.getElementById("map-wrap");
    mapCanvas.width = wrap.clientWidth;
    mapCanvas.height = wrap.clientHeight;
    fitMap();
  } else {
    resizeCanvas();
  }
  renderBase();
  if (planBox || planPoints.length > 0) {
    if (prevW !== W) { clearPlan(); }
    else { computePlan(); }
  }
  if (roadBranches.some(b => b.waypoints.length > 0)) {
    if (prevW !== W) { clearRoad(); }
    else { updateRoadPreview(); }
  }
  renderEditQueue();
}

async function switchSlot(slotName) {
  if (!APP_CONFIG.server_mode || !slotName) return;
  const sel = document.getElementById("slot-select");
  if (editQueue.length > 0 && !window.confirm(`You have ${editQueue.length} unapplied queued edit(s). Discard them and load ${slotName}?`)) {
    sel.value = APP_CONFIG.source_save;
    return;
  }
  entityOriginals.clear();
  editQueue = [];
  renderEditQueue();
  const btn = document.getElementById("btn-reload-slot");
  const statusEl = document.getElementById("slot-status");
  sel.disabled = true;
  if (btn) btn.disabled = true;
  statusEl.style.color = "var(--muted)";
  statusEl.textContent = `Loading ${slotName}...`;
  try {
    const res = await fetch("/api/load-slot", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slot: slotName })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    APP_CONFIG.source_save = data.source_save;
    APP_CONFIG.export_save = data.export_save;
    APP_CONFIG.slots = data.slots || [];
    editorLoaded = false;
    editorData = null;
    updateTopDirtyPill(false);
    await loadGridPayload(data.meta, data.blob_b64, true);
    populateSlotSelect(APP_CONFIG.slots, data.source_save);
    statusEl.style.color = "var(--ok)";
    statusEl.textContent = showCommitIds() ? `✓ Loaded commit #${data.meta.commit_seq}` : `✓ Loaded ${data.source_save}`;
    if (activeTab === "editor") await loadEditorState();
  } catch (err) {
    statusEl.style.color = "var(--vermilion)";
    statusEl.textContent = `✕ Load failed: ${err.message}`;
    sel.value = APP_CONFIG.source_save;
  } finally {
    sel.disabled = !APP_CONFIG.server_mode;
    if (btn) btn.disabled = !APP_CONFIG.server_mode;
  }
}

function escHtml(v) {
  return String(v ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function fmtNum(v, dec = 2) {
  if (v === null || v === undefined || v === "") return "—";
  const n = Number(v);
  return Number.isFinite(n) ? n.toLocaleString(undefined, { maximumFractionDigits: dec }) : escHtml(v);
}

function fmtBytes(b) {
  const n = Number(b || 0);
  if (n >= 1e6) return (n / 1e6).toFixed(2) + " MB";
  if (n >= 1e3) return (n / 1e3).toFixed(1) + " KB";
  return n + " B";
}

function updateTopDirtyPill(dirty) {
  const topDirty = document.getElementById("top-dirty-pill");
  if (topDirty) topDirty.style.display = dirty ? "inline-flex" : "none";
  const edDirty = document.getElementById("ed-dirty-badge");
  if (edDirty) edDirty.style.display = dirty ? "inline-flex" : "none";
}

function updateGameStatusBadge(running) {
  const pill = document.getElementById("game-status-pill");
  if (!pill) return;
  if (!APP_CONFIG.server_mode) {
    pill.innerHTML = `<span class="status-dot dirty"></span>Static Snapshot`;
    return;
  }
  pill.innerHTML = running
    ? `<span class="status-dot warn"></span>Game Running`
    : `<span class="status-dot ok"></span>Game Closed`;
}

async function pollGameStatus() {
  if (!APP_CONFIG.server_mode || document.visibilityState === "hidden") return;
  try {
    const res = await fetch("/api/editor/game-status");
    const data = await res.json();
    if (res.ok && data.ok) updateGameStatusBadge(Boolean(data.game_running));
  } catch (_) {}
}

function switchTab(tab) {
  activeTab = tab;
  document.getElementById("tab-btn-map").classList.toggle("active", tab === "map");
  document.getElementById("tab-btn-editor").classList.toggle("active", tab === "editor");
  document.getElementById("view-map").classList.toggle("active", tab === "map");
  document.getElementById("view-editor").classList.toggle("active", tab === "editor");
  if (tab === "map") {
    resizeCanvas();
  } else if (tab === "editor") {
    if (APP_CONFIG.server_mode && !editorLoaded) loadEditorState();
  }
}

const EDITOR_PAGE_TITLES = {
  money: "Money & Ledger",
  fleet: "Fleet & Machines",
  world: "Player & World",
  gold: "Gold & Wash Plants",
  raw: "Raw Save Tree Editor",
  info: "Save Info & Backups"
};

function switchEditorPage(page) {
  activeEditorPage = page;
  document.querySelectorAll(".ed-nav-btn").forEach(btn => {
    btn.classList.toggle("active", btn.dataset.page === page);
  });
  document.querySelectorAll(".ed-page").forEach(el => {
    el.classList.toggle("active", el.id === `ed-page-${page}`);
  });
  const titleEl = document.getElementById("ed-page-title");
  if (titleEl) titleEl.textContent = EDITOR_PAGE_TITLES[page] || page;
}

function setEditorStatus(msg, color = "var(--muted)") {
  const el = document.getElementById("ed-status");
  if (el) {
    el.style.color = color;
    el.textContent = msg;
  }
}

async function loadEditorState() {
  if (!APP_CONFIG.server_mode) return;
  setEditorStatus("Loading save state...");
  try {
    const res = await fetch("/api/editor/state");
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    editorLoaded = true;
    renderEditor(data);
    setEditorStatus(`Loaded ${data.slot_name}${commitTag(data.commit_seq)}`, "var(--ok)");
  } catch (err) {
    setEditorStatus(`✕ Load error: ${err.message}`, "var(--vermilion)");
  }
}

async function editorAction(action, data = {}) {
  if (!APP_CONFIG.server_mode) return null;
  setEditorStatus(`Applying ${action}...`);
  try {
    const res = await fetch("/api/editor/action", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ action, data })
    });
    const ov = await res.json();
    if (!res.ok || !ov.ok) throw new Error(ov.error || `HTTP ${res.status}`);
    renderEditor(ov);
    setEditorStatus(`✓ Staged ${action} (unsaved)`, "var(--ok)");
    return ov;
  } catch (err) {
    setEditorStatus(`✕ ${err.message}`, "var(--vermilion)");
    return null;
  }
}

async function saveEditorChanges() {
  if (!APP_CONFIG.server_mode) return;
  const btn = document.getElementById("btn-ed-save");
  if (btn) btn.disabled = true;
  setEditorStatus("Running backup & writing save...");
  showSaveBanner("saving", "Backing up & saving editor changes...");
  try {
    const res = await fetch("/api/editor/save", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: "{}"
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    if (data.slots) APP_CONFIG.slots = data.slots;
    if (data.meta && data.blob_b64) {
      await loadGridPayload(data.meta, data.blob_b64, true);
      populateSlotSelect(APP_CONFIG.slots || [], APP_CONFIG.source_save);
      syncCommitIndicators(data.meta.commit_seq);
    } else if (data.commit_seq != null) {
      syncCommitIndicators(data.commit_seq);
    }
    if (data.editor) renderEditor(data.editor);
    const msg = data.changed
      ? `Backup OK · Saved ${data.target_name}${commitTag(data.commit_seq)}`
      : "No pending changes to save.";
    setEditorStatus(data.changed ? `✓ ${msg}` : msg, data.changed ? "var(--ok)" : "var(--muted)");
    showSaveBanner("done", msg);
  } catch (err) {
    setEditorStatus(`✕ Save failed: ${err.message}`, "var(--vermilion)");
    showSaveBanner("error", `Save editor changes failed: ${err.message}`);
  } finally {
    if (btn) btn.disabled = false;
  }
}

async function discardEditorChanges() {
  if (!APP_CONFIG.server_mode) return;
  if (editorData && editorData.dirty && !window.confirm("Discard all unsaved editor changes?")) return;
  setEditorStatus("Discarding edits...");
  try {
    const res = await fetch("/api/editor/discard", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: "{}"
    });
    const ov = await res.json();
    if (!res.ok || !ov.ok) throw new Error(ov.error || `HTTP ${res.status}`);
    rawExpandedKeys.clear();
    rawSelected = null;
    renderEditor(ov);
    setEditorStatus("Discarded unsaved edits.", "var(--muted)");
  } catch (err) {
    setEditorStatus(`✕ Discard failed: ${err.message}`, "var(--vermilion)");
  }
}

function renderEditor(ov) {
  editorData = ov;
  updateTopDirtyPill(Boolean(ov.dirty));
  updateGameStatusBadge(Boolean(ov.game_running));
  const showIds = showCommitIds();
  const topSlot = document.getElementById("top-slot-pill");
  if (topSlot) topSlot.textContent = showIds ? `${ov.slot_name} · #${ov.commit_seq}` : ov.slot_name;
  const slotStatusEl = document.getElementById("slot-status");
  if (slotStatusEl && ov.commit_seq != null) slotStatusEl.textContent = showIds ? `#${ov.commit_seq}` : "";
  renderMoneyPage(ov.money);
  renderFleetPage(ov.fleet);
  renderWorldPage(ov.world);
  renderGoldPage(ov.gold);
  renderRawPage(ov.raw_roots);
  renderInfoPage(ov.info);
}

// --- Money Page ---
function renderMoneyPage(m) {
  const root = document.getElementById("ed-page-money");
  if (!root) return;
  if (!m || !m.available) {
    root.innerHTML = `<div class="ed-card"><h2>Campaign Money</h2><div style="color:var(--muted)">Campaign funds data is not present in this save.</div></div>`;
    return;
  }
  const postings = m.ledger_postings || [];
  const ledgerSum = postings.reduce((acc, p) => acc + Number(p.amount_eur ?? p.amount ?? 0), 0);
  const st = m.funds_stats || {};
  const cats = m.category_names || {};
  const catOpts = Object.entries(cats).map(([k, v]) => `<option value="${escHtml(k)}">${escHtml(k)}: ${escHtml(v)}</option>`).join("");
  const loans = m.loans || [];
  const selPost = selectedLedgerIdx !== null ? postings.find(p => p.idx === selectedLedgerIdx) : null;

  root.innerHTML = `
    <div class="ed-grid">
      <div class="ed-card">
        <h2>Bank Balance</h2>
        <div class="hero-balance">€ ${Number(m.balance || 0).toLocaleString()}</div>
        <div style="font-size:12px;color:var(--muted)">
          Opening: € ${Number(m.opening_balance_eur || 0).toLocaleString()} · Ledger (${postings.length} rows): € ${ledgerSum.toLocaleString()}
        </div>
        <div class="ed-btn-row">
          <input type="number" id="ed-money-set-val" class="ed-input" style="max-width:190px" value="${Number(m.balance || 0)}" />
          <button class="amber-btn" onclick="applyMoneySet()">Set Balance</button>
        </div>
        <div class="ed-btn-row">
          <button onclick="editorAction('money_add', {amount: 10000})">+10k</button>
          <button onclick="editorAction('money_add', {amount: 100000})">+100k</button>
          <button onclick="editorAction('money_add', {amount: 1000000})">+1M</button>
          <button onclick="editorAction('money_add', {amount: 10000000})">+10M</button>
          <button class="amber-btn" onclick="editorAction('money_set', {amount: 999999999})">Max out</button>
        </div>
      </div>

      <div class="ed-card">
        <h2>Loans (${loans.length})</h2>
        <div style="font-size:12px;color:var(--muted);max-height:105px;overflow:auto">
          ${loans.length ? loans.map((ln, i) => `<div>#${i + 1}: ${escHtml(JSON.stringify(ln))}</div>`).join("") : "No active loans."}
        </div>
        <div class="ed-btn-row">
          <button class="danger-btn" style="width:auto" ${loans.length ? "" : "disabled"} onclick="editorAction('clear_loans', {})">Clear all loans</button>
        </div>
      </div>
    </div>

    <div class="ed-card">
      <h2>Statistics &amp; Funds Clock</h2>
      <div class="ed-form-grid">
        <label class="ed-field"><span>Fuel litres</span><input type="number" step="any" id="ed-fs-fuel-l" value="${st.fuel_litres ?? ""}" /></label>
        <label class="ed-field"><span>Fuel cost EUR</span><input type="number" step="any" id="ed-fs-fuel-c" value="${st.fuel_cost_eur ?? ""}" /></label>
        <label class="ed-field"><span>Gold grams</span><input type="number" step="any" id="ed-fs-gold-g" value="${st.gold_grams ?? ""}" /></label>
        <label class="ed-field"><span>Gold revenue EUR</span><input type="number" step="any" id="ed-fs-gold-r" value="${st.gold_revenue_eur ?? ""}" /></label>
        <label class="ed-field"><span>Elapsed real seconds</span><input type="number" step="any" id="ed-fs-real-s" value="${st.elapsed_real_seconds ?? ""}" /></label>
        <label class="ed-field"><span>Wake hour</span><input type="number" step="any" id="ed-fs-wake" value="${st.wake_hour ?? ""}" /></label>
        <label class="ed-field"><span>Speed index</span><input type="number" step="1" id="ed-fs-speed" value="${st.speed_index ?? ""}" /></label>
      </div>
      <div class="ed-btn-row"><button class="amber-btn" onclick="applyFundsStats()">Apply</button></div>
    </div>

    <div class="ed-card">
      <h2>Ledger Postings (${postings.length})</h2>
      <div class="ed-table-wrap">
        <table class="ed-table">
          <thead><tr><th>#</th><th>Day</th><th>Category</th><th>Amount (EUR)</th></tr></thead>
          <tbody>
            ${postings.map(p => `<tr class="${selectedLedgerIdx === p.idx ? "selected" : ""}" onclick="selectLedgerRow(${p.idx})">
              <td>${p.idx}</td>
              <td>${escHtml(p.day_number ?? p.day ?? "")}</td>
              <td>${escHtml(p.category_name || p.category)}</td>
              <td>€ ${Number(p.amount_eur ?? p.amount ?? 0).toLocaleString()}</td>
            </tr>`).join("") || `<tr><td colspan="4" style="color:var(--muted)">No postings</td></tr>`}
          </tbody>
        </table>
      </div>
      <div class="ed-form-grid">
        <label class="ed-field"><span>Day</span><input type="number" step="1" id="ed-led-day" value="${selPost ? (selPost.day_number ?? selPost.day ?? 1) : 1}" /></label>
        <label class="ed-field"><span>Category</span><select id="ed-led-cat">${catOpts}</select></label>
        <label class="ed-field"><span>Amount (EUR)</span><input type="number" step="1" id="ed-led-amt" value="${selPost ? (selPost.amount_eur ?? selPost.amount ?? 0) : 0}" /></label>
      </div>
      <div class="ed-btn-row">
        <button class="amber-btn" ${selPost ? "" : "disabled"} onclick="applyLedgerUpdate()">Update</button>
        <button onclick="applyLedgerAdd()">Add</button>
        <button class="danger-btn" style="width:auto" ${selPost ? "" : "disabled"} onclick="applyLedgerDelete()">Delete</button>
      </div>
    </div>`;
  if (selPost) {
    const catSel = document.getElementById("ed-led-cat");
    if (catSel && selPost.category !== undefined) catSel.value = String(selPost.category);
  }
}

function applyMoneySet() {
  const v = parseFloat(document.getElementById("ed-money-set-val").value);
  if (Number.isFinite(v)) editorAction("money_set", { amount: v });
}

function applyFundsStats() {
  const grab = id => {
    const v = document.getElementById(id).value;
    return v === "" ? null : parseFloat(v);
  };
  editorAction("funds_update", {
    fields: {
      fuel_litres: grab("ed-fs-fuel-l"),
      fuel_cost_eur: grab("ed-fs-fuel-c"),
      gold_grams: grab("ed-fs-gold-g"),
      gold_revenue_eur: grab("ed-fs-gold-r"),
      elapsed_real_seconds: grab("ed-fs-real-s"),
      wake_hour: grab("ed-fs-wake"),
      speed_index: grab("ed-fs-speed")
    }
  });
}

function selectLedgerRow(idx) {
  selectedLedgerIdx = idx;
  renderMoneyPage(editorData.money);
}

function applyLedgerUpdate() {
  if (selectedLedgerIdx === null) return;
  const postings = (editorData.money && editorData.money.ledger_postings) || [];
  const row = postings.find(p => p.idx === selectedLedgerIdx);
  const day = parseInt(document.getElementById("ed-led-day").value, 10);
  const cat = parseInt(document.getElementById("ed-led-cat").value, 10);
  const amt = parseInt(document.getElementById("ed-led-amt").value, 10);
  const fields = { day_number: day, category: cat, amount_eur: amt };
  if (row && "day" in row) fields.day = day;
  if (row && "amount" in row) fields.amount = amt;
  editorAction("ledger_update", { idx: selectedLedgerIdx, fields });
}

function applyLedgerAdd() {
  const day_number = parseInt(document.getElementById("ed-led-day").value, 10) || 1;
  const category = parseInt(document.getElementById("ed-led-cat").value, 10) || 0;
  const amount_eur = parseInt(document.getElementById("ed-led-amt").value, 10) || 0;
  editorAction("ledger_add", { day_number, category, amount_eur });
}

function applyLedgerDelete() {
  if (selectedLedgerIdx === null) return;
  const idx = selectedLedgerIdx;
  selectedLedgerIdx = null;
  editorAction("ledger_delete", { idx });
}

// --- Fleet Page ---
function renderFleetPage(f) {
  const root = document.getElementById("ed-page-fleet");
  if (!root || !f) return;
  const machines = f.machines || [];
  const trailers = f.trailers || [];
  const recs = f.authored_records || [];
  const fieldsSpec = f.mach_fields || [];
  if (selectedMachineIdx === null && machines.length) selectedMachineIdx = machines[0].idx;
  const selM = machines.find(m => m.idx === selectedMachineIdx) || null;

  const numSpecs = fieldsSpec.filter(s => s.kind !== "bool");
  const boolSpecs = fieldsSpec.filter(s => s.kind === "bool");

  root.innerHTML = `
    <div class="ed-card">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px">
        <h2>Machines (${machines.length}) · Trailers (${trailers.length})</h2>
        <div class="ed-btn-row">
          <button class="amber-btn" onclick="editorAction('refuel_all', {})">Refuel all machines</button>
          <button onclick="editorAction('refill_trailers', {})">Refill trailers</button>
        </div>
      </div>
      <div class="ed-table-wrap">
        <table class="ed-table">
          <thead><tr><th>#</th><th>Name</th><th>Fuel %</th><th>Position (X, Y, Z)</th><th>Status</th></tr></thead>
          <tbody>
            ${machines.map(m => {
              const pos = Array.isArray(m.translation) ? m.translation.map(v => Number(v).toFixed(1)).join(", ") : "—";
              const flags = [m.retired ? "Retired" : "", m.hired ? "Hired" : ""].filter(Boolean).join(", ") || "Active";
              return `<tr class="${selectedMachineIdx === m.idx ? "selected" : ""}" onclick="selectMachine(${m.idx})">
                <td>${m.idx}</td>
                <td>${escHtml(m.name)}</td>
                <td>${fmtNum(m.fuel_pct, 1)}%</td>
                <td>${escHtml(pos)}</td>
                <td>${escHtml(flags)}</td>
              </tr>`;
            }).join("") || `<tr><td colspan="5" style="color:var(--muted)">No machines found</td></tr>`}
          </tbody>
        </table>
      </div>
      ${selM ? `
      <div style="padding-top:8px;border-top:1px solid var(--border);display:flex;flex-direction:column;gap:10px">
        <strong style="color:var(--cyan)">Selected: #${selM.idx} ${escHtml(selM.name)}</strong>
        <div class="ed-form-grid">
          ${numSpecs.map((spec, si) => {
            const hasVal = Object.prototype.hasOwnProperty.call(selM.fields, spec.label) && selM.fields[spec.label] !== null;
            const val = hasVal ? selM.fields[spec.label] : "";
            return `<label class="ed-field">
              <span>${escHtml(spec.label)}</span>
              <input type="number" step="${spec.kind === "int" ? "1" : "any"}" id="ed-mach-num-${si}" data-label="${escHtml(spec.label)}" data-orig="${hasVal ? escHtml(val) : ""}" value="${escHtml(val)}" />
            </label>`;
          }).join("")}
        </div>
        <div class="ed-btn-row" style="gap:12px">
          ${boolSpecs.map((spec, bi) => {
            const hasVal = Object.prototype.hasOwnProperty.call(selM.fields, spec.label);
            const checked = Boolean(selM.fields[spec.label]);
            return `<label class="ed-check">
              <input type="checkbox" id="ed-mach-bool-${bi}" data-label="${escHtml(spec.label)}" data-present="${hasVal ? "1" : "0"}" data-orig="${checked ? "1" : "0"}" ${checked ? "checked" : ""} />
              ${escHtml(spec.label)}
            </label>`;
          }).join("")}
        </div>
        <div class="ed-btn-row"><button class="amber-btn" onclick="applyMachineUpdate()">Apply Machine Changes</button></div>
      </div>` : ""}
    </div>

    <div class="ed-card">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px">
        <h2>Owned Fleet (${recs.length})</h2>
        <button class="amber-btn" onclick="editorAction('fleet_own_all', {})">Own all</button>
      </div>
      <div class="ed-table-wrap">
        <table class="ed-table">
          <thead><tr><th>Key</th><th>Label</th><th>Owned</th><th>Prototype</th><th></th></tr></thead>
          <tbody>
            ${recs.map((r, ri) => `<tr>
              <td>${escHtml(r.idx)}</td>
              <td>${escHtml(r.label)}</td>
              <td style="color:${r.owned ? "var(--ok)" : "var(--muted)"}">${r.owned ? "Owned" : "Locked"}</td>
              <td>${escHtml(r.prototypeId ?? "")}</td>
              <td><button style="padding:3px 8px;font-size:11px" onclick="toggleAuthoredFleet(${ri})">Toggle Owned</button></td>
            </tr>`).join("") || `<tr><td colspan="5" style="color:var(--muted)">No authored fleet records</td></tr>`}
          </tbody>
        </table>
      </div>
    </div>`;
}

function selectMachine(idx) {
  selectedMachineIdx = idx;
  renderFleetPage(editorData.fleet);
}

function applyMachineUpdate() {
  if (selectedMachineIdx === null) return;
  const fields = {};
  document.querySelectorAll("[id^='ed-mach-num-']").forEach(el => {
    const lbl = el.dataset.label;
    if (el.value !== "") {
      fields[lbl] = parseFloat(el.value);
    }
  });
  document.querySelectorAll("[id^='ed-mach-bool-']").forEach(el => {
    const lbl = el.dataset.label;
    const nowStr = el.checked ? "1" : "0";
    if (el.dataset.present === "1" || nowStr !== el.dataset.orig) {
      fields[lbl] = el.checked;
    }
  });
  editorAction("machine_update", { idx: selectedMachineIdx, fields });
}

function toggleAuthoredFleet(rowIdx) {
  const recs = (editorData.fleet && editorData.fleet.authored_records) || [];
  if (recs[rowIdx]) editorAction("fleet_toggle_owned", { idx: recs[rowIdx].idx });
}

// --- Player & World Page ---
function renderWorldPage(w) {
  const root = document.getElementById("ed-page-world");
  if (!root || !w) return;
  const pl = w.player || {};
  const tr = Array.isArray(pl.translation) ? pl.translation : [0, 0, 0];
  const diffs = w.difficulties || ["Easy", "Normal", "Realistic", "Creative"];
  const curDiff = typeof w.difficulty === "string"
    ? w.difficulty
    : ((w.difficulty && (w.difficulty.level || w.difficulty.difficulty || w.difficulty.name)) || "Normal");
  const soil = w.soil_settings || {};
  const soilNumFields = [
    ["friction_angle_degrees", "Friction angle (°)"],
    ["cohesion_kpa", "Cohesion (kPa)"],
    ["adhesion_kpa", "Adhesion (kPa)"],
    ["unit_weight_kn_m3", "Unit weight (kN/m³)"],
    ["moisture", "Moisture"],
    ["repose_angle_degrees", "Repose angle (°)"],
    ["parcel_budget", "Parcel budget"],
    ["quality", "Quality"]
  ];

  root.innerHTML = `
    <div class="ed-grid">
      <div class="ed-card">
        <h2>Player State ${w.operators_count ? `(Operators: ${w.operators_count})` : ""}</h2>
        ${w.player ? `
        <div class="ed-form-grid">
          <label class="ed-field"><span>Pos X</span><input type="number" step="any" id="ed-pl-x" value="${tr[0] ?? 0}" /></label>
          <label class="ed-field"><span>Pos Y</span><input type="number" step="any" id="ed-pl-y" value="${tr[1] ?? 0}" /></label>
          <label class="ed-field"><span>Pos Z</span><input type="number" step="any" id="ed-pl-z" value="${tr[2] ?? 0}" /></label>
          <label class="ed-field"><span>Heading</span><input type="number" step="any" id="ed-pl-hdg" value="${pl.heading ?? 0}" /></label>
          <label class="ed-field"><span>Camera yaw</span><input type="number" step="any" id="ed-pl-yaw" value="${pl.camera_yaw ?? 0}" /></label>
          <label class="ed-field"><span>Camera pitch</span><input type="number" step="any" id="ed-pl-pitch" value="${pl.camera_pitch ?? 0}" /></label>
        </div>
        <div class="ed-btn-row" style="gap:14px">
          <label class="ed-check"><input type="checkbox" id="ed-pl-flash" ${pl.flashlight_enabled ? "checked" : ""} /> Flashlight on</label>
          <label class="ed-check"><input type="checkbox" id="ed-pl-fp" ${pl.first_person ? "checked" : ""} /> First person view</label>
        </div>
        <div class="ed-btn-row"><button class="amber-btn" onclick="applyPlayerUpdate()">Apply</button></div>`
        : `<div style="color:var(--muted)">Player section unavailable.</div>`}
      </div>

      <div class="ed-card">
        <h2>Simulation Clock &amp; Difficulty</h2>
        <div class="ed-form-grid">
          <label class="ed-field"><span>Tick</span><input type="number" step="1" id="ed-clk-tick" value="${w.tick ?? 0}" /></label>
          <label class="ed-field"><span>Elapsed sim seconds</span><input type="number" step="any" id="ed-clk-secs" value="${w.elapsed_simulation_seconds ?? 0}" /></label>
        </div>
        <div class="ed-btn-row" style="justify-content:space-between">
          <label class="ed-check"><input type="checkbox" id="ed-clk-paused" ${w.paused ? "checked" : ""} /> Paused</label>
          <button class="amber-btn" onclick="applyClockUpdate()">Apply Clock</button>
        </div>
        <div style="border-top:1px solid var(--border);padding-top:10px;display:flex;gap:8px;align-items:flex-end">
          <label class="ed-field" style="flex:1"><span>Difficulty</span>
            <select id="ed-diff-sel">${diffs.map(d => `<option value="${escHtml(d)}" ${d === curDiff ? "selected" : ""}>${escHtml(d)}</option>`).join("")}</select>
          </label>
          <button class="amber-btn" onclick="editorAction('difficulty_update', {level: document.getElementById('ed-diff-sel').value})">Apply</button>
        </div>
        <div style="font-size:12px;color:var(--muted);border-top:1px solid var(--border);padding-top:8px">
          <div>Site: <strong style="color:var(--text)">${escHtml(typeof w.site === "object" ? JSON.stringify(w.site) : (w.site ?? "—"))}</strong></div>
          <div>Geology: <strong style="color:var(--text)">${escHtml(typeof w.geology === "object" ? JSON.stringify(w.geology) : (w.geology ?? "—"))}</strong></div>
          <div>Seed: <strong style="color:var(--text)">${escHtml(typeof w.seed === "object" ? JSON.stringify(w.seed) : (w.seed ?? "—"))}</strong></div>
        </div>
      </div>
    </div>

    <div class="ed-card">
      <h2>Soil Physics</h2>
      ${w.soil_settings ? `
      <div class="ed-form-grid">
        ${soilNumFields.map(([k, lbl]) => `<label class="ed-field">
          <span>${escHtml(lbl)}</span>
          <input type="${k === "quality" ? "text" : "number"}" ${k === "quality" ? "" : 'step="any" '}id="ed-soil-${k}" value="${escHtml(soil[k] ?? "")}" />
        </label>`).join("")}
      </div>
      <div class="ed-btn-row" style="justify-content:space-between">
        <label class="ed-check"><input type="checkbox" id="ed-soil-paused" ${soil.paused ? "checked" : ""} /> Paused</label>
        <button class="amber-btn" onclick="applySoilUpdate()">Apply</button>
      </div>`
      : `<div style="color:var(--muted)">Soil settings unavailable.</div>`}
    </div>`;
}

function applyPlayerUpdate() {
  editorAction("player_update", {
    fields: {
      translation: [
        parseFloat(document.getElementById("ed-pl-x").value) || 0,
        parseFloat(document.getElementById("ed-pl-y").value) || 0,
        parseFloat(document.getElementById("ed-pl-z").value) || 0
      ],
      heading: parseFloat(document.getElementById("ed-pl-hdg").value) || 0,
      camera_yaw: parseFloat(document.getElementById("ed-pl-yaw").value) || 0,
      camera_pitch: parseFloat(document.getElementById("ed-pl-pitch").value) || 0,
      flashlight_enabled: document.getElementById("ed-pl-flash").checked,
      first_person: document.getElementById("ed-pl-fp").checked
    }
  });
}

function applyClockUpdate() {
  editorAction("clock_update", {
    tick: parseInt(document.getElementById("ed-clk-tick").value, 10) || 0,
    elapsed_simulation_seconds: parseFloat(document.getElementById("ed-clk-secs").value) || 0,
    paused: document.getElementById("ed-clk-paused").checked
  });
}

function applySoilUpdate() {
  const fields = { paused: document.getElementById("ed-soil-paused").checked };
  ["friction_angle_degrees", "cohesion_kpa", "adhesion_kpa", "unit_weight_kn_m3",
   "moisture", "repose_angle_degrees", "parcel_budget", "quality"].forEach(k => {
    const el = document.getElementById(`ed-soil-${k}`);
    if (el && el.value !== "") fields[k] = k === "quality" ? el.value : parseFloat(el.value);
  });
  editorAction("soil_update", { fields });
}

// --- Gold Page ---
function renderGoldPage(g) {
  const root = document.getElementById("ed-page-gold");
  if (!root || !g) return;
  const pallets = g.pallets || [];
  const washPlants = g.wash_plants || [];
  const trommels = g.trommels || [];
  const ledger = g.ledger || [];

  const selP = selectedPalletIdx !== null ? pallets[selectedPalletIdx] : null;
  const selWP = selectedWashPlantIdx !== null ? washPlants[selectedWashPlantIdx] : null;
  const selTr = selectedTrommelIdx !== null ? trommels[selectedTrommelIdx] : null;
  const selGL = selectedGoldLedgerIdx !== null ? ledger[selectedGoldLedgerIdx] : null;

  const palletGoldStr = p => {
    const conc = p && p.concentrate;
    if (!conc || typeof conc !== "object") return "—";
    const goldKeys = Object.entries(conc).filter(([k]) => k.toLowerCase().includes("gold"));
    return (goldKeys.length ? goldKeys : Object.entries(conc).slice(0, 3))
      .map(([k, v]) => `${k}: ${typeof v === "number" ? fmtNum(v, 2) : v}`).join(", ");
  };

  root.innerHTML = `
    <div class="ed-card">
      <div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px">
        <h2>Concentrate Pallets (${pallets.length})</h2>
        <div class="ed-btn-row">
          <span style="font-size:12px;color:var(--muted)">Multiply all gold by</span>
          <input type="number" step="any" min="0" id="ed-gold-mult" class="ed-input" style="width:90px" value="2" />
          <button class="amber-btn" onclick="applyGoldMultiply()">Multiply</button>
        </div>
      </div>
      <div class="ed-table-wrap">
        <table class="ed-table">
          <thead><tr><th>#</th><th>Washed</th><th>Concentrate</th></tr></thead>
          <tbody>
            ${pallets.map((p, i) => `<tr class="${selectedPalletIdx === i ? "selected" : ""}" onclick="selectGoldItem('pallet', ${i})">
              <td>${i}</td>
              <td>${fmtNum(p.washed_fraction, 3)}</td>
              <td>${escHtml(palletGoldStr(p))}</td>
            </tr>`).join("") || `<tr><td colspan="3" style="color:var(--muted)">No concentrate pallets</td></tr>`}
          </tbody>
        </table>
      </div>
      ${selP ? `
      <div style="border-top:1px solid var(--border);padding-top:8px;display:flex;flex-direction:column;gap:8px">
        <strong style="color:var(--cyan)">Selected Pallet #${selectedPalletIdx}</strong>
        <div class="ed-form-grid">
          <label class="ed-field"><span>washed_fraction</span><input type="number" step="any" id="ed-pal-wf" value="${selP.washed_fraction ?? 0}" /></label>
          ${selP.concentrate && typeof selP.concentrate === "object" ? Object.entries(selP.concentrate).filter(([, v]) => typeof v !== "object" || v === null).map(([k, v]) => `
            <label class="ed-field"><span>${escHtml(k)}</span><input type="number" step="any" class="ed-pal-conc" data-key="${escHtml(k)}" value="${v ?? 0}" /></label>
          `).join("") : ""}
        </div>
        <div class="ed-btn-row"><button class="amber-btn" onclick="applyGoldPalletUpdate()">Apply Pallet</button></div>
      </div>` : ""}
    </div>

    <div class="ed-grid">
      <div class="ed-card">
        <h2>Wash Plants (${washPlants.length})</h2>
        <div class="ed-table-wrap">
          <table class="ed-table">
            <thead><tr><th>#</th><th>Gold (g)</th><th>Washed (m³)</th><th>Stacked (m³)</th><th>Powered</th></tr></thead>
            <tbody>
              ${washPlants.map((wp, i) => `<tr class="${selectedWashPlantIdx === i ? "selected" : ""}" onclick="selectGoldItem('wp', ${i})">
                <td>${i}</td>
                <td>${fmtNum(wp.recovered_gold_grams, 2)}</td>
                <td>${fmtNum(wp.washed_bank_volume_m3, 1)}</td>
                <td>${fmtNum(wp.stacked_bank_volume_m3, 1)}</td>
                <td>${wp.powered ? "On" : "Off"}</td>
              </tr>`).join("") || `<tr><td colspan="5" style="color:var(--muted)">No wash plants</td></tr>`}
            </tbody>
          </table>
        </div>
        ${selWP ? `
        <div class="ed-form-grid">
          <label class="ed-field"><span>recovered_gold_grams</span><input type="number" step="any" id="ed-wp-gold" value="${selWP.recovered_gold_grams ?? 0}" /></label>
          <label class="ed-field"><span>washed_bank_volume_m3</span><input type="number" step="any" id="ed-wp-wash" value="${selWP.washed_bank_volume_m3 ?? 0}" /></label>
          <label class="ed-field"><span>stacked_bank_volume_m3</span><input type="number" step="any" id="ed-wp-stack" value="${selWP.stacked_bank_volume_m3 ?? 0}" /></label>
        </div>
        <div class="ed-btn-row" style="justify-content:space-between">
          <label class="ed-check"><input type="checkbox" id="ed-wp-pow" ${selWP.powered ? "checked" : ""} /> powered</label>
          <button class="amber-btn" onclick="applyWashPlantUpdate()">Apply</button>
        </div>` : ""}
      </div>

      <div class="ed-card">
        <h2>Mobile Trommels (${trommels.length})</h2>
        <div class="ed-table-wrap">
          <table class="ed-table">
            <thead><tr><th>#</th><th>Gold (g)</th><th>Washed (m³)</th><th>Stacked (m³)</th><th>Switch</th></tr></thead>
            <tbody>
              ${trommels.map((tr, i) => {
                const gVal = tr.recovered_gold_grams ?? tr.gold_grams ?? 0;
                const sw = ("master_switch_on" in tr) ? tr.master_switch_on : tr.powered;
                return `<tr class="${selectedTrommelIdx === i ? "selected" : ""}" onclick="selectGoldItem('tr', ${i})">
                  <td>${i}</td>
                  <td>${fmtNum(gVal, 2)}</td>
                  <td>${fmtNum(tr.washed_bank_volume_m3, 1)}</td>
                  <td>${fmtNum(tr.stacked_bank_volume_m3, 1)}</td>
                  <td>${sw ? "On" : "Off"}</td>
                </tr>`;
              }).join("") || `<tr><td colspan="5" style="color:var(--muted)">No mobile trommels</td></tr>`}
            </tbody>
          </table>
        </div>
        ${selTr ? `
        <div class="ed-form-grid">
          <label class="ed-field"><span>${"recovered_gold_grams" in selTr ? "recovered_gold_grams" : "gold_grams"}</span><input type="number" step="any" id="ed-tr-gold" value="${selTr.recovered_gold_grams ?? selTr.gold_grams ?? 0}" /></label>
          <label class="ed-field"><span>washed_bank_volume_m3</span><input type="number" step="any" id="ed-tr-wash" value="${selTr.washed_bank_volume_m3 ?? 0}" /></label>
          <label class="ed-field"><span>stacked_bank_volume_m3</span><input type="number" step="any" id="ed-tr-stack" value="${selTr.stacked_bank_volume_m3 ?? 0}" /></label>
        </div>
        <div class="ed-btn-row" style="justify-content:space-between">
          <label class="ed-check"><input type="checkbox" id="ed-tr-sw" ${("master_switch_on" in selTr ? selTr.master_switch_on : selTr.powered) ? "checked" : ""} /> ${"master_switch_on" in selTr ? "master_switch_on" : "powered"}</label>
          <button class="amber-btn" onclick="applyTrommelUpdate()">Apply</button>
        </div>` : ""}
      </div>
    </div>

    <div class="ed-card">
      <h2>Cleanup Ledger (${ledger.length})</h2>
      <div class="ed-table-wrap">
        <table class="ed-table">
          <thead><tr><th>#</th><th>Gold (g)</th><th>Washed (m³)</th><th>Mean Pay Grade</th><th>Est. Value (EUR)</th></tr></thead>
          <tbody>
            ${ledger.map((e, i) => `<tr class="${selectedGoldLedgerIdx === i ? "selected" : ""}" onclick="selectGoldItem('ledger', ${i})">
              <td>${i}</td>
              <td>${fmtNum(e.gold_grams, 2)}</td>
              <td>${fmtNum(e.washed_bank_volume_m3, 1)}</td>
              <td>${fmtNum(e.mean_pay_grade, 3)}</td>
              <td>€ ${fmtNum(e.estimated_value_eur, 0)}</td>
            </tr>`).join("") || `<tr><td colspan="5" style="color:var(--muted)">No cleanup ledger entries</td></tr>`}
          </tbody>
        </table>
      </div>
      ${selGL ? `
      <div class="ed-form-grid">
        <label class="ed-field"><span>gold_grams</span><input type="number" step="any" id="ed-gl-gold" value="${selGL.gold_grams ?? 0}" /></label>
        <label class="ed-field"><span>washed_bank_volume_m3</span><input type="number" step="any" id="ed-gl-wash" value="${selGL.washed_bank_volume_m3 ?? 0}" /></label>
        <label class="ed-field"><span>mean_pay_grade</span><input type="number" step="any" id="ed-gl-grade" value="${selGL.mean_pay_grade ?? 0}" /></label>
        <label class="ed-field"><span>estimated_value_eur</span><input type="number" step="any" id="ed-gl-val" value="${selGL.estimated_value_eur ?? 0}" /></label>
      </div>
      <div class="ed-btn-row"><button class="amber-btn" onclick="applyGoldLedgerUpdate()">Apply Entry</button></div>` : ""}
    </div>`;
}

function selectGoldItem(kind, idx) {
  if (kind === "pallet") selectedPalletIdx = idx;
  else if (kind === "wp") selectedWashPlantIdx = idx;
  else if (kind === "tr") selectedTrommelIdx = idx;
  else if (kind === "ledger") selectedGoldLedgerIdx = idx;
  renderGoldPage(editorData.gold);
}

function applyGoldMultiply() {
  const factor = parseFloat(document.getElementById("ed-gold-mult").value);
  if (Number.isFinite(factor) && factor >= 0) editorAction("gold_multiply", { factor });
}

function applyGoldPalletUpdate() {
  if (selectedPalletIdx === null) return;
  const conc = {};
  document.querySelectorAll(".ed-pal-conc").forEach(el => {
    conc[el.dataset.key] = parseFloat(el.value) || 0;
  });
  editorAction("gold_pallet_update", {
    idx: selectedPalletIdx,
    fields: {
      washed_fraction: parseFloat(document.getElementById("ed-pal-wf").value) || 0,
      concentrate: conc
    }
  });
}

function applyWashPlantUpdate() {
  if (selectedWashPlantIdx === null) return;
  editorAction("gold_wash_plant_update", {
    idx: selectedWashPlantIdx,
    fields: {
      recovered_gold_grams: parseFloat(document.getElementById("ed-wp-gold").value) || 0,
      washed_bank_volume_m3: parseFloat(document.getElementById("ed-wp-wash").value) || 0,
      stacked_bank_volume_m3: parseFloat(document.getElementById("ed-wp-stack").value) || 0,
      powered: document.getElementById("ed-wp-pow").checked
    }
  });
}

function applyTrommelUpdate() {
  if (selectedTrommelIdx === null) return;
  const tr = (editorData.gold && editorData.gold.trommels || [])[selectedTrommelIdx] || {};
  const goldKey = "recovered_gold_grams" in tr ? "recovered_gold_grams" : "gold_grams";
  const swKey = "master_switch_on" in tr ? "master_switch_on" : "powered";
  editorAction("gold_trommel_update", {
    idx: selectedTrommelIdx,
    fields: {
      [goldKey]: parseFloat(document.getElementById("ed-tr-gold").value) || 0,
      washed_bank_volume_m3: parseFloat(document.getElementById("ed-tr-wash").value) || 0,
      stacked_bank_volume_m3: parseFloat(document.getElementById("ed-tr-stack").value) || 0,
      [swKey]: document.getElementById("ed-tr-sw").checked
    }
  });
}

function applyGoldLedgerUpdate() {
  if (selectedGoldLedgerIdx === null) return;
  editorAction("gold_ledger_update", {
    idx: selectedGoldLedgerIdx,
    fields: {
      gold_grams: parseFloat(document.getElementById("ed-gl-gold").value) || 0,
      washed_bank_volume_m3: parseFloat(document.getElementById("ed-gl-wash").value) || 0,
      mean_pay_grade: parseFloat(document.getElementById("ed-gl-grade").value) || 0,
      estimated_value_eur: parseFloat(document.getElementById("ed-gl-val").value) || 0
    }
  });
}

// --- Raw Editor Page ---
function rawKey(section, path) {
  return `${section}\0${JSON.stringify(path)}`;
}

function addRawNode(opts) {
  const id = rawNodeStore.length;
  const node = { id, childrenIds: [], loaded: false, expanded: false, truncated: 0, ...opts };
  rawNodeStore.push(node);
  rawNodeByKey.set(rawKey(node.section, node.path), id);
  return id;
}

function renderRawPage(rawRoots) {
  const root = document.getElementById("ed-page-raw");
  if (!root) return;
  if (!document.getElementById("raw-tree")) {
    root.innerHTML = `
      <div class="raw-split">
        <div class="raw-pane">
          <div class="ed-btn-row">
            <input type="text" id="raw-search-q" class="ed-input" style="flex:1" placeholder="Search keys or values..." onkeydown="if(event.key==='Enter')runRawSearch()" />
            <button class="amber-btn" onclick="runRawSearch()">Search</button>
          </div>
          <div id="raw-tree" class="raw-tree"></div>
        </div>
        <div class="raw-pane">
          <div id="raw-selected-panel" style="display:flex;flex-direction:column;gap:8px"></div>
          <div style="border-top:1px solid var(--border);padding-top:8px;display:flex;flex-direction:column;gap:6px">
            <h2 style="font-size:11px;text-transform:uppercase;letter-spacing:0.7px;color:var(--muted)">Add to selected object or array</h2>
            <div class="ed-btn-row">
              <input type="text" id="raw-add-key" class="ed-input" style="flex:1" placeholder="Key (for object)" />
              <input type="text" id="raw-add-val" class="ed-input" style="flex:1.4" placeholder='Value or JSON e.g. {"a":1}' />
              <button onclick="applyRawAdd()">Add</button>
            </div>
          </div>
          <div style="border-top:1px solid var(--border);padding-top:8px;display:flex;flex-direction:column;gap:6px;flex:1;min-height:0">
            <h2 style="font-size:11px;text-transform:uppercase;letter-spacing:0.7px;color:var(--muted)">Search results <span id="raw-hits-cnt"></span></h2>
            <div id="raw-hits" class="raw-hits"><div style="color:var(--muted);padding:6px;font-size:11px">Run a search to list matching paths.</div></div>
          </div>
        </div>
      </div>`;
  }
  rebuildRawTree(rawRoots || []);
  renderRawSelectedPanel();
  renderRawSearchResults();
}

async function rebuildRawTree(rawRoots) {
  rawNodeStore = [];
  rawNodeByKey = new Map();
  for (const r of rawRoots) {
    addRawNode({
      section: r.key,
      path: [],
      label: r.label,
      type: r.type || "section",
      size_bytes: r.size_bytes,
      editable: false,
      expandable: Boolean(r.editable),
      edit_val: null,
      summary: `${fmtBytes(r.size_bytes)}${r.editable ? "" : " (too large)"}`,
      depth: 0
    });
  }
  const expandedList = Array.from(rawExpandedKeys).map(k => {
    const idx = k.indexOf("\0");
    return { sec: k.slice(0, idx), path: JSON.parse(k.slice(idx + 1)) };
  }).sort((a, b) => a.path.length - b.path.length);

  for (const item of expandedList) {
    const id = rawNodeByKey.get(rawKey(item.sec, item.path));
    if (id !== undefined && rawNodeStore[id].expandable) {
      await fetchRawChildren(id);
      rawNodeStore[id].expanded = true;
    }
  }
  renderRawTreeDOM();
}

async function fetchRawChildren(nodeId) {
  const n = rawNodeStore[nodeId];
  if (!n || !n.expandable) return;
  const qs = `section=${encodeURIComponent(n.section)}&path=${encodeURIComponent(JSON.stringify(n.path))}`;
  const res = await fetch(`/api/editor/raw-node?${qs}`);
  const data = await res.json();
  if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
  n.childrenIds = (data.children || []).map(ch => addRawNode({
    section: n.section,
    path: [...n.path, ch.key],
    label: String(ch.key),
    type: ch.type,
    editable: ch.editable,
    expandable: ch.expandable,
    edit_val: ch.edit_val,
    summary: ch.summary,
    depth: n.depth + 1
  }));
  n.loaded = true;
  n.truncated = data.truncated || 0;
}

function renderRawTreeDOM() {
  const treeEl = document.getElementById("raw-tree");
  if (!treeEl) return;
  const lines = [];
  const selKey = rawSelected ? rawKey(rawSelected.section, rawSelected.path) : null;

  function visit(nodeId) {
    const n = rawNodeStore[nodeId];
    if (!n) return;
    const isSel = selKey === rawKey(n.section, n.path);
    const pad = n.depth * 14;
    const icon = n.expandable ? (n.expanded ? "▾" : "▸") : "·";
    lines.push(`<div id="raw-row-${n.id}" class="raw-row${isSel ? " selected" : ""}" style="padding-left:${pad + 6}px" onclick="onRawRowClick(event, ${n.id})">
      <span class="raw-toggle" onclick="onRawToggleClick(event, ${n.id})">${icon}</span>
      <span class="raw-key">${escHtml(n.label)}</span>
      <span class="raw-type">[${escHtml(n.type)}]</span>
      <span class="raw-val">${escHtml(n.summary)}</span>
    </div>`);
    if (n.expanded) {
      for (const cid of n.childrenIds) visit(cid);
      if (n.truncated > 0) {
        lines.push(`<div style="padding-left:${pad + 26}px;color:var(--muted);font-size:11px">... ${n.truncated} more items truncated</div>`);
      }
    }
  }
  for (let i = 0; i < rawNodeStore.length; i++) {
    if (rawNodeStore[i].depth === 0) visit(i);
  }
  treeEl.innerHTML = lines.join("");
}

function onRawRowClick(ev, nodeId) {
  if (ev.target && ev.target.classList.contains("raw-toggle")) return;
  selectRawNode(nodeId);
}

async function onRawToggleClick(ev, nodeId) {
  ev.stopPropagation();
  const n = rawNodeStore[nodeId];
  if (!n || !n.expandable) return;
  const key = rawKey(n.section, n.path);
  if (n.expanded) {
    n.expanded = false;
    rawExpandedKeys.delete(key);
    renderRawTreeDOM();
    return;
  }
  try {
    if (!n.loaded) await fetchRawChildren(nodeId);
    n.expanded = true;
    rawExpandedKeys.add(key);
    renderRawTreeDOM();
  } catch (err) {
    setEditorStatus(`✕ ${err.message}`, "var(--vermilion)");
  }
}

function selectRawNode(nodeId) {
  const n = rawNodeStore[nodeId];
  if (!n) return;
  rawSelected = {
    section: n.section,
    path: n.path,
    type: n.type,
    editable: n.editable,
    edit_val: n.edit_val
  };
  renderRawTreeDOM();
  renderRawSelectedPanel();
}

function renderRawSelectedPanel() {
  const panel = document.getElementById("raw-selected-panel");
  if (!panel) return;
  if (!rawSelected) {
    panel.innerHTML = `<div style="color:var(--muted);font-size:12px">Select any node in the tree or search results.</div>`;
    return;
  }
  const pathText = rawSelected.path.length ? `${rawSelected.section}.${rawSelected.path.join(".")}` : rawSelected.section;
  const canSet = Boolean(rawSelected.editable);
  const canDel = rawSelected.path.length > 0;
  panel.innerHTML = `
    <div style="font-size:12px;word-break:break-all">
      <strong style="color:var(--accent)">${escHtml(pathText)}</strong>
      <span class="raw-type"> (${escHtml(rawSelected.type)})</span>
    </div>
    <div class="ed-btn-row">
      <input type="text" id="raw-val-input" class="ed-input" style="flex:1" ${canSet ? "" : "disabled"} value="${escHtml(rawSelected.edit_val ?? "")}" placeholder="${canSet ? "Scalar value" : "Container / non-scalar"}" />
      <button class="amber-btn" ${canSet ? "" : "disabled"} onclick="applyRawSet()">Apply value</button>
      <button class="danger-btn" style="width:auto" ${canDel ? "" : "disabled"} onclick="applyRawDelete()">Delete item</button>
    </div>`;
}

async function rawEditRequest(payload) {
  setEditorStatus("Applying raw edit...");
  try {
    const res = await fetch("/api/editor/raw-edit", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload)
    });
    const ov = await res.json();
    if (!res.ok || !ov.ok) throw new Error(ov.error || `HTTP ${res.status}`);
    if (payload.op === "delete") rawSelected = null;
    else if (payload.op === "set" && rawSelected) rawSelected.edit_val = payload.value;
    renderEditor(ov);
    setEditorStatus("✓ Raw edit staged (unsaved)", "var(--ok)");
  } catch (err) {
    setEditorStatus(`✕ ${err.message}`, "var(--vermilion)");
  }
}

function applyRawSet() {
  if (!rawSelected || !rawSelected.editable) return;
  const val = document.getElementById("raw-val-input").value;
  rawEditRequest({ op: "set", section: rawSelected.section, path: rawSelected.path, value: val });
}

function applyRawDelete() {
  if (!rawSelected || !rawSelected.path.length) return;
  rawEditRequest({ op: "delete", section: rawSelected.section, path: rawSelected.path });
}

function applyRawAdd() {
  if (!rawSelected) {
    setEditorStatus("Select a parent object or array first.", "var(--orange)");
    return;
  }
  const key = document.getElementById("raw-add-key").value;
  const value = document.getElementById("raw-add-val").value;
  rawEditRequest({ op: "add", section: rawSelected.section, path: rawSelected.path, key, value });
}

async function runRawSearch() {
  const qEl = document.getElementById("raw-search-q");
  const q = qEl ? qEl.value.trim() : "";
  if (!q) {
    rawSearchResults = [];
    renderRawSearchResults();
    return;
  }
  setEditorStatus(`Searching "${q}"...`);
  try {
    const res = await fetch(`/api/editor/raw-search?q=${encodeURIComponent(q)}`);
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    rawSearchResults = data.results || [];
    renderRawSearchResults();
    setEditorStatus(`Found ${rawSearchResults.length} match(es).`, "var(--ok)");
  } catch (err) {
    setEditorStatus(`✕ Search failed: ${err.message}`, "var(--vermilion)");
  }
}

function renderRawSearchResults() {
  const el = document.getElementById("raw-hits");
  const cnt = document.getElementById("raw-hits-cnt");
  if (!el) return;
  if (cnt) cnt.textContent = rawSearchResults.length ? `(${rawSearchResults.length})` : "";
  if (!rawSearchResults.length) {
    el.innerHTML = `<div style="color:var(--muted);padding:6px;font-size:11px">No results.</div>`;
    return;
  }
  el.innerHTML = rawSearchResults.map((hit, i) => `
    <div class="raw-hit" onclick="selectRawSearchHit(${i})">
      <div><strong style="color:var(--cyan)">${escHtml(hit.section)}</strong>.${escHtml(hit.path_str)} <span class="raw-type">[${escHtml(hit.type)}]</span></div>
      <div style="color:var(--muted);overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${escHtml(hit.summary)}</div>
    </div>`).join("");
}

async function selectRawSearchHit(idx) {
  const hit = rawSearchResults[idx];
  if (!hit) return;
  try {
    for (let k = 0; k < hit.path.length; k++) {
      const prefix = hit.path.slice(0, k);
      const id = rawNodeByKey.get(rawKey(hit.section, prefix));
      if (id !== undefined && rawNodeStore[id].expandable) {
        if (!rawNodeStore[id].loaded) await fetchRawChildren(id);
        rawNodeStore[id].expanded = true;
        rawExpandedKeys.add(rawKey(hit.section, prefix));
      }
    }
    renderRawTreeDOM();
    const targetId = rawNodeByKey.get(rawKey(hit.section, hit.path));
    if (targetId !== undefined) {
      selectRawNode(targetId);
      const rowEl = document.getElementById(`raw-row-${targetId}`);
      if (rowEl) rowEl.scrollIntoView({ block: "nearest" });
    } else {
      const canEdit = hit.type !== "map" && hit.type !== "array" && hit.type !== "bytes";
      rawSelected = { section: hit.section, path: hit.path, type: hit.type, editable: canEdit, edit_val: hit.summary };
      renderRawSelectedPanel();
    }
  } catch (err) {
    setEditorStatus(`✕ ${err.message}`, "var(--vermilion)");
  }
}

// --- Save Info Page ---
function renderInfoPage(info) {
  const root = document.getElementById("ed-page-info");
  if (!root || !info) return;
  const sections = info.sections || [];
  const backups = info.backups || [];
  if (selectedBackupName && !backups.some(b => b.name === selectedBackupName)) {
    selectedBackupName = null;
  }

  root.innerHTML = `
    <div class="ed-grid">
      <div class="ed-card">
        <h2>Save File Summary</h2>
        <div class="kv"><span class="k">Path</span><span class="v" style="word-break:break-all;text-align:right;max-width:70%">${escHtml(info.path)}</span></div>
        <div class="kv"><span class="k">Size</span><span class="v">${info.file_size_mb} MB</span></div>
        <div class="kv"><span class="k">File Format</span><span class="v">${escHtml(info.save_format_label || (info.save_format_version ? "v" + info.save_format_version : "—"))}</span></div>
        ${showCommitIds() ? `<div class="kv"><span class="k">Commit Seq</span><span class="v">#${info.commit_seq}</span></div>` : ""}
        <div class="kv"><span class="k">Baseline</span><span class="v">${escHtml(info.baseline || "—")}</span></div>
        <div class="kv"><span class="k">Campaign Extension</span><span class="v">${info.has_campaign ? "Present" : "Absent"}</span></div>
      </div>

      <div class="ed-card">
        <h2>Save Metadata</h2>
        <div class="ed-form-grid">
          <label class="ed-field"><span>Autosave label</span><input type="text" id="ed-meta-disp" value="${escHtml(info.display_name ?? "")}" /></label>
          <label class="ed-field"><span>Play time (seconds)</span><input type="number" step="1" id="ed-meta-pt" value="${info.play_time_seconds ?? 0}" /></label>
          <label class="ed-field"><span>Slot name in Load menu</span><input type="text" id="ed-meta-slot" value="${escHtml(info.slot_save_name ?? "")}" /></label>
        </div>
        <div class="ed-btn-row"><button class="amber-btn" onclick="applyMetaUpdate()">Apply</button></div>
      </div>
    </div>

    <div class="ed-grid">
      <div class="ed-card">
        <h2>World Data Sections (${sections.length})</h2>
        <div class="ed-table-wrap">
          <table class="ed-table">
            <thead><tr><th>Name</th><th>Size</th><th>Editable</th></tr></thead>
            <tbody>
              ${sections.map(s => `<tr>
                <td>${escHtml(s.name)}</td>
                <td>${fmtBytes(s.size_bytes)}</td>
                <td style="color:${s.editable ? "var(--ok)" : "var(--muted)"}">${s.editable ? "Yes" : "No"}</td>
              </tr>`).join("")}
            </tbody>
          </table>
        </div>
      </div>

      <div class="ed-card">
        <div style="display:flex;justify-content:space-between;align-items:center">
          <h2>Editor Backups (${backups.length})</h2>
          <button onclick="loadEditorState()">Refresh</button>
        </div>
        <div class="ed-table-wrap">
          <table class="ed-table">
            <thead><tr><th>Filename</th><th>Size</th></tr></thead>
            <tbody>
              ${backups.map((b, bi) => `<tr class="${selectedBackupName === b.name ? "selected" : ""}" onclick="selectBackup(${bi})">
                <td>${escHtml(b.name)}</td>
                <td>${b.size_mb} MB</td>
              </tr>`).join("") || `<tr><td colspan="2" style="color:var(--muted)">No backups in editor-backups/ yet</td></tr>`}
            </tbody>
          </table>
        </div>
        <div class="ed-btn-row">
          <button class="danger-btn" style="width:auto" ${selectedBackupName ? "" : "disabled"} onclick="restoreSelectedBackup()">Restore selected backup</button>
        </div>
      </div>
    </div>`;
}

function applyMetaUpdate() {
  editorAction("meta_update", {
    display_name: document.getElementById("ed-meta-disp").value,
    play_time_seconds: parseInt(document.getElementById("ed-meta-pt").value, 10) || 0,
    slot_save_name: document.getElementById("ed-meta-slot").value
  });
}

function selectBackup(idx) {
  const backups = (editorData.info && editorData.info.backups) || [];
  selectedBackupName = backups[idx] ? backups[idx].name : null;
  renderInfoPage(editorData.info);
}

async function restoreSelectedBackup() {
  if (!selectedBackupName) return;
  if (!window.confirm(`Restore backup ${selectedBackupName}? Current save will be backed up first.`)) return;
  setEditorStatus(`Restoring ${selectedBackupName}...`);
  showSaveBanner("saving", `Backing up current save & restoring ${selectedBackupName}...`);
  try {
    const res = await fetch("/api/editor/restore-backup", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ backup_name: selectedBackupName })
    });
    const data = await res.json();
    if (!res.ok || !data.ok) throw new Error(data.error || `HTTP ${res.status}`);
    APP_CONFIG.source_save = data.source_save;
    APP_CONFIG.export_save = data.export_save;
    APP_CONFIG.slots = data.slots || [];
    rawExpandedKeys.clear();
    rawSelected = null;
    await loadGridPayload(data.meta, data.blob_b64, true);
    populateSlotSelect(APP_CONFIG.slots, data.source_save);
    syncCommitIndicators(data.meta.commit_seq);
    if (data.editor) renderEditor(data.editor);
    const okMsg = `Restored ${data.backup_name} → ${data.restored_slot}${commitTag(data.meta.commit_seq)}`;
    setEditorStatus(`✓ ${okMsg}`, "var(--ok)");
    showSaveBanner("done", okMsg);
  } catch (err) {
    setEditorStatus(`✕ Restore failed: ${err.message}`, "var(--vermilion)");
    showSaveBanner("error", `Restore failed: ${err.message}`);
  }
}

async function init() {
  mapCanvas = document.getElementById("map");
  ctx = mapCanvas.getContext("2d");

  window.addEventListener("resize", resizeCanvas);
  resizeCanvas();
  populateSlotSelect(APP_CONFIG.slots || [], APP_CONFIG.source_save);
  initMaterialFilterUI();
  initSoilEditFields();
  captureUiPrefDefaults();
  loadUiPrefs();
  bindUiPrefsListeners();
  await loadGridPayload(META, BLOB_B64, false);
  if (APP_CONFIG.server_mode) {
    document.getElementById("slot-status").textContent = showCommitIds() ? `#${META.commit_seq}` : "";
    pollGameStatus();
    setInterval(pollGameStatus, 5000);
  } else {
    updateGameStatusBadge(false);
    const sn = document.getElementById("ed-static-notice");
    const sh = document.getElementById("editor-shell");
    if (sn) sn.style.display = "block";
    if (sh) sh.style.display = "none";
  }
  window.addEventListener("keydown", e => {
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s" && activeTab === "editor" && APP_CONFIG.server_mode) {
      e.preventDefault();
      saveEditorChanges();
    }
  });

  mapCanvas.addEventListener("mousedown", e => {
    if (e.button === 0 && mode === "inspect" && selectedEntity) {
      const entHandle = hitTestSelectedEntityHandle(e.clientX, e.clientY);
      if (entHandle) {
        const obj = getSelectedEntityObj(selectedEntity);
        const [gx, gz] = screenToGrid(e.clientX, e.clientY);
        const moveIntEl = document.getElementById("ent-move-interior");
        entityDrag = {
          kind: selectedEntity.kind,
          idx: selectedEntity.idx,
          entityKey: getEntityKey(selectedEntity.kind, obj, selectedEntity.idx),
          mode: entHandle,
          startGrid: [gx, gz],
          origX: Number(obj.x),
          origZ: Number(obj.z),
          origYaw: getEntityYaw(obj),
          moveInterior: moveIntEl ? Boolean(moveIntEl.checked) : true,
        };
        mapCanvas.style.cursor = entHandle === "rotate" ? "grabbing" : "move";
        return;
      }
    }
    if (e.button === 0 && mode === "plan") {
      if (planShapeMode === "box" && planBox) {
        const handle = hitTestPlanBox(e.clientX, e.clientY);
        if (handle) {
          const [gx, gz] = screenToGrid(e.clientX, e.clientY);
          planDrag = { handle, startGrid: [gx, gz], orig: { ...planBox } };
          mapCanvas.style.cursor = cursorForHandle(handle);
          return;
        }
      } else if (planShapeMode !== "box" && planPoints.length > 0) {
        const pPinHit = hitTestPlanPin(e.clientX, e.clientY);
        if (pPinHit !== null) {
          planPointDragIdx = pPinHit;
          mapCanvas.style.cursor = "grabbing";
          return;
        }
      }
    }
    if (e.button === 0 && mode === "road" && roadPoints.length > 0) {
      const pinHit = hitTestRoadPin(e.clientX, e.clientY);
      if (pinHit !== null) {
        roadDragIdx = pinHit;
        mapCanvas.style.cursor = "grabbing";
        return;
      }
    }
    if (e.button === 0 && mode === "pipe" && pipeDraft) {
      const ph = hitTestPipeDraft(e.clientX, e.clientY);
      if (ph) {
        const [gx, gz] = screenToGrid(e.clientX, e.clientY);
        pipeDraftDrag = { mode: ph, startGrid: [gx, gz], origX: pipeDraft.x, origZ: pipeDraft.z, origYaw: pipeDraft.yaw };
        mapCanvas.style.cursor = ph === "rotate" ? "grabbing" : "move";
        return;
      }
    }
    if (e.button === 0 && mode === "wash_plant" && wpDraft) {
      const wh = hitTestWpDraft(e.clientX, e.clientY);
      if (wh) {
        const [gx, gz] = screenToGrid(e.clientX, e.clientY);
        const cfg = getWpAddConfig();
        wpDraftDrag = {
          mode: wh,
          startGrid: [gx, gz],
          origX: wpDraft.x,
          origZ: wpDraft.z,
          origYaw: wpDraft.yaw,
          origMargins: { front: cfg.padFront, rear: cfg.padRear, left: cfg.padLeft, right: cfg.padRight },
        };
        mapCanvas.style.cursor = wh === "rotate" ? "grabbing" : (wh === "move" ? "move" : "ns-resize");
        return;
      }
    }
    if (e.button !== 0 && e.button !== 1) return;
    if (e.button === 1) e.preventDefault();
    isDragging = true; didDrag = false; dragButton = e.button;
    dragStart = [e.clientX, e.clientY, camX, camY];
  });
  mapCanvas.addEventListener("contextmenu", e => {
    if (mode === "road") {
      const pinHit = hitTestRoadPin(e.clientX, e.clientY);
      if (pinHit !== null) {
        e.preventDefault();
        removeRoadPoint(pinHit);
      }
    } else if (mode === "plan" && planShapeMode !== "box") {
      const pPinHit = hitTestPlanPin(e.clientX, e.clientY);
      if (pPinHit !== null) {
        e.preventDefault();
        planPoints.splice(pPinHit, 1);
        if (planPointDragIdx === pPinHit) planPointDragIdx = null;
        else if (planPointDragIdx !== null && planPointDragIdx > pPinHit) planPointDragIdx -= 1;
        computePlan();
        drawOverlay();
      }
    }
  });
  mapCanvas.addEventListener("auxclick", e => {
    if (e.button === 1) e.preventDefault();
  });
  window.addEventListener("mousemove", e => {
    if (pipeDraftDrag) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      if (pipeDraftDrag.mode === "rotate") {
        const [ogx, ogz] = worldToGrid(pipeDraftDrag.origX, pipeDraftDrag.origZ);
        const vx = gx - ogx, vz = gz - ogz;
        if (Math.hypot(vx, vz) > 1e-4) {
          let ang = Math.atan2(vx, vz);
          if (e.shiftKey) ang = Math.round(ang / (Math.PI / 12)) * (Math.PI / 12);
          pipeDraft = { x: pipeDraftDrag.origX, z: pipeDraftDrag.origZ, yaw: ang };
        }
      } else {
        const dxM = (gx - pipeDraftDrag.startGrid[0]) * CELL;
        const dzM = (gz - pipeDraftDrag.startGrid[1]) * CELL;
        pipeDraft = {
          x: Math.max(-HALF, Math.min(HALF, pipeDraftDrag.origX + dxM)),
          z: Math.max(-HALF, Math.min(HALF, pipeDraftDrag.origZ + dzM)),
          yaw: pipeDraftDrag.origYaw,
        };
      }
      updatePipeAddPreview();
    } else if (wpDraftDrag) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      if (wpDraftDrag.mode === "rotate") {
        const [ogx, ogz] = worldToGrid(wpDraftDrag.origX, wpDraftDrag.origZ);
        const vx = gx - ogx, vz = gz - ogz;
        if (Math.hypot(vx, vz) > 1e-4) {
          let ang = Math.atan2(vx, vz);
          if (e.shiftKey) ang = Math.round(ang / (Math.PI / 12)) * (Math.PI / 12);
          wpDraft = { x: wpDraftDrag.origX, z: wpDraftDrag.origZ, yaw: ang };
        }
      } else if (wpDraftDrag.mode === "move") {
        const dxM = (gx - wpDraftDrag.startGrid[0]) * CELL;
        const dzM = (gz - wpDraftDrag.startGrid[1]) * CELL;
        wpDraft = {
          x: Math.max(-HALF, Math.min(HALF, wpDraftDrag.origX + dxM)),
          z: Math.max(-HALF, Math.min(HALF, wpDraftDrag.origZ + dzM)),
          yaw: wpDraftDrag.origYaw,
        };
      } else {
        const cfg = getWpAddConfig();
        const useDep = cfg.deployed || cfg.padUseDeployed;
        const [wx, wz] = gridToWorld(gx, gz);
        const dxW = wx - wpDraft.x, dzW = wz - wpDraft.z;
        const cy = Math.cos(wpDraft.yaw), sy = Math.sin(wpDraft.yaw);
        const lx = dxW * cy - dzW * sy;
        const ly = dxW * sy + dzW * cy;
        const padBox = computeWpPadBox(
          wpDraft.x, wpDraft.z, wpDraft.yaw, useDep,
          cfg.padFront, cfg.padRear, cfg.padLeft, cfg.padRight,
          cfg.entityType, cfg
        );
        const baseL = padBox.effBaseL ?? padBox.baseL;
        const baseR = padBox.effBaseR ?? padBox.baseR;
        const baseF = padBox.baseF;
        const baseB = padBox.baseB;
        const snap = v => Math.round(Math.max(0, Math.min(40, v)) * 2) / 2;
        if (wpDraftDrag.mode === "front") document.getElementById("wp-pad-front").value = String(snap(ly - baseF));
        else if (wpDraftDrag.mode === "rear") document.getElementById("wp-pad-rear").value = String(snap(-ly - baseB));
        else if (wpDraftDrag.mode === "left") document.getElementById("wp-pad-left").value = String(snap(-lx - baseL));
        else if (wpDraftDrag.mode === "right") document.getElementById("wp-pad-right").value = String(snap(lx - baseR));
      }
      updateWashPlantAddPreview();
    } else if (entityDrag) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      if (entityDrag.mode === "rotate") {
        const [ogx, ogz] = worldToGrid(entityDrag.origX, entityDrag.origZ);
        const vx = gx - ogx, vz = gz - ogz;
        if (Math.hypot(vx, vz) > 1e-4) {
          let ang = Math.atan2(vx, vz);
          if (e.shiftKey) ang = Math.round(ang / (Math.PI / 12)) * (Math.PI / 12);
          applyLocalEntityPose(entityDrag.kind, entityDrag.idx, entityDrag.origX, entityDrag.origZ, ang, entityDrag.moveInterior);
        }
      } else {
        const dxM = (gx - entityDrag.startGrid[0]) * CELL;
        const dzM = (gz - entityDrag.startGrid[1]) * CELL;
        applyLocalEntityPose(entityDrag.kind, entityDrag.idx, entityDrag.origX + dxM, entityDrag.origZ + dzM, entityDrag.origYaw, entityDrag.moveInterior);
      }
      syncSelectedEntityMoveInputs();
      drawOverlay();
    } else if (planPointDragIdx !== null) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      planPoints[planPointDragIdx] = [Math.max(0, Math.min(W - 1, gx)), Math.max(0, Math.min(W - 1, gz))];
      computePlan();
      drawOverlay();
    } else if (roadDragIdx !== null) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      let ngx = Math.max(0, Math.min(W - 1, gx));
      let ngz = Math.max(0, Math.min(W - 1, gz));
      const br = roadBranches[activeRoadIdx];
      if (roadDragIdx === 0 && br.attachStart && br.parentBranch !== null) {
        const proj = projectPointOntoRoadCenterline(ngx, ngz, br.parentBranch);
        if (proj) { ngx = proj.gx; ngz = proj.gz; }
      } else if (roadDragIdx === roadPoints.length - 1 && roadPoints.length > 1 && br.attachEnd && br.endParentBranch !== null) {
        const proj = projectPointOntoRoadCenterline(ngx, ngz, br.endParentBranch);
        if (proj) { ngx = proj.gx; ngz = proj.gz; }
      }
      roadPoints[roadDragIdx] = [ngx, ngz];
      resnapChildBranches(activeRoadIdx);
      updateRoadPreview();
    } else if (planDrag) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      const orig = planDrag.orig;
      const h = planDrag.handle;
      if (h === "rotate") {
        const vx = gx - orig.cx, vz = gz - orig.cz;
        if (Math.hypot(vx, vz) > 1e-4) {
          let ang = Math.atan2(vx, -vz);
          if (e.shiftKey) ang = Math.round(ang / (Math.PI / 12)) * (Math.PI / 12);
          planBox = { ...orig, angle: ang };
        }
      } else if (h === "move") {
        const dx = gx - planDrag.startGrid[0], dz = gz - planDrag.startGrid[1];
        planBox = {
          ...orig,
          cx: Math.max(0, Math.min(W - 1, orig.cx + dx)),
          cz: Math.max(0, Math.min(W - 1, orig.cz + dz))
        };
      } else {
        const [lx, lz] = planGridToLocal(gx, gz, orig);
        let lx0 = -orig.hw, lx1 = orig.hw, lz0 = -orig.hh, lz1 = orig.hh;
        const maxSpan = W - 1;
        if (h.includes("w")) lx0 = lx;
        if (h.includes("e")) lx1 = lx;
        if (h.includes("n")) lz0 = lz;
        if (h.includes("s")) lz1 = lz;
        if (lx1 - lx0 < 1) {
          if (h.includes("w")) lx0 = lx1 - 1; else lx1 = lx0 + 1;
        } else if (lx1 - lx0 > maxSpan) {
          if (h.includes("w")) lx0 = lx1 - maxSpan; else lx1 = lx0 + maxSpan;
        }
        if (lz1 - lz0 < 1) {
          if (h.includes("n")) lz0 = lz1 - 1; else lz1 = lz0 + 1;
        } else if (lz1 - lz0 > maxSpan) {
          if (h.includes("n")) lz0 = lz1 - maxSpan; else lz1 = lz0 + maxSpan;
        }
        const [ncx, ncz] = planLocalToGrid((lx0 + lx1) / 2, (lz0 + lz1) / 2, orig);
        planBox = {
          cx: Math.max(0, Math.min(W - 1, ncx)),
          cz: Math.max(0, Math.min(W - 1, ncz)),
          hw: (lx1 - lx0) / 2,
          hh: (lz1 - lz0) / 2,
          angle: orig.angle
        };
      }
      computePlan(false);
      drawOverlay();
    } else if (isDragging) {
      const dx = e.clientX - dragStart[0], dy = e.clientY - dragStart[1];
      if (Math.hypot(dx, dy) > 4) didDrag = true;
      camX = dragStart[2] - dx / zoom;
      camY = dragStart[3] - dy / zoom;
      drawOverlay();
    } else if (e.target === mapCanvas) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      const [wx, wz] = gridToWorld(gx, gz);
      document.getElementById("hud-coords").textContent = `X ${wx.toFixed(0)}  Z ${wz.toFixed(0)}`;
      if (mode === "plan") {
        if (planShapeMode === "box" && planBox) {
          mapCanvas.style.cursor = cursorForHandle(hitTestPlanBox(e.clientX, e.clientY));
        } else if (planShapeMode !== "box") {
          if (hitTestPlanPin(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "grab";
          else if (hitTestPlanEdge(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "copy";
          else mapCanvas.style.cursor = "crosshair";
        } else {
          mapCanvas.style.cursor = "crosshair";
        }
      } else if (mode === "road") {
        if (hitTestRoadPin(e.clientX, e.clientY) !== null) {
          mapCanvas.style.cursor = "grab";
        } else if (hitTestRoadSegment(e.clientX, e.clientY) !== null) {
          mapCanvas.style.cursor = "copy";
        } else {
          mapCanvas.style.cursor = "crosshair";
        }
      } else if (mode === "pipe") {
        const ph = pipeDraft ? hitTestPipeDraft(e.clientX, e.clientY) : null;
        mapCanvas.style.cursor = ph === "rotate" ? "grab" : (ph === "move" ? "move" : "crosshair");
      } else if (mode === "wash_plant") {
        const wh = wpDraft ? hitTestWpDraft(e.clientX, e.clientY) : null;
        mapCanvas.style.cursor = wh === "rotate" ? "grab" : (wh === "move" ? "move" : (wh ? "ns-resize" : "crosshair"));
      } else if (mode === "inspect") {
        const entH = selectedEntity ? hitTestSelectedEntityHandle(e.clientX, e.clientY) : null;
        if (entH === "rotate") mapCanvas.style.cursor = "grab";
        else if (entH === "move") mapCanvas.style.cursor = "move";
        else if (hitTestSelectable(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "pointer";
        else mapCanvas.style.cursor = "crosshair";
      } else {
        mapCanvas.style.cursor = "crosshair";
      }
    }
  });
  window.addEventListener("mouseup", e => {
    if (pipeDraftDrag) {
      pipeDraftDrag = null;
      mapCanvas.style.cursor = "crosshair";
      return;
    }
    if (wpDraftDrag) {
      wpDraftDrag = null;
      mapCanvas.style.cursor = "crosshair";
      return;
    }
    if (entityDrag) {
      const d = entityDrag;
      entityDrag = null;
      const obj = getSelectedEntityObj({ kind: d.kind, idx: d.idx });
      if (obj) {
        const [egx, egz] = worldToGrid(obj.x, obj.z);
        inspectPoint(egx, egz);
      } else {
        drawOverlay();
      }
      mapCanvas.style.cursor = "crosshair";
      return;
    }
    if (planPointDragIdx !== null) {
      planPointDragIdx = null;
      if (mode === "plan" && planShapeMode !== "box") {
        if (hitTestPlanPin(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "grab";
        else if (hitTestPlanEdge(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "copy";
        else mapCanvas.style.cursor = "crosshair";
      } else {
        mapCanvas.style.cursor = "crosshair";
      }
      return;
    }
    if (roadDragIdx !== null) {
      roadDragIdx = null;
      if (mode === "road") {
        if (hitTestRoadPin(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "grab";
        else if (hitTestRoadSegment(e.clientX, e.clientY) !== null) mapCanvas.style.cursor = "copy";
        else mapCanvas.style.cursor = "crosshair";
      } else {
        mapCanvas.style.cursor = "crosshair";
      }
      return;
    }
    if (planDrag) {
      planDrag = null;
      mapCanvas.style.cursor = (mode === "plan" && planBox)
        ? cursorForHandle(hitTestPlanBox(e.clientX, e.clientY))
        : "crosshair";
      return;
    }
    if (!isDragging) return;
    isDragging = false;
    if (!didDrag && dragButton === 0 && e.target === mapCanvas) {
      const [gx, gz] = screenToGrid(e.clientX, e.clientY);
      if (gx < 0 || gx >= W || gz < 0 || gz >= W) return;
      if (mode === "inspect") {
        const hit = hitTestSelectable(e.clientX, e.clientY);
        if (hit !== null) {
          selectedEntity = hit;
          const obj = getSelectedEntityObj(hit);
          if (obj) {
            const [egx, egz] = worldToGrid(obj.x, obj.z);
            inspectPoint(egx, egz);
          } else {
            inspectPoint(gx, gz);
          }
        } else {
          selectedEntity = null;
          inspectPoint(gx, gz);
        }
      } else if (mode === "slice") {
        if (!sliceA || sliceB) { sliceA = [gx, gz]; sliceB = null; drawOverlay(); }
        else { sliceB = [gx, gz]; drawOverlay(); plotSlice(); }
      } else if (mode === "plan") {
        if (planShapeMode === "box") {
          if (!planA || planBox) {
            planA = [gx, gz]; planBox = null;
            computePlan();
            drawOverlay();
          } else {
            const x0 = Math.min(planA[0], gx), x1 = Math.max(planA[0], gx);
            const z0 = Math.min(planA[1], gz), z1 = Math.max(planA[1], gz);
            planBox = {
              cx: (x0 + x1) / 2,
              cz: (z0 + z1) / 2,
              hw: Math.max(0.5, (x1 - x0) / 2),
              hh: Math.max(0.5, (z1 - z0) / 2),
              angle: 0
            };
            planA = null;
            drawOverlay();
            computePlan();
          }
        } else {
          const edgeHit = planPoints.length >= 2 ? hitTestPlanEdge(e.clientX, e.clientY) : null;
          if (edgeHit !== null) {
            planPoints.splice(edgeHit.insertIdx + 1, 0, [gx, gz]);
          } else {
            planPoints.push([gx, gz]);
          }
          computePlan();
          drawOverlay();
        }
      } else if (mode === "road") {
        const br = roadBranches[activeRoadIdx];
        if (activeRoadIdx > 0 && roadPoints.length === 0) {
          const hit = hitTestOtherRoad(e.clientX, e.clientY, activeRoadIdx, activeRoadIdx, 20);
          if (hit) {
            br.parentBranch = hit.branchIdx;
            br.attachStart = true;
            roadPoints.push([hit.gx, hit.gz]);
          } else {
            br.parentBranch = null;
            br.attachStart = false;
            roadPoints.push([gx, gz]);
          }
          updateRoadPreview();
        } else if (e.shiftKey && activeRoadIdx > 0 && roadPoints.length >= 1) {
          const hit = hitTestOtherRoad(e.clientX, e.clientY, activeRoadIdx, activeRoadIdx, 20);
          if (hit) {
            br.endParentBranch = hit.branchIdx;
            br.attachEnd = true;
            roadPoints.push([hit.gx, hit.gz]);
          } else {
            roadPoints.push([gx, gz]);
          }
          updateRoadPreview();
        } else {
          const segHit = roadPoints.length >= 2 ? hitTestRoadSegment(e.clientX, e.clientY) : null;
          if (segHit !== null) {
            roadPoints.splice(segHit.insertIdx + 1, 0, [gx, gz]);
          } else {
            const otherHit = (roadPoints.length >= 2 && roadBranches.length > 1)
              ? hitTestOtherRoad(e.clientX, e.clientY, roadBranches.length, activeRoadIdx, 10)
              : null;
            if (otherHit) {
              selectRoadBranch(otherHit.branchIdx);
              return;
            }
            roadPoints.push([gx, gz]);
          }
          resnapChildBranches(activeRoadIdx);
          updateRoadPreview();
        }
      } else if (mode === "pipe") {
        const [wx, wz] = gridToWorld(gx, gz);
        if (e.shiftKey && pipeDraft) {
          const dx = wx - pipeDraft.x, dz = wz - pipeDraft.z;
          const dist = Math.hypot(dx, dz);
          if (dist >= 1.2) {
            pipeDraft.yaw = Math.atan2(dx, dz);
            const cnt = Math.max(1, Math.min(40, Math.round(dist / 2.4) + 1));
            const cntEl = document.getElementById("pipe-add-count");
            if (cntEl) cntEl.value = String(cnt);
          }
        } else {
          pipeDraft = {
            x: Math.max(-HALF, Math.min(HALF, Math.round(wx * 2) / 2)),
            z: Math.max(-HALF, Math.min(HALF, Math.round(wz * 2) / 2)),
            yaw: pipeDraft ? pipeDraft.yaw : 0,
          };
        }
        updatePipeAddPreview();
      } else if (mode === "wash_plant") {
        const [wx, wz] = gridToWorld(gx, gz);
        wpDraft = {
          x: Math.max(-HALF, Math.min(HALF, Math.round(wx * 2) / 2)),
          z: Math.max(-HALF, Math.min(HALF, Math.round(wz * 2) / 2)),
          yaw: wpDraft ? wpDraft.yaw : 0,
        };
        updateWashPlantAddPreview();
      }
    }
  });
  document.getElementById("map-wrap").addEventListener("wheel", e => {
    e.preventDefault();
    if (e.deltaY === 0) return;
    const scale = e.deltaMode === 1 ? 32 : (e.deltaMode === 2 ? 400 : 1);
    const dy = Math.max(-240, Math.min(240, e.deltaY * scale));
    const [gx, gz] = screenToGrid(e.clientX, e.clientY);
    const factor = Math.exp(-dy * 0.0018);
    zoom = Math.max(0.4, Math.min(40, zoom * factor));
    const [ngx, ngz] = screenToGrid(e.clientX, e.clientY);
    camX += gx - ngx; camY += gz - ngz;
    drawOverlay();
  }, { passive: false });

  document.getElementById("slice-canvas").addEventListener("mousemove", e => {
    if (!sliceSamples.length) return;
    const c = e.target;
    const r = c.getBoundingClientRect();
    const pw = Math.max(1, c.width - 58);
    const t = Math.max(0, Math.min(1, (e.clientX - r.left - 44) / pw));
    drawSliceChart(Math.round(t * (sliceSamples.length - 1)));
  });
  document.getElementById("slice-wrap").addEventListener("wheel", e => {
    const wrap = e.currentTarget;
    if (wrap.scrollWidth > wrap.clientWidth && e.deltaY !== 0 && !e.shiftKey) {
      e.preventDefault();
      wrap.scrollLeft += e.deltaY;
    }
  }, { passive: false });

  document.getElementById("loading").style.display = "none";
}

init();
</script>
</body>
</html>
"""


def list_slot_files(slots_dir: Path) -> list[dict]:
    """List available .groundwork-simulator save files in slots_dir."""
    if not slots_dir.is_dir():
        return []
    files = [
        p for p in slots_dir.glob("*.groundwork-simulator")
        if p.is_file() and not p.name.endswith(".tmp")
    ]
    files.sort(key=lambda p: (".previous." in p.name.lower(), p.name.lower()))
    return [{"name": p.name, "size_mb": round(p.stat().st_size / 1e6, 1)} for p in files]


def resolve_slot_file(slots_dir: Path, slot_name: str) -> Path:
    """Validate and resolve a plain .groundwork-simulator filename inside slots_dir."""
    if not isinstance(slot_name, str) or not slot_name:
        raise ValueError("Missing slot filename.")
    if "/" in slot_name or "\\" in slot_name or ".." in slot_name or Path(slot_name).name != slot_name:
        raise ValueError("Invalid slot filename.")
    if not slot_name.endswith(".groundwork-simulator"):
        raise ValueError("Slot file must end with .groundwork-simulator.")
    root = slots_dir.resolve()
    candidate = (root / slot_name).resolve()
    if candidate.parent != root or not candidate.is_file():
        raise ValueError(f"Save slot not found: {slot_name}")
    return candidate


def render_html(header_json: dict, b64_blob: str, app_config: dict) -> str:
    return (
        HTML_TEMPLATE
        .replace("__META_JSON__", json.dumps(header_json, separators=(",", ":")))
        .replace("__APP_CONFIG_JSON__", json.dumps(app_config, separators=(",", ":")))
        .replace("__BLOB_B64__", b64_blob)
    )


def run_server(
    host: str,
    port: int,
    source_save: Path,
    export_save: Path,
    terrain_ctx: dict,
    header_json: dict,
    b64_blob: str,
    custom_export_slot: Path | None = None,
    open_browser: bool = True,
):
    """Serve the interactive map, slot switching, and marker-pole export requests."""
    state_lock = threading.Lock()
    slots_dir = source_save.parent
    state = {
        "save_path": source_save,
        "export_save": export_save,
        "header_json": header_json,
        "b64_blob": b64_blob,
        "terrain_ctx": terrain_ctx,
        "editor": None,
    }

    class MapHandler(BaseHTTPRequestHandler):
        def _get_editor(self) -> se.SaveEditorState:
            """Return the active SaveEditorState (caller must hold state_lock)."""
            if state["editor"] is None:
                state["editor"] = se.SaveEditorState(state["save_path"])
            return state["editor"]

        def _resolve_target(self, req_slot: str | None, need_tctx: bool = False):
            """Resolve (target_src, target_dst, active_tctx) under state_lock."""
            if custom_export_slot is not None:
                return state["save_path"], custom_export_slot, state["terrain_ctx"]
            if req_slot and req_slot != state["save_path"].name:
                slot_path = resolve_slot_file(slots_dir, req_slot)
                tctx = build_payload(slot_path)[2] if need_tctx else None
                return slot_path, slot_path, tctx
            return state["save_path"], state["export_save"], state["terrain_ctx"]

        def _send_json(self, code: int, obj: dict):
            body = json.dumps(obj, separators=(",", ":")).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _read_json_body(self) -> dict:
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                raise ValueError("Invalid Content-Length")
            if length <= 0 or length > 1_048_576:
                raise ValueError("Request body size out of range")
            payload = json.loads(self.rfile.read(length).decode("utf-8"))
            if not isinstance(payload, dict):
                raise ValueError("Expected JSON object")
            return payload

        def _parse_box(self, payload: dict) -> dict:
            """Extract rotated box or multi-point polygon region from a JSON request body."""
            raw_poly = payload.get("polygon")
            if raw_poly is not None:
                if not isinstance(raw_poly, list) or len(raw_poly) < 3:
                    raise ValueError("polygon must be a list of at least 3 [gx, gz] pairs.")
                poly: list[list[float]] = []
                for pt in raw_poly:
                    if not isinstance(pt, (list, tuple)) or len(pt) < 2:
                        raise ValueError("Each polygon vertex must be a [gx, gz] numeric pair.")
                    gx, gz = float(pt[0]), float(pt[1])
                    if not (math.isfinite(gx) and math.isfinite(gz)):
                        raise ValueError("Polygon vertex coordinates must be finite.")
                    poly.append([gx, gz])
                xs = [p[0] for p in poly]
                zs = [p[1] for p in poly]
                return {
                    "polygon": poly,
                    "cx": 0.5 * (min(xs) + max(xs)),
                    "cz": 0.5 * (min(zs) + max(zs)),
                    "hw": max(0.5, 0.5 * (max(xs) - min(xs))),
                    "hh": max(0.5, 0.5 * (max(zs) - min(zs))),
                    "angle": 0.0,
                }
            return {
                "cx": float(payload["cx"]),
                "cz": float(payload["cz"]),
                "hw": float(payload["hw"]),
                "hh": float(payload["hh"]),
                "angle": float(payload.get("angle", 0.0)),
            }

        def _parse_road_args(self, payload: dict) -> dict:
            """Extract validated road-builder arguments from a JSON payload."""
            raw_waypoints = payload.get("waypoints")
            if raw_waypoints is not None:
                if not isinstance(raw_waypoints, list) or len(raw_waypoints) < 2:
                    raise ValueError("waypoints must be a list of at least 2 [gx, gz] pairs.")
                waypoints = []
                for pt in raw_waypoints:
                    if not isinstance(pt, (list, tuple)) or len(pt) < 2:
                        raise ValueError("Each waypoint must be a [gx, gz] numeric pair.")
                    waypoints.append([float(pt[0]), float(pt[1])])
            else:
                ax = float(payload["ax"])
                az = float(payload["az"])
                bx = float(payload["bx"])
                bz = float(payload["bz"])
                waypoints = [[ax, az], [bx, bz]]

            parsed_branches = None
            raw_branches = payload.get("branches")
            if isinstance(raw_branches, list) and raw_branches:
                parsed_branches = []
                for bi, br in enumerate(raw_branches):
                    if not isinstance(br, dict):
                        raise ValueError(f"Branch {bi + 1} must be an object.")
                    b_raw_wps = br.get("waypoints")
                    if not isinstance(b_raw_wps, list) or len(b_raw_wps) < 2:
                        raise ValueError(f"Branch {bi + 1} requires at least 2 [gx, gz] waypoints.")
                    b_wps = []
                    for pt in b_raw_wps:
                        if not isinstance(pt, (list, tuple)) or len(pt) < 2:
                            raise ValueError(f"Branch {bi + 1} waypoint must be a [gx, gz] pair.")
                        b_wps.append([float(pt[0]), float(pt[1])])
                    parsed_branches.append({
                        "waypoints": b_wps,
                        "parent_branch": int(br["parent_branch"]) if br.get("parent_branch") is not None else None,
                        "attach_start": bool(br.get("attach_start", br.get("parent_branch") is not None)),
                        "end_parent_branch": int(br["end_parent_branch"]) if br.get("end_parent_branch") is not None else None,
                        "attach_end": bool(br.get("attach_end", False)),
                        "road_width_m": float(br["road_width_m"]) if br.get("road_width_m") is not None else None,
                        "curve_mode": str(br["curve_mode"]) if br.get("curve_mode") else None,
                        "road_mode": str(br["road_mode"]) if br.get("road_mode") else None,
                        "max_slope_deg": float(br["max_slope_deg"]) if br.get("max_slope_deg") is not None else None,
                        "planned_slope_deg": float(br["planned_slope_deg"]) if br.get("planned_slope_deg") is not None else None,
                        "level_anchor": str(br["level_anchor"]) if br.get("level_anchor") else None,
                    })

            raw_mat = payload.get("material_id")
            return {
                "waypoints": waypoints,
                "curve_mode": str(payload.get("curve_mode") or ("smooth" if "waypoints" in payload else "segmented")),
                "road_width_m": float(payload.get("road_width_m") if payload.get("road_width_m") is not None else 7.0),
                "road_mode": str(payload.get("road_mode") or "constant_grade"),
                "max_slope_deg": float(payload.get("max_slope_deg") if payload.get("max_slope_deg") is not None else 6.0),
                "planned_slope_deg": float(payload.get("planned_slope_deg") if payload.get("planned_slope_deg") is not None else 0.0),
                "level_anchor": str(payload.get("level_anchor") or "high"),
                "edge_blend_m": float(payload.get("edge_blend_m") if payload.get("edge_blend_m") is not None else 4.0),
                "material_id": None if raw_mat is None or raw_mat == "" else int(raw_mat),
                "firm_road": bool(payload.get("firm_road", True)),
                "clear_buried_layers": bool(payload.get("clear_buried_layers", False)),
                "branches": parsed_branches,
            }

        def _parse_soil_edit_args(self, payload: dict) -> dict:
            """Extract validated soil-box edit arguments from a JSON payload."""
            grade_mode = payload.get("grade_mode")
            return {
                "edits": payload.get("edits") or {},
                "clear_buried_layers": bool(payload.get("clear_buried_layers", False)),
                "grade_mode": grade_mode,
                "level_to_high": bool(payload.get("level_to_high", False)),
                "edge_blend_m": float(payload.get("edge_blend_m") or 0.0),
                "slope_dir": str(payload.get("slope_dir") or "north_south"),
                "slope_angle_deg": float(
                    payload.get("slope_angle_deg") if payload.get("slope_angle_deg") is not None else 6.0
                ),
                "slope_anchor": str(payload.get("slope_anchor") or "match_ends"),
            }

        def _parse_add_wash_plant_args(self, payload: dict) -> dict:
            """Extract validated wash-plant placement/relocation and adjustable ground-pad arguments."""
            raw_mat = payload.get("material_id")
            raw_ty = payload.get("target_height_m")
            raw_idx = payload.get("existing_raw_idx")
            raw_sid = payload.get("existing_stable_id")
            return {
                "x": float(payload["x"]),
                "z": float(payload["z"]),
                "yaw": float(payload.get("yaw") or 0.0),
                "deployed": bool(payload.get("deployed", False)),
                "fix_ground": bool(payload.get("fix_ground", True)),
                "pad_use_deployed_footprint": bool(payload.get("pad_use_deployed_footprint", True)),
                "pad_front_m": float(payload["pad_front_m"]) if payload.get("pad_front_m") is not None else 4.0,
                "pad_rear_m": float(payload["pad_rear_m"]) if payload.get("pad_rear_m") is not None else 4.0,
                "pad_left_m": float(payload["pad_left_m"]) if payload.get("pad_left_m") is not None else 4.0,
                "pad_right_m": float(payload["pad_right_m"]) if payload.get("pad_right_m") is not None else 4.0,
                "edge_blend_m": float(payload["edge_blend_m"]) if payload.get("edge_blend_m") is not None else 4.0,
                "pad_height_mode": str(payload.get("pad_height_mode") or "level_avg"),
                "target_height_m": None if raw_ty is None or raw_ty == "" else float(raw_ty),
                "material_id": None if raw_mat is None or raw_mat == "" or int(raw_mat) < 0 else int(raw_mat),
                "firm_pad": bool(payload.get("firm_pad", True)),
                "dry_around_pad": bool(payload.get("dry_around_pad", True)),
                "clear_buried_layers": bool(payload.get("clear_buried_layers", False)),
                "hopper_ground_level": bool(payload.get("hopper_ground_level", False)),
                "hopper_drop_m": float(payload["hopper_drop_m"]) if payload.get("hopper_drop_m") is not None else 3.0,
                "water_pit": bool(payload.get("water_pit", False)),
                "pit_layout": str(payload.get("pit_layout") or "split"),
                "pit_depth_m": float(payload["pit_depth_m"]) if payload.get("pit_depth_m") is not None else 2.0,
                "pit_width_m": float(payload["pit_width_m"]) if payload.get("pit_width_m") is not None else 12.0,
                "pit_length_m": float(payload["pit_length_m"]) if payload.get("pit_length_m") is not None else 6.0,
                "drain_pipes": bool(payload.get("drain_pipes", False)),
                "drain_pipe_material": str(payload.get("drain_pipe_material") or "concrete"),
                "drain_direction": str(payload.get("drain_direction") or "both"),
                "drain_length_m": float(payload["drain_length_m"]) if payload.get("drain_length_m") is not None else 14.4,
                "drain_slope_pct": float(payload["drain_slope_pct"]) if payload.get("drain_slope_pct") is not None else 2.5,
                "drain_outfall_pit": bool(payload.get("drain_outfall_pit", True)),
                "drain_outfall_size_m": float(payload["drain_outfall_size_m"]) if payload.get("drain_outfall_size_m") is not None else 6.0,
                "action": str(payload.get("action") or "add"),
                "entity_type": str(payload.get("entity_type") or "wash_plant"),
                "plant_kind": str(payload.get("plant_kind") or "tw2x"),
                "existing_raw_idx": None if raw_idx is None or raw_idx == "" else int(raw_idx),
                "existing_stable_id": None if raw_sid is None or raw_sid == "" else raw_sid,
            }

        def do_GET(self):
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            qs = urllib.parse.parse_qs(parsed.query)
            if path in ("/", "/index.html"):
                with state_lock:
                    cfg = {
                        "server_mode": True,
                        "source_save": state["save_path"].name,
                        "export_save": state["export_save"].name,
                        "slots": list_slot_files(slots_dir),
                        "show_commit_ids": bool(ACTIVE_RUNTIME_CONFIG.get("show_commit_ids", False)),
                    }
                    page = render_html(state["header_json"], state["b64_blob"], cfg).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(page)))
                self.end_headers()
                self.wfile.write(page)
            elif path == "/api/status":
                with state_lock:
                    status = {
                        "ok": True,
                        "server_mode": True,
                        "source_save": state["save_path"].name,
                        "export_save": state["export_save"].name,
                        "existing_poles": state["header_json"]["stats"]["marker_poles"],
                        "commit_seq": state["header_json"]["commit_seq"],
                        "slots": list_slot_files(slots_dir),
                    }
                self._send_json(200, status)
            elif path == "/api/slots":
                with state_lock:
                    resp = {
                        "ok": True,
                        "active_slot": state["save_path"].name,
                        "export_slot": state["export_save"].name,
                        "slots": list_slot_files(slots_dir),
                    }
                self._send_json(200, resp)
            elif path == "/api/editor/game-status":
                self._send_json(200, {"ok": True, "game_running": se.is_game_running()})
            elif path == "/api/editor/state":
                try:
                    with state_lock:
                        ov = self._get_editor().get_editor_overview()
                    self._send_json(200, ov)
                except (ValueError, KeyError, IndexError, TypeError) as exc:
                    self._send_json(400, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(500, {"ok": False, "error": str(exc)})
            elif path == "/api/editor/raw-node":
                try:
                    section = qs.get("section", [""])[0]
                    raw_path_str = qs.get("path", ["[]"])[0] or "[]"
                    path_list = json.loads(raw_path_str)
                    if not isinstance(path_list, list):
                        raise ValueError("path must be a JSON list")
                    with state_lock:
                        res = self._get_editor().raw_children(section, path_list)
                    self._send_json(200, res)
                except (ValueError, KeyError, IndexError, TypeError, json.JSONDecodeError) as exc:
                    self._send_json(400, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(500, {"ok": False, "error": str(exc)})
            elif path == "/api/soil-point":
                try:
                    gx = int(qs.get("gx", [""])[0])
                    gz = int(qs.get("gz", [""])[0])
                    with state_lock:
                        res = se.get_point_soil_state(state["terrain_ctx"], gx, gz)
                    self._send_json(200, res)
                except (ValueError, KeyError, IndexError, TypeError) as exc:
                    self._send_json(400, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(500, {"ok": False, "error": str(exc)})
            elif path == "/api/editor/raw-search":
                try:
                    q = qs.get("q", [""])[0]
                    with state_lock:
                        results = self._get_editor().raw_search(q)
                    self._send_json(200, {"ok": True, "results": results})
                except (ValueError, KeyError, IndexError, TypeError) as exc:
                    self._send_json(400, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(500, {"ok": False, "error": str(exc)})
            else:
                self._send_json(404, {"ok": False, "error": "Not found"})

        def do_POST(self):
            path = urllib.parse.urlparse(self.path).path
            try:
                if path == "/api/load-slot":
                    payload = self._read_json_body()
                    with state_lock:
                        slot_name = payload.get("slot") or state["save_path"].name
                        slot_path = resolve_slot_file(slots_dir, slot_name)
                        new_hdr, new_blob, new_tctx = build_payload(slot_path)
                        new_export = custom_export_slot if custom_export_slot is not None else slot_path
                        state["save_path"] = slot_path
                        state["export_save"] = new_export
                        state["header_json"] = new_hdr
                        state["b64_blob"] = new_blob
                        state["terrain_ctx"] = new_tctx
                        state["editor"] = None
                        resp = {
                            "ok": True,
                            "meta": new_hdr,
                            "blob_b64": new_blob,
                            "source_save": slot_path.name,
                            "export_save": new_export.name,
                            "slots": list_slot_files(slots_dir),
                        }
                    self._send_json(200, resp)
                    return

                if path == "/api/delete-pallets":
                    payload = self._read_json_body()
                    mode = str(payload.get("mode") or "pipe")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, _ = self._resolve_target(req_slot, need_tctx=False)
                        result = delete_pallets_from_save(target_src, target_dst, mode)
                        if target_dst.resolve() == state["save_path"].resolve():
                            if result["deleted_count"] > 0:
                                removed_set = set(result["deleted_ids"])
                                state["header_json"]["commit_seq"] = result["commit_seq"]
                                state["header_json"]["pallets"] = [
                                    p for p in state["header_json"].get("pallets", [])
                                    if int(p.get("stable_id") or 0) not in removed_set
                                ]
                                state["header_json"]["stats"]["pallets"] = len(state["header_json"]["pallets"])
                                state["editor"] = None
                            result["pallets"] = state["header_json"].get("pallets", [])
                    self._send_json(200, result)
                    return

                if path == "/api/export-poles":
                    payload = self._read_json_body()
                    poles = payload.get("poles")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = export_marker_poles_to_save(target_src, target_dst, poles, active_tctx)
                        if target_dst.resolve() == state["save_path"].resolve():
                            state["header_json"]["commit_seq"] = result["commit_seq"]
                            state["header_json"]["stats"]["marker_poles"] = result["total_poles"]
                            state["editor"] = None
                    self._send_json(200, result)
                    return

                if path == "/api/drain-water":
                    payload = self._read_json_body()
                    box = self._parse_box(payload)
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.drain_water_in_box(
                            target_src,
                            target_dst,
                            box,
                            active_tctx,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if result.get("drained_cells", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            state["header_json"]["commit_seq"] = result["commit_seq"]
                            state["editor"] = None
                    self._send_json(200, result)
                    return

                if path == "/api/soil-box-stats":
                    payload = self._read_json_body()
                    box = self._parse_box(payload)
                    with state_lock:
                        result = se.get_box_soil_stats(state["terrain_ctx"], box)
                    self._send_json(200, result)
                    return

                if path == "/api/soil-box-edit":
                    payload = self._read_json_body()
                    box = self._parse_box(payload)
                    req_slot = payload.get("slot")
                    soil_args = self._parse_soil_edit_args(payload)
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.edit_soil_in_box(
                            target_src,
                            target_dst,
                            box,
                            active_tctx,
                            **soil_args,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if result.get("edited_cells", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            needs_reload = (result.get("grade_mode") or "none") != "none" or float(result.get("edge_blend_m") or 0.0) > 0.0
                            if needs_reload:
                                new_hdr, new_blob, new_tctx = build_payload(target_dst)
                                state["header_json"] = new_hdr
                                state["b64_blob"] = new_blob
                                state["terrain_ctx"] = new_tctx
                                state["editor"] = None
                                result["meta"] = new_hdr
                                result["blob_b64"] = new_blob
                                result["box_stats"] = se.get_box_soil_stats(new_tctx, box)
                            else:
                                state["header_json"]["commit_seq"] = result["commit_seq"]
                                state["editor"] = None
                    self._send_json(200, result)
                    return

                if path == "/api/build-road":
                    payload = self._read_json_body()
                    road_args = self._parse_road_args(payload)
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.build_road_along_path(
                            target_src,
                            target_dst,
                            terrain_ctx=active_tctx,
                            **road_args,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if result.get("edited_cells", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/move-entities":
                    payload = self._read_json_body()
                    moves = payload.get("moves")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.move_entities_in_save(
                            target_src,
                            target_dst,
                            moves,
                            active_tctx,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if (result.get("moved_count", 0) > 0 or result.get("co_moved_count", 0) > 0) and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/add-pipes":
                    payload = self._read_json_body()
                    pipes_in = payload.get("pipes")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.add_pipes_in_save(
                            target_src,
                            target_dst,
                            pipes_in,
                            active_tctx,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        result["added_stable_ids"] = [_js_safe_id(s) for s in result.get("added_stable_ids", [])]
                        if result.get("added_count", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/delete-pipes":
                    payload = self._read_json_body()
                    pipe_targets = payload.get("pipes")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, _ = self._resolve_target(req_slot, need_tctx=False)
                        result = se.delete_pipes_in_save(
                            target_src,
                            target_dst,
                            pipe_targets,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        result["deleted_stable_ids"] = [_js_safe_id(s) for s in result.get("deleted_stable_ids", [])]
                        if result.get("deleted_count", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/edit-water-sources":
                    payload = self._read_json_body()
                    edits = payload.get("edits")
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, _ = self._resolve_target(req_slot, need_tctx=False)
                        result = se.edit_water_sources_in_save(
                            target_src,
                            target_dst,
                            edits,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if result.get("changed_count", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/add-wash-plant":
                    payload = self._read_json_body()
                    wp_args = self._parse_add_wash_plant_args(payload)
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.add_wash_plant_in_save(
                            target_src,
                            target_dst,
                            terrain_ctx=active_tctx,
                            **wp_args,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        result["stable_id"] = _js_safe_id(result.get("stable_id"))
                        result["added_pipe_stable_ids"] = [_js_safe_id(s) for s in result.get("added_pipe_stable_ids", [])]
                        if target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                    self._send_json(200, result)
                    return

                if path == "/api/apply-batch":
                    payload = self._read_json_body()
                    operations = payload.get("operations")
                    if not isinstance(operations, list) or not operations or len(operations) > 200:
                        raise ValueError("operations must be a non-empty list of at most 200 items.")
                    req_slot = payload.get("slot")
                    with state_lock:
                        if se.is_game_running():
                            raise RuntimeError("Groundwork Simulator is running. Quit the game before applying queued edits.")
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        backup_info = run_save_backup()
                        ed_bak_src = target_dst if target_dst.is_file() else target_src
                        ed_bak = se.create_editor_backup(ed_bak_src)

                        target_dst.parent.mkdir(parents=True, exist_ok=True)
                        staging_tmp = target_dst.with_name(target_dst.name + ".batch.tmp")
                        cur_tctx = active_tctx
                        terrain_dirty = False
                        results: list[dict] = []
                        last_seq = None

                        try:
                            shutil.copyfile(target_src, staging_tmp)
                            i = 0
                            n_ops = len(operations)
                            while i < n_ops:
                                op = operations[i]
                                if not isinstance(op, dict):
                                    raise ValueError(f"Invalid queued operation at index {i}.")
                                op_type = str(op.get("type") or "")
                                op_payload = op.get("payload") if isinstance(op.get("payload"), dict) else op

                                if op_type == "entity_move":
                                    # Coalesce consecutive entity_move operations into a single save write.
                                    grouped_moves: list[dict] = []
                                    while i < n_ops:
                                        cur_op = operations[i]
                                        if not isinstance(cur_op, dict) or str(cur_op.get("type") or "") != "entity_move":
                                            break
                                        cur_p = cur_op.get("payload") if isinstance(cur_op.get("payload"), dict) else cur_op
                                        if isinstance(cur_p.get("moves"), list):
                                            grouped_moves.extend(cur_p["moves"])
                                        else:
                                            grouped_moves.append(cur_p)
                                        i += 1
                                    if terrain_dirty:
                                        cur_tctx = build_payload(staging_tmp)[2]
                                        terrain_dirty = False
                                    res = se.move_entities_in_save(
                                        staging_tmp,
                                        staging_tmp,
                                        grouped_moves,
                                        cur_tctx,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "entity_move", **res})
                                    continue

                                if op_type == "soil_edit":
                                    box = self._parse_box(op_payload)
                                    soil_args = self._parse_soil_edit_args(op_payload)
                                    res = se.edit_soil_in_box(
                                        staging_tmp,
                                        staging_tmp,
                                        box,
                                        cur_tctx,
                                        **soil_args,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    if res.get("edited_cells", 0) > 0:
                                        terrain_dirty = True
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "soil_edit", **res})
                                elif op_type == "drain_water":
                                    box = self._parse_box(op_payload)
                                    res = se.drain_water_in_box(
                                        staging_tmp,
                                        staging_tmp,
                                        box,
                                        cur_tctx,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "drain_water", **res})
                                elif op_type == "clear_tailings":
                                    box = self._parse_box(op_payload)
                                    res = se.clear_tailings_in_box(
                                        staging_tmp,
                                        staging_tmp,
                                        box,
                                        cur_tctx,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    if res.get("cleared_cells", 0) > 0:
                                        terrain_dirty = True
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "clear_tailings", **res})
                                elif op_type == "build_road":
                                    if terrain_dirty:
                                        cur_tctx = build_payload(staging_tmp)[2]
                                        terrain_dirty = False
                                    road_args = self._parse_road_args(op_payload)
                                    res = se.build_road_along_path(
                                        staging_tmp,
                                        staging_tmp,
                                        terrain_ctx=cur_tctx,
                                        **road_args,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    if res.get("edited_cells", 0) > 0:
                                        terrain_dirty = True
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "build_road", **res})
                                elif op_type == "export_poles":
                                    if terrain_dirty:
                                        cur_tctx = build_payload(staging_tmp)[2]
                                        terrain_dirty = False
                                    poles = op_payload.get("poles")
                                    res = export_marker_poles_to_save(
                                        staging_tmp,
                                        staging_tmp,
                                        poles,
                                        cur_tctx,
                                        run_backup=False,
                                    )
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "export_poles", **res})
                                elif op_type == "delete_pallets":
                                    pmode = str(op_payload.get("mode") or "pipe")
                                    res = delete_pallets_from_save(
                                        staging_tmp,
                                        staging_tmp,
                                        pmode,
                                        run_backup=False,
                                    )
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "delete_pallets", **res})
                                elif op_type == "add_pipes":
                                    if terrain_dirty:
                                        cur_tctx = build_payload(staging_tmp)[2]
                                        terrain_dirty = False
                                    res = se.add_pipes_in_save(
                                        staging_tmp,
                                        staging_tmp,
                                        op_payload.get("pipes"),
                                        cur_tctx,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    res["added_stable_ids"] = [_js_safe_id(s) for s in res.get("added_stable_ids", [])]
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "add_pipes", **res})
                                elif op_type == "delete_pipes":
                                    res = se.delete_pipes_in_save(
                                        staging_tmp,
                                        staging_tmp,
                                        op_payload.get("pipes"),
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    res["deleted_stable_ids"] = [_js_safe_id(s) for s in res.get("deleted_stable_ids", [])]
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "delete_pipes", **res})
                                elif op_type == "edit_water_sources":
                                    res = se.edit_water_sources_in_save(
                                        staging_tmp,
                                        staging_tmp,
                                        op_payload.get("edits"),
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "edit_water_sources", **res})
                                elif op_type == "add_wash_plant":
                                    if terrain_dirty:
                                        cur_tctx = build_payload(staging_tmp)[2]
                                        terrain_dirty = False
                                    wp_args = self._parse_add_wash_plant_args(op_payload)
                                    res = se.add_wash_plant_in_save(
                                        staging_tmp,
                                        staging_tmp,
                                        terrain_ctx=cur_tctx,
                                        **wp_args,
                                        run_backup_fn=None,
                                        check_game=False,
                                    )
                                    if res.get("edited_cells", 0) > 0:
                                        terrain_dirty = True
                                    res["stable_id"] = _js_safe_id(res.get("stable_id"))
                                    res["added_pipe_stable_ids"] = [_js_safe_id(s) for s in res.get("added_pipe_stable_ids", [])]
                                    last_seq = res.get("commit_seq", last_seq)
                                    results.append({"type": "add_wash_plant", **res})
                                else:
                                    raise ValueError(f"Unsupported queued operation type: {op_type!r}")
                                i += 1

                            os.replace(staging_tmp, target_dst)
                        except Exception:
                            if staging_tmp.exists():
                                staging_tmp.unlink(missing_ok=True)
                            raise

                        out_resp: dict = {
                            "ok": True,
                            "applied_count": len(operations),
                            "results": results,
                            "commit_seq": last_seq,
                            "target_name": target_dst.name,
                            "backup": backup_info,
                            "editor_backup": ed_bak,
                        }
                        if target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            out_resp["commit_seq"] = new_hdr["commit_seq"]
                            out_resp["meta"] = new_hdr
                            out_resp["blob_b64"] = new_blob
                        self._send_json(200, out_resp)
                    return

                if path == "/api/clear-tailings":
                    payload = self._read_json_body()
                    box = self._parse_box(payload)
                    req_slot = payload.get("slot")
                    with state_lock:
                        target_src, target_dst, active_tctx = self._resolve_target(req_slot, need_tctx=True)
                        result = se.clear_tailings_in_box(
                            target_src,
                            target_dst,
                            box,
                            active_tctx,
                            run_backup_fn=lambda src=target_src, dst=target_dst: run_pre_write_backups(dst if dst.is_file() else src),
                        )
                        if result.get("cleared_cells", 0) > 0 and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            state["editor"] = None
                            result["meta"] = new_hdr
                            result["blob_b64"] = new_blob
                            result["box_stats"] = se.get_box_soil_stats(new_tctx, box)
                    self._send_json(200, result)
                    return

                if path == "/api/editor/action":
                    payload = self._read_json_body()
                    action = str(payload.get("action") or "")
                    data = payload.get("data") or {}
                    with state_lock:
                        res = self._get_editor().apply_action(action, data)
                    self._send_json(200, res)
                    return

                if path == "/api/editor/raw-edit":
                    payload = self._read_json_body()
                    op = payload.get("op")
                    section = str(payload["section"])
                    raw_path = payload.get("path") or []
                    if not isinstance(raw_path, list):
                        raise ValueError("path must be a JSON list")
                    with state_lock:
                        ed = self._get_editor()
                        if op == "set":
                            val = payload.get("value", "")
                            ed.raw_set(section, raw_path, val if isinstance(val, str) else json.dumps(val))
                        elif op == "delete":
                            ed.raw_delete(section, raw_path)
                        elif op == "add":
                            ed.raw_add(section, raw_path, str(payload.get("key") or ""), payload.get("value", ""))
                        else:
                            raise ValueError(f"Unknown raw-edit op: {op!r}")
                        res = ed.get_editor_overview()
                    self._send_json(200, res)
                    return

                if path == "/api/editor/save":
                    self._read_json_body()
                    with state_lock:
                        target_dst = custom_export_slot if custom_export_slot is not None else state["export_save"]
                        res = self._get_editor().commit_edits(target_dst, run_backup_fn=run_save_backup)
                        if res.get("changed") and target_dst.resolve() == state["save_path"].resolve():
                            new_hdr, new_blob, new_tctx = build_payload(target_dst)
                            state["header_json"] = new_hdr
                            state["b64_blob"] = new_blob
                            state["terrain_ctx"] = new_tctx
                            res["meta"] = new_hdr
                            res["blob_b64"] = new_blob
                            res["slots"] = list_slot_files(slots_dir)
                        res["editor"] = self._get_editor().get_editor_overview()
                    self._send_json(200, res)
                    return

                if path == "/api/editor/discard":
                    self._read_json_body()
                    with state_lock:
                        state["editor"] = None
                        res = self._get_editor().get_editor_overview()
                    self._send_json(200, res)
                    return

                if path == "/api/editor/restore-backup":
                    payload = self._read_json_body()
                    backup_name = str(payload.get("backup_name") or "")
                    with state_lock:
                        res = se.restore_backup(slots_dir, backup_name, run_backup_fn=run_save_backup)
                        restored_path = resolve_slot_file(slots_dir, res["restored_slot"])
                        new_hdr, new_blob, new_tctx = build_payload(restored_path)
                        new_export = custom_export_slot if custom_export_slot is not None else restored_path
                        state["save_path"] = restored_path
                        state["export_save"] = new_export
                        state["header_json"] = new_hdr
                        state["b64_blob"] = new_blob
                        state["terrain_ctx"] = new_tctx
                        state["editor"] = None
                        out = {
                            **res,
                            "meta": new_hdr,
                            "blob_b64": new_blob,
                            "source_save": restored_path.name,
                            "export_save": new_export.name,
                            "slots": list_slot_files(slots_dir),
                            "editor": self._get_editor().get_editor_overview(),
                        }
                    self._send_json(200, out)
                    return

                self._send_json(404, {"ok": False, "error": "Not found"})
            except (ValueError, KeyError, IndexError, TypeError, json.JSONDecodeError, RuntimeError) as exc:
                self._send_json(400, {"ok": False, "error": str(exc)})
            except Exception as exc:
                self._send_json(500, {"ok": False, "error": str(exc)})

        def log_message(self, fmt, *args):
            print(f"[http] {self.address_string()} - {fmt % args}")

    server = ThreadingHTTPServer((host, port), MapHandler)
    actual_port = server.server_address[1]
    url = f"http://{host}:{actual_port}/"
    print(f"\nServing {APP_NAME} at:\n  {url}")
    print(f"Export target save: {export_save}")
    print("Press Ctrl+C to stop the server.")
    if open_browser:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nServer stopped.")
    finally:
        server.server_close()


def main(argv=None, default_html_name: str = "groundwork_live_map.html"):
    global ACTIVE_RUNTIME_CONFIG
    parser = argparse.ArgumentParser(
        description=f"{APP_NAME} — Groundwork Simulator interactive map, dig planner, and save editor."
    )
    parser.add_argument(
        "save_path",
        nargs="?",
        default=None,
        help="Path to .groundwork-simulator save file (defaults to mine_manager.config.json or auto-detected slot-01).",
    )
    parser.add_argument(
        "--config",
        default=None,
        help=f"Path to configuration JSON file (default: {CONFIG_FILENAME} next to this script).",
    )
    parser.add_argument(
        "--setup",
        action="store_true",
        help=f"Run the interactive path setup wizard and write {CONFIG_FILENAME}.",
    )
    parser.add_argument(
        "--show-config",
        action="store_true",
        help="Print all resolved paths, explanations, sources, and exit.",
    )
    parser.add_argument(
        "--saves-dir",
        default=None,
        help="Override the folder containing Groundwork Simulator save slots.",
    )
    parser.add_argument(
        "--baselines-dir",
        default=None,
        help="Override the folder containing read-only v6 terrain baseline files (*.gwi / *.gwb).",
    )
    parser.add_argument(
        "--backup-script",
        default=None,
        help="Override the optional external PowerShell backup script path (pass empty string to disable).",
    )
    parser.add_argument(
        "-o", "--output",
        default=None,
        help="Output static HTML path (writes static HTML and exits unless --serve is set).",
    )
    parser.add_argument(
        "--serve",
        action="store_true",
        help="Run the local HTTP server for live viewing and save editing.",
    )
    parser.add_argument(
        "--static",
        action="store_true",
        help="Write a static HTML file and exit without starting the local server.",
    )
    parser.add_argument(
        "--host",
        default=None,
        help=f"Bind host for local HTTP server (default: {DEFAULT_HOST}).",
    )
    parser.add_argument(
        "--port",
        type=int,
        default=None,
        help=f"Listen port for local HTTP server (default: {DEFAULT_PORT}).",
    )
    parser.add_argument(
        "--show-commit-ids",
        action=argparse.BooleanOptionalAction,
        default=None,
        help="Show/hide internal save commit numbers in the UI and terminal logs (default: false).",
    )
    parser.add_argument(
        "--export-slot",
        default=None,
        help="Target save path for edits (defaults to overwriting save_path in-place after backup).",
    )
    parser.add_argument(
        "--no-open",
        action="store_true",
        help="Do not automatically open the map in your browser.",
    )
    args = parser.parse_args(argv)

    config_path = Path(args.config) if args.config else _default_config_path()
    if args.setup:
        run_setup_wizard(config_path)
        return

    cli_overrides = {
        "saves_dir": args.saves_dir,
        "default_save": args.save_path,
        "baselines_dir": args.baselines_dir,
        "backup_script": args.backup_script,
        "output_html": args.output,
        "host": args.host,
        "port": args.port,
        "export_slot": args.export_slot,
        "show_commit_ids": args.show_commit_ids,
    }
    ACTIVE_RUNTIME_CONFIG = resolve_runtime_paths(
        config_path=config_path,
        cli_overrides=cli_overrides,
        default_html_name=default_html_name,
    )

    if args.show_config:
        print_resolved_config(ACTIVE_RUNTIME_CONFIG)
        return

    save_path = ACTIVE_RUNTIME_CONFIG["default_save"]
    if not save_path.is_file():
        sys.exit(
            f"Save file not found: {save_path}\n"
            "Run 'python mine_manager.py --setup' to configure your saves folder or pass a save path explicitly."
        )

    custom_export_slot = ACTIVE_RUNTIME_CONFIG["export_slot"]
    export_save = custom_export_slot if custom_export_slot is not None else save_path
    out_path = ACTIVE_RUNTIME_CONFIG["output_html"]
    host = ACTIVE_RUNTIME_CONFIG["host"]
    port = ACTIVE_RUNTIME_CONFIG["port"]

    header_json, b64_blob, terrain_ctx = build_payload(save_path)
    slots = list_slot_files(save_path.parent)

    static_cfg = {
        "server_mode": False,
        "source_save": save_path.name,
        "export_save": export_save.name,
        "slots": slots,
        "show_commit_ids": bool(ACTIVE_RUNTIME_CONFIG.get("show_commit_ids", False)),
    }
    static_html = render_html(header_json, b64_blob, static_cfg)

    write_static = args.static or args.output is not None or not args.serve
    if write_static:
        out_path.write_text(static_html, encoding="utf-8")
        print(f"\nWrote {APP_NAME} HTML to:\n  {out_path} ({out_path.stat().st_size / 1e6:.2f} MB)")

    should_serve = args.serve or (not args.static and args.output is None)
    if should_serve:
        run_server(
            host, port, save_path, export_save,
            terrain_ctx, header_json, b64_blob,
            custom_export_slot=custom_export_slot,
            open_browser=not args.no_open,
        )
    elif not args.no_open:
        webbrowser.open(out_path.as_uri())


if __name__ == "__main__":
    main()