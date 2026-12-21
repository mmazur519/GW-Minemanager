# Groundwork Mine Manager

Interactive map viewer, dig planner, and save editor for **Groundwork Simulator** (`GRNDW001`/`GRNDW002`/`GWCOMMIT` save format).

## Prerequisites

- **Python 3.10+**
- Install dependencies:

```powershell
pip install -r requirements.txt
```

## Quick Start

1. **(Optional) Run the interactive setup wizard** to inspect or customize any paths (creates a local, gitignored `mine_manager.config.json` with explanations for every setting):

```powershell
python mine_manager.py --setup
```

2. **Check resolved paths** before launching:

```powershell
python mine_manager.py --show-config
```

3. **Launch Groundwork Mine Manager** (builds the map and opens the local editor UI in your browser):

```powershell
python mine_manager.py --serve
```

To generate a read-only standalone HTML map without starting the server:

```powershell
python mine_manager.py --static --no-open
```

> **Legacy entry point:** `python groundwork_live_map.py` continues to work with the exact same configuration and flags (defaulting its HTML output to `groundwork_live_map.html`).

## Path & Server Configuration

All paths are resolved in this priority order (highest wins):

1. **CLI flags** (e.g. `--backup-script`, `--saves-dir`, `--baselines-dir`)
2. **Environment variables** (`MINE_MANAGER_*`)
3. **`mine_manager.config.json`** (created by `--setup`, or copied from [mine_manager.config.example.json](mine_manager.config.example.json))
4. **Automatic OS detection** (`%APPDATA%\groundwork-simulator\groundwork-simulator\data\saves\slots`)

Values in `mine_manager.config.json` support environment variables (like `%APPDATA%` or `$HOME`) and `~`.

| Setting | Env Variable | CLI Flag | Purpose / Default |
| --- | --- | --- | --- |
| `saves_dir` | `MINE_MANAGER_SAVES_DIR` | `--saves-dir` | Folder containing `slot-*.groundwork-simulator` save files. Blank auto-detects `%APPDATA%\groundwork-simulator\groundwork-simulator\data\saves\slots`. |
| `default_save` | `MINE_MANAGER_DEFAULT_SAVE` | *(positional `save_path`)* | Default slot filename or full path to load when no save argument is given. Blank picks `slot-01.groundwork-simulator` if present, otherwise the first `slot-*.groundwork-simulator`. |
| `baselines_dir` | `MINE_MANAGER_BASELINES_DIR` | `--baselines-dir` | Folder holding read-only v6 terrain baselines (`*.gwi` / `*.gwb`). Blank checks the sibling `baselines` folder next to `saves_dir`. |
| `backup_script` | `MINE_MANAGER_BACKUP_SCRIPT` | `--backup-script` | Optional external PowerShell backup script to run immediately before every save write. Blank skips it and uses built-in `editor-backups/` only. |
| `backup_shell` | `MINE_MANAGER_BACKUP_SHELL` | — | Optional shell executable for `backup_script` (e.g. `powershell.exe` or `pwsh`). Blank auto-detects Windows PowerShell or `pwsh` on `PATH`. |
| `export_slot` | `MINE_MANAGER_EXPORT_SLOT` | `--export-slot` | Optional alternate save file path or slot filename to write edits into instead of overwriting the opened save in-place. |
| `output_html` | `MINE_MANAGER_OUTPUT_HTML` | `-o` / `--output` | Optional output path for the generated standalone HTML map (`mine_manager.html` via `mine_manager.py`). |
| `host` | `MINE_MANAGER_HOST` | `--host` | Local web server bind host (default `127.0.0.1`). |
| `port` | `MINE_MANAGER_PORT` | `--port` | Local web server port (default `8765`). |
| `show_commit_ids` | `MINE_MANAGER_SHOW_COMMIT_IDS` | `--show-commit-ids` / `--no-show-commit-ids` | Show internal save commit numbers (e.g. `commit #4243` and `Commit Seq`) in the UI and terminal logs (default `false`). |

Use `--config <path>` to point Mine Manager at a different config file.

## Save Safety

- **Close Groundwork Simulator before writing edits.** On Windows, Mine Manager checks for `game.exe` before modifying saves.
- Every write creates a **timestamped backup** inside `<saves_dir>\editor-backups\` automatically — even when no external `backup_script` is configured.
- If you configure `backup_script` in `mine_manager.config.json`, Mine Manager runs it immediately before every save write and stops if it exits with an error.
- Never commit `mine_manager.config.json`, generated HTML files, or save files (`.gitignore` excludes `mine_manager.config.json`, `mine_manager.html`, and `groundwork_live_map.html`).
