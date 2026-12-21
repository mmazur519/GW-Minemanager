#!/usr/bin/env python3
"""
Groundwork Mine Manager
=======================
Primary launcher for the Groundwork Simulator map viewer, dig planner, and
save editor.

Requirements:
    pip install -r requirements.txt

Quick start:
    python mine_manager.py --setup        # Interactive path setup wizard
    python mine_manager.py --show-config  # Show resolved paths and status
    python mine_manager.py --serve        # Build map and start local editor server
    python mine_manager.py --static       # Generate mine_manager.html only
"""

import groundwork_live_map


if __name__ == "__main__":
    groundwork_live_map.main(default_html_name="mine_manager.html")
