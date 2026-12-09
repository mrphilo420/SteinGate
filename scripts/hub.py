#!/usr/bin/env python3
"""hub.py — unified switch-hub orchestrator for Project SteinGate Python tools.

Usage:
    python3 scripts/hub.py list [--group GROUP] [--json]
    python3 scripts/hub.py info <command> [--json]
    python3 scripts/hub.py run <command> [--] [args...]
    python3 scripts/hub.py doctor
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.pyhub.registry import dispatch, doctor, inspect_command, list_commands


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="hub.py",
        description="Project SteinGate Python switch-hub orchestrator.",
    )
    sub = parser.add_subparsers(dest="action", required=True)

    p_list = sub.add_parser("list", help="List all registered commands.")
    p_list.add_argument("--group", help="Filter by command group.")
    p_list.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_info = sub.add_parser("info", help="Show details for a command.")
    p_info.add_argument("command", help="Registered command name.")
    p_info.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_run = sub.add_parser("run", help="Run a registered command.")
    p_run.add_argument("command", help="Registered command name.")
    p_run.add_argument("args", nargs=argparse.REMAINDER, help="Arguments forwarded to the command.")

    sub.add_parser("doctor", help="Compile-check all pyhub modules and registered scripts.")

    ns = parser.parse_args(argv)

    if ns.action == "list":
        cmds = list_commands(ns.group)
        if ns.json:
            print(
                json.dumps(
                    [
                        {
                            "name": c.name,
                            "group": c.group,
                            "path": c.path,
                            "summary": c.summary,
                            "has_cli": c.has_cli,
                        }
                        for c in cmds
                    ],
                    indent=2,
                )
            )
            return 0
        current_group = None
        for c in cmds:
            if c.group != current_group:
                current_group = c.group
                print(f"\n[{current_group}]")
            print(f"  {c.name:<28} {c.path:<52} {c.summary}")
        return 0

    if ns.action == "info":
        try:
            meta = inspect_command(ns.command)
        except KeyError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        if ns.json:
            print(json.dumps(meta, indent=2))
            return 0
        print(f"Name    : {meta['name']}")
        print(f"Group   : {meta['group']}")
        print(f"Path    : {meta['path']}")
        print(f"CLI     : {meta['has_cli']}")
        print(f"Summary : {meta['summary']}")
        if meta["top_level_defs"]:
            print(f"Defs    : {', '.join(meta['top_level_defs'])}")
        if meta["docstring"]:
            print(f"\n{meta['docstring']}")
        return 0

    if ns.action == "run":
        fwd = list(ns.args)
        if fwd and fwd[0] == "--":
            fwd = fwd[1:]
        try:
            return dispatch(ns.command, fwd)
        except KeyError as exc:
            print(str(exc), file=sys.stderr)
            return 2

    if ns.action == "doctor":
        checks = doctor()
        ok_count = sum(1 for _, ok, _ in checks if ok)
        fail_count = len(checks) - ok_count
        for label, ok, msg in checks:
            if not ok:
                print(f"FAIL: {label}: {msg}", file=sys.stderr)
        print(f"doctor: {ok_count}/{len(checks)} passed, {fail_count} failed")
        return 0 if fail_count == 0 else 1

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
