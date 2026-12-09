#!/usr/bin/env python3
"""Generate the Lean extractor with one import per SteinGate module.

The repository deliberately has no `lean/SteinGate.lean` aggregator.  This script walks
`lean/SteinGate/` instead and writes the generated file outside the library, under
`docs/lean_index/build/`, so `lake build` is unaffected.
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BODY = Path(__file__).resolve().parent / "ExtractBody.lean"
DEFAULT_OUT = ROOT / "docs" / "lean_index" / "build"


def module_name(path: Path, src_root: Path) -> str:
    rel = path.relative_to(src_root).with_suffix("")
    return ".".join(rel.parts)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--library", type=Path, default=ROOT / "lean")
    args = ap.parse_args()

    library = args.library.resolve()
    src_root = library / "SteinGate"
    if not src_root.is_dir():
        raise SystemExit(f"missing SteinGate source root: {src_root}")

    modules = sorted(
        module_name(p, library)
        for p in src_root.rglob("*.lean")
        if p.is_file() and not any(part.startswith(".") for part in p.parts)
    )
    # A generated/deprecated file may not be importable; the build step will report it.
    imports = "\n".join(f"import {m}" for m in modules)
    body = BODY.read_text()
    marker = "-- __STEINGATE_IMPORTS__"
    if marker not in body:
        raise SystemExit(f"marker {marker!r} not found in {BODY}")
    generated = body.replace(marker, imports)

    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / "Extract.lean"
    out_file.write_text(generated)
    (out_dir / "imports.txt").write_text("\n".join(modules) + "\n")
    print(f"wrote {out_file} ({len(modules)} SteinGate imports)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
