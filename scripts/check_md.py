#!/usr/bin/env python3
"""check_md.py — lint local Markdown.

Deterministic checks, tuned for skill documentation:
  - unbalanced code fences (CommonMark close rule)
  - heading jumps (H1 -> H3) and repeated headings
  - Markdown tables whose rows disagree with the header
  - broken relative links and images
  - CRLF line endings, tabs and trailing whitespace (reported in aggregate)
  - very long lines (reported in aggregate)

Usage:
    python3 scripts/check_md.py
    python3 scripts/check_md.py skills/hourglass-paper-writer
    python3 scripts/check_md.py --json --strict

Exit status:
    0  no failures
    1  at least one failure, or any warning under --strict
    2  a path could not be read
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.pyhub.common.markdown import (
    CODE_SPAN_RE,
    FAIL,
    FENCE_RE,
    HEADING_RE,
    INFO,
    ORDER,
    PLACEHOLDER_TARGETS,
    SEPARATOR_RE,
    SETEXT_RE,
    SKIP_DIRS,
    WARN,
    display_path,
    find_links,
    is_external_target,
    strip_code_spans,
)


@dataclass
class Finding:
    path: str
    line: int
    code: str
    severity: str
    message: str


def rel_target(raw: str) -> str | None:
    raw = raw.strip()
    if raw.startswith("<") and raw.endswith(">"):
        raw = raw[1:-1].strip()
    if raw.startswith(("http://", "https://", "mailto:", "tel:", "#", "data:")):
        return None
    raw = raw.split("#", 1)[0].split("?", 1)[0].strip()
    if not raw or raw in PLACEHOLDER_TARGETS:
        return None
    if " " in raw:
        raw = raw.split(" ", 1)[0]
    return raw


def split_row(line: str) -> list[str]:
    line = line.strip()
    if line.startswith("|"):
        line = line[1:]
    if line.endswith("|") and not line.endswith("\\|"):
        line = line[:-1]
    line = strip_code_spans(line)
    return re.split(r"(?<!\\)\|", line)


def frontmatter_end(lines: list[str]) -> int:
    """Number of lines occupied by YAML frontmatter, or 0.

    A leading `---` is a thematic break unless the block looks like YAML: at
    least one `key:` line before the closing fence.
    """
    if not lines or lines[0].strip() != "---":
        return 0
    limit = min(len(lines), 80)
    saw_key = False
    for i in range(1, limit):
        stripped = lines[i].strip()
        if stripped == "---":
            return i + 1 if saw_key else 0
        if re.match(r"^[A-Za-z0-9_-]+:", stripped):
            saw_key = True
    return 0


def check_file(path: Path, root: Path) -> tuple[list[Finding], dict[str, int]]:
    raw = path.read_bytes().decode("utf-8", errors="ignore")
    display = display_path(path, root)
    findings: list[Finding] = []
    stats = {"trailing_ws": 0, "tabs": 0, "long_lines": 0, "blank_runs": 0}

    if "\r\n" in raw:
        findings.append(Finding(display, 0, "CRLF", WARN, "file uses CRLF line endings"))
    lines = raw.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    fm_end = frontmatter_end(lines)

    fence: tuple[str, int] | None = None
    fence_line = 0
    headings: list[tuple[int, int, str]] = []
    seen_headings: dict[str, int] = {}
    duplicates: list[tuple[int, str, int]] = []
    blank_run = 0
    in_examples = "examples" in path.parts

    i = fm_end
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()

        # Fenced code. A closing fence uses the same character, is at least as
        # long as the opener, and carries no info string.
        m = FENCE_RE.match(line)
        if m:
            marker, info = m.group(1), m.group(2).strip()
            if fence is None:
                fence, fence_line = (marker[0], len(marker)), i + 1
                blank_run = 0
                i += 1
                continue
            if marker[0] == fence[0] and len(marker) >= fence[1] and not info:
                fence = None
                blank_run = 0
                i += 1
                continue
        if fence is not None:
            i += 1
            continue

        if line != line.rstrip():
            stats["trailing_ws"] += 1
        if "\t" in line:
            stats["tabs"] += 1
        if len(line) > 200:
            stats["long_lines"] += 1

        if not stripped:
            blank_run += 1
            if blank_run == 3:
                stats["blank_runs"] += 1
            i += 1
            continue
        blank_run = 0

        # ATX headings.
        hm = HEADING_RE.match(line)
        if hm:
            level = len(hm.group(1))
            title = hm.group(2).strip()
            headings.append((i + 1, level, title))
            key = re.sub(r"[^a-z0-9 ]", "", title.lower()).strip()
            if key in seen_headings:
                duplicates.append((i + 1, title, seen_headings[key]))
            else:
                seen_headings[key] = i + 1

        # Setext headings: the underline turns the previous nonblank line into
        # a heading. Skip the previous line if it was already counted as ATX.
        if SETEXT_RE.match(line) and i > fm_end and lines[i - 1].strip():
            title = lines[i - 1].strip()
            if not HEADING_RE.match(lines[i - 1]):
                level = 1 if stripped.startswith("=") else 2
                headings.append((i, level, title))
                key = re.sub(r"[^a-z0-9 ]", "", title.lower()).strip()
                if key not in seen_headings:
                    seen_headings[key] = i
            i += 1
            continue

        # Tables.
        if "|" in line and i + 1 < len(lines) and SEPARATOR_RE.match(lines[i + 1]):
            header_cols = len(split_row(line))
            sep_cols = len(split_row(lines[i + 1]))
            if header_cols != sep_cols:
                findings.append(
                    Finding(display, i + 1, "TABLE_SEPARATOR", WARN, f"header {header_cols} cols, separator {sep_cols}")
                )
            j = i + 2
            while j < len(lines) and "|" in lines[j] and lines[j].strip():
                cols = len(split_row(lines[j]))
                if cols != header_cols:
                    findings.append(
                        Finding(display, j + 1, "TABLE_ROW", WARN, f"{cols} cols vs header {header_cols}")
                    )
                j += 1

        # Links and images, with code spans removed first.
        scan = strip_code_spans(line)
        for raw_target in find_links(scan):
            target = rel_target(raw_target)
            if target is None:
                continue
            if not (path.parent / target).resolve().exists():
                external = is_external_target(target)
                findings.append(
                    Finding(
                        display,
                        i + 1,
                        "LINK_EXTERNAL" if external else "LINK_BROKEN",
                        WARN if external else FAIL,
                        f"{'external pack reference' if external else 'missing target'}: {target}",
                    )
                )
        i += 1

    if fence is not None:
        findings.append(
            Finding(
                display,
                fence_line,
                "FENCE_UNCLOSED",
                FAIL,
                f"code fence opened with {fence[0] * fence[1]} never closed",
            )
        )

    if headings:
        levels = [h[1] for h in headings]
        for (line_no, level, title), prev in zip(headings[1:], levels):
            if level - prev > 1:
                findings.append(
                    Finding(display, line_no, "HEADING_JUMP", WARN, f"H{prev} to H{level} at '{title}'")
                )

    if duplicates and not in_examples:
        first_line, first_title, first_seen = duplicates[0]
        more = f" (+{len(duplicates) - 1} more)" if len(duplicates) > 1 else ""
        findings.append(
            Finding(
                display,
                first_line,
                "HEADING_DUPLICATE",
                INFO,
                f"'{first_title}' repeats line {first_seen}{more}",
            )
        )

    return findings, stats


def collect(paths: list[str]) -> tuple[list[Path], Path]:
    out: list[Path] = []
    dirs: list[Path] = []
    for raw in paths:
        p = Path(raw)
        if not p.exists():
            raise SystemExit(f"error: path not found: {p}")
        if p.is_file():
            if p.suffix.lower() in {".md", ".markdown"}:
                out.append(p)
            continue
        dirs.append(p)
        for f in sorted(p.rglob("*.md")):
            if any(part in SKIP_DIRS for part in f.parts):
                continue
            out.append(f)
    root = dirs[0] if dirs else (out[0].parent if out else Path("."))
    return sorted(set(out)), root


def main() -> None:
    ap = argparse.ArgumentParser(description="Lint local Markdown.")
    ap.add_argument("paths", nargs="*", default=["skills"], help="files or directories (default: skills)")
    ap.add_argument("--json", action="store_true", help="emit JSON")
    ap.add_argument("--info", action="store_true", help="show informational findings and hygiene stats")
    ap.add_argument("--strict", action="store_true", help="exit 1 on warnings too")
    args = ap.parse_args()

    files, root = collect(args.paths)
    if not files:
        print("error: no Markdown files found", file=sys.stderr)
        raise SystemExit(2)

    findings: list[Finding] = []
    stats: dict[str, dict[str, int]] = {}
    for f in files:
        file_findings, file_stats = check_file(f, root)
        findings.extend(file_findings)
        label = display_path(f, root)
        if any(file_stats.values()):
            stats[label] = file_stats

    findings.sort(key=lambda f: (ORDER[f.severity], f.path, f.line))
    counts = {k: sum(1 for f in findings if f.severity == k) for k in (FAIL, WARN, INFO)}

    if args.json:
        print(
            json.dumps(
                {
                    "files": [display_path(f, root) for f in files],
                    "counts": counts,
                    "findings": [f.__dict__ for f in findings],
                    "hygiene": stats,
                },
                indent=2,
            )
        )
    else:
        print(f"check_md — {len(files)} files")
        shown = findings if args.info else [f for f in findings if f.severity != INFO]
        for f in shown:
            loc = f"{f.path}:{f.line}" if f.line else f.path
            print(f"{f.severity:4} {loc:52} {f.code:18} {f.message}")
        if args.info and stats:
            print("\nhygiene (informational):")
            for name, s in sorted(stats.items()):
                parts = [f"{k}={v}" for k, v in s.items() if v]
                print(f"  {name:60} {', '.join(parts)}")
        print(f"\nsummary: {counts[FAIL]} fail, {counts[WARN]} warn, {counts[INFO]} info")

    if counts[FAIL] or (args.strict and counts[WARN]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
