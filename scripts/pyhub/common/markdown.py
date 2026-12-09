"""Shared Markdown parsing and link-linting helpers.

Extracted from `scripts/check_md.py` and `scripts/check_skills.py` so both
linters share one definition of fence/code-span stripping, link extraction,
severity levels, and external-target exemptions.
"""

from __future__ import annotations

import re
from pathlib import Path

FAIL = "FAIL"
WARN = "WARN"
INFO = "INFO"
ORDER = {FAIL: 0, WARN: 1, INFO: 2}

FENCE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})(.*)$")
HEADING_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(.+?)\s*#*\s*$")
SETEXT_RE = re.compile(r"^\s{0,3}(=+|-+)\s*$")
SEPARATOR_RE = re.compile(r"^\s*\|?\s*:?-{3,}:?\s*(?:\|\s*:?-{3,}:?\s*)+\|?\s*$")
CODE_SPAN_RE = re.compile(r"(`+)(.+?)\1")

SKIP_DIRS = {".git", ".lake", "node_modules", "__pycache__", ".venv", "venv"}
PLACEHOLDER_TARGETS = {"url", "link", "path", "target", "...", "…"}


def is_external_target(target: str) -> bool:
    """Links into a sibling pack that is not vendored here."""
    return (
        "shared/" in target
        or "docs/design/" in target
        or target.endswith("docs/PERFORMANCE.md")
        or target.rstrip("/").endswith("scripts/adapters")
    )


def display_path(path: Path, root: Path) -> str:
    try:
        return str(path.relative_to(root))
    except ValueError:
        return str(path)


def strip_code_spans(line: str) -> str:
    return CODE_SPAN_RE.sub("", line)


def find_links(line: str) -> list[str]:
    """Return link/image destinations, allowing balanced parentheses."""
    out: list[str] = []
    i = 0
    while True:
        j = line.find("](", i)
        if j < 0:
            break
        depth = 0
        m = j + 2
        while m < len(line):
            if line[m] == "(":
                depth += 1
            elif line[m] == ")":
                if depth == 0:
                    out.append(line[j + 2 : m])
                    break
                depth -= 1
            m += 1
        i = m + 1
    return out
