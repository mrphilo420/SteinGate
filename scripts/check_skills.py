#!/usr/bin/env python3
"""check_skills.py — validate the local skills tree.

Checks every `skills/<name>/SKILL.md` for:
  - frontmatter present, terminated, and parseable
  - `name` matches the directory name and is a valid slug
  - `description` present, inside the loader limit, and carrying a trigger cue
  - relative links resolve on disk (fenced code and code spans are ignored)
  - scripts exist and compile
  - reference/template files are reachable from at least one Markdown file
  - `metadata.related_skills` and `metadata.depends_on` resolve to real skills
  - duplicate skill names, TODO markers, broken symlinks, oversized SKILL.md

Usage:
    python3 scripts/check_skills.py
    python3 scripts/check_skills.py --json
    python3 scripts/check_skills.py --strict
    python3 scripts/check_skills.py --root skills

Exit status:
    0  no failures
    1  at least one failure, or any warning under --strict
    2  the root could not be read
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.pyhub.common.markdown import (
    CODE_SPAN_RE,
    FAIL,
    FENCE_RE,
    INFO,
    ORDER,
    PLACEHOLDER_TARGETS,
    WARN,
    display_path,
    find_links,
    is_external_target,
    strip_code_spans,
)

NAME_RE = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")
TRIGGER_RE = re.compile(
    r"use (?:when|whenever|for|if|this)|trigger|when the user|whenever the user|"
    r"activate|call this skill",
    re.IGNORECASE,
)
PLACEHOLDER_RE = re.compile(
    r"\[(?:TODO|FIXME|TBD|XXX)\]|\b(?:TODO|FIXME|TBD|XXX)\s*:|<\s*(?:placeholder|insert)\b"
)


@dataclass
class Finding:
    skill: str
    code: str
    severity: str
    message: str


@dataclass
class Skill:
    path: Path
    name: str
    expected_name: str
    files: list[Path] = field(default_factory=list)


def unquote(value: str) -> str:
    value = value.strip()
    if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
        return value[1:-1]
    return value


def strip_yaml_comment(value: str) -> str:
    """Remove a YAML ` # comment` outside quotes."""
    out: list[str] = []
    quote: str | None = None
    for i, ch in enumerate(value):
        if quote:
            out.append(ch)
            if ch == quote and (i == 0 or value[i - 1] != "\\"):
                quote = None
        else:
            if ch in "\"'":
                quote = ch
                out.append(ch)
            elif ch == "#" and (i == 0 or value[i - 1] in " \t"):
                break
            else:
                out.append(ch)
    return "".join(out).strip()


def flow_list(value: str) -> list[str] | None:
    if value.startswith("[") and value.endswith("]"):
        return [unquote(x.strip()) for x in value[1:-1].split(",") if x.strip()]
    return None


def parse_frontmatter(text: str) -> tuple[dict[str, str], dict[str, list[str]], str, list[str]]:
    """Minimal YAML reader for the subset used by SKILL.md files."""
    lines = text.splitlines()
    errors: list[str] = []
    if not lines or lines[0].strip() != "---":
        return {}, {}, text, ["missing frontmatter (file must start with ---)"]
    end = None
    for i in range(1, len(lines)):
        if lines[i].strip() == "---":
            end = i
            break
    if end is None:
        return {}, {}, text, ["unterminated frontmatter (no closing ---)"]

    scalars: dict[str, str] = {}
    lists: dict[str, list[str]] = {}
    fm = lines[1:end]
    i = 0
    while i < len(fm):
        line = fm[i]
        if not line.strip() or line.lstrip().startswith("#"):
            i += 1
            continue
        m = re.match(r"^([A-Za-z0-9_-]+):\s*(.*)$", line)
        if not m or line.startswith((" ", "\t")):
            errors.append(f"line {i + 2}: expected 'key: value'")
            i += 1
            continue
        key = m.group(1)
        value = strip_yaml_comment(m.group(2))
        if value in (">", "|", ">-", "|-"):
            block: list[str] = []
            i += 1
            while i < len(fm) and (fm[i].startswith((" ", "\t")) or not fm[i].strip()):
                block.append(fm[i].strip())
                i += 1
            scalars[key] = " ".join(x for x in block if x)
            continue
        fl = flow_list(value)
        if fl is not None:
            lists[key] = fl
            i += 1
            continue
        if value:
            scalars[key] = unquote(value)
            # Plain or quoted scalar continued on indented lines.
            while (
                i + 1 < len(fm)
                and fm[i + 1].startswith((" ", "\t"))
                and not re.match(r"^\s*(?:[A-Za-z0-9_-]+:|- )", fm[i + 1])
            ):
                i += 1
                scalars[key] += " " + strip_yaml_comment(fm[i].strip())
            i += 1
            continue

        # Empty value: nested mapping and/or list.
        block = []
        i += 1
        while i < len(fm) and (fm[i].startswith((" ", "\t")) or not fm[i].strip()):
            block.append(fm[i])
            i += 1
        nested_key = None
        for bl in block:
            lm = re.match(r"^\s*-\s+(.*)$", bl)
            if lm:
                if nested_key:
                    lists.setdefault(f"{key}.{nested_key}", []).append(unquote(lm.group(1).strip()))
                else:
                    lists.setdefault(key, []).append(unquote(lm.group(1).strip()))
                continue
            km = re.match(r"^\s*([A-Za-z0-9_-]+):\s*(.*)$", bl)
            if km:
                nested_key = km.group(1)
                nested_value = strip_yaml_comment(km.group(2))
                nested_flow = flow_list(nested_value)
                if nested_flow is not None:
                    lists.setdefault(f"{key}.{nested_key}", []).extend(nested_flow)
                elif nested_value:
                    scalars[f"{key}.{nested_key}"] = unquote(nested_value)
    return scalars, lists, "\n".join(lines[end + 1 :]), errors


def strip_fenced(text: str) -> str:
    """Remove fenced code blocks, preserving line structure."""
    out: list[str] = []
    fence: tuple[str, int] | None = None
    for line in text.splitlines():
        m = FENCE_RE.match(line)
        if m:
            marker, info = m.group(1), m.group(2).strip()
            if fence is None:
                fence = (marker[0], len(marker))
                continue
            if marker[0] == fence[0] and len(marker) >= fence[1] and not info:
                fence = None
                continue
        if fence is None:
            out.append(line)
    return "\n".join(out)


def strip_code_spans(text: str) -> str:
    """Remove inline code spans, one line at a time."""
    return "\n".join(CODE_SPAN_RE.sub("", line) for line in text.splitlines())


def find_links(line: str) -> list[str]:
    """Return link destinations, allowing balanced parentheses."""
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
                    break
                depth -= 1
            m += 1
        if m < len(line):
            out.append(line[j + 2 : m])
        i = j + 2
    return out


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


def collect_skills(root: Path) -> tuple[list[Skill], list[Finding]]:
    findings: list[Finding] = []
    skills: list[Skill] = []
    if not root.is_dir():
        raise SystemExit(f"error: skills root not found: {root}")
    for entry in sorted(root.iterdir()):
        if not entry.is_dir() or entry.name.startswith((".", "_")):
            continue
        skill_md = entry / "SKILL.md"
        if not skill_md.exists():
            findings.append(Finding(entry.name, "SKILL_MISSING", FAIL, f"{entry.name}/ has no SKILL.md"))
            continue
        if not skill_md.is_file():
            findings.append(Finding(entry.name, "SKILL_NOT_FILE", FAIL, f"{entry.name}/SKILL.md is not a regular file"))
            continue
        files = [p for p in entry.rglob("*") if p.is_file() and "__pycache__" not in p.parts]
        for p in entry.rglob("*"):
            if p.is_symlink() and not p.exists():
                findings.append(
                    Finding(entry.name, "BROKEN_SYMLINK", FAIL, f"{p.relative_to(entry)} points to a missing target")
                )
        expected = entry.resolve().name if entry.is_symlink() else entry.name
        skills.append(Skill(path=entry, name=entry.name, expected_name=expected, files=files))
    return skills, findings


def check_skill(skill: Skill, all_names: set[str]) -> list[Finding]:
    out: list[Finding] = []
    skill_md = skill.path / "SKILL.md"
    text = skill_md.read_text(errors="ignore")
    scalars, lists, body, errors = parse_frontmatter(text)
    for err in errors:
        out.append(Finding(skill.name, "FRONTMATTER", FAIL, err))

    name = scalars.get("name", "")
    if not name:
        out.append(Finding(skill.name, "NAME_MISSING", FAIL, "frontmatter has no `name`"))
    else:
        if name != skill.expected_name:
            out.append(
                Finding(skill.name, "NAME_MISMATCH", FAIL, f"name '{name}' != directory '{skill.expected_name}'")
            )
        if not NAME_RE.match(name) or len(name) > 64:
            out.append(Finding(skill.name, "NAME_FORMAT", FAIL, f"'{name}' is not a valid skill slug"))

    desc = scalars.get("description", "")
    if not desc:
        out.append(Finding(skill.name, "DESC_MISSING", FAIL, "frontmatter has no `description`"))
    else:
        if len(desc) < 40:
            out.append(Finding(skill.name, "DESC_SHORT", WARN, f"description is {len(desc)} chars; add trigger context"))
        if len(desc) > 1024:
            out.append(Finding(skill.name, "DESC_LONG", WARN, f"description is {len(desc)} chars (loader limit 1024)"))
        if not TRIGGER_RE.search(desc):
            out.append(Finding(skill.name, "DESC_NO_TRIGGER", WARN, "description has no 'use when/for' trigger cue"))
        if PLACEHOLDER_RE.search(desc):
            out.append(Finding(skill.name, "DESC_PLACEHOLDER", FAIL, "description contains a TODO/placeholder"))

    # Links, across every Markdown file in the skill.
    md_files = [p for p in skill.files if p.suffix.lower() == ".md"]
    corpus = "\n".join(p.read_text(errors="ignore") for p in md_files)
    link_targets: set[Path] = set()
    for md in md_files:
        md_text = strip_code_spans(strip_fenced(md.read_text(errors="ignore")))
        for raw in find_links(md_text):
            target = rel_target(raw)
            if target is None:
                continue
            resolved = (md.parent / target).resolve()
            link_targets.add(resolved)
            if not resolved.exists():
                external = is_external_target(target)
                out.append(
                    Finding(
                        skill.name,
                        "LINK_EXTERNAL" if external else "LINK_BROKEN",
                        WARN if external else FAIL,
                        f"{md.relative_to(skill.path)}: "
                        f"{'external pack reference' if external else 'missing target'}: {target}",
                    )
                )

    # Orphan supporting files: neither linked nor named in any Markdown file.
    for sub in ("references", "templates"):
        d = skill.path / sub
        if not d.is_dir():
            continue
        orphans: list[str] = []
        for p in sorted(d.rglob("*")):
            if not p.is_file() or p.name in {".gitkeep", ".DS_Store"}:
                continue
            if p.resolve() in link_targets:
                continue
            if p.name in corpus or str(p.relative_to(skill.path)) in corpus:
                continue
            orphans.append(str(p.relative_to(skill.path)))
        if orphans:
            preview = ", ".join(orphans[:3])
            more = f" (+{len(orphans) - 3} more)" if len(orphans) > 3 else ""
            out.append(
                Finding(
                    skill.name,
                    "ORPHAN_FILES",
                    INFO,
                    f"{len(orphans)} unreferenced file(s) under {sub}/: {preview}{more}",
                )
            )

    # Scripts compile.
    for p in [p for p in skill.files if p.suffix == ".py"]:
        try:
            compile(p.read_text(errors="ignore"), str(p), "exec")
        except SyntaxError as exc:
            out.append(Finding(skill.name, "SCRIPT_SYNTAX", FAIL, f"{p.name}: {exc}"))

    # Referenced skills resolve.
    for key in ("related_skills", "depends_on"):
        for target in lists.get(f"metadata.{key}", []):
            if target not in all_names:
                out.append(
                    Finding(skill.name, "SKILL_REF", WARN, f"metadata.{key} names unknown skill '{target}'")
                )

    if len(text.encode("utf-8")) > 60_000:
        out.append(Finding(skill.name, "SKILL_TOO_LONG", WARN, f"SKILL.md is {len(text) // 1024} KiB"))

    if PLACEHOLDER_RE.search(body):
        out.append(Finding(skill.name, "PLACEHOLDER", WARN, "body contains a TODO/FIXME/placeholder marker"))

    return out


def main() -> None:
    ap = argparse.ArgumentParser(description="Validate the local skills tree.")
    ap.add_argument("--root", default="skills", help="skills directory (default: skills)")
    ap.add_argument("--json", action="store_true", help="emit JSON")
    ap.add_argument("--strict", action="store_true", help="exit 1 on warnings too")
    args = ap.parse_args()

    root = Path(args.root)
    if not root.is_dir():
        print(f"error: root not found: {root}", file=sys.stderr)
        raise SystemExit(2)

    skills, findings = collect_skills(root)
    names = {s.name for s in skills}
    seen: dict[str, str] = {}
    for skill in skills:
        if skill.name in seen:
            findings.append(Finding(skill.name, "DUPLICATE", FAIL, f"duplicates {seen[skill.name]}"))
        seen[skill.name] = str(skill.path)
        findings.extend(check_skill(skill, names))

    findings.sort(key=lambda f: (ORDER[f.severity], f.skill, f.code))
    counts = {k: sum(1 for f in findings if f.severity == k) for k in (FAIL, WARN, INFO)}

    if args.json:
        print(
            json.dumps(
                {
                    "root": str(root),
                    "skills": [s.name for s in skills],
                    "counts": counts,
                    "findings": [f.__dict__ for f in findings],
                },
                indent=2,
            )
        )
    else:
        print(f"check_skills — {root} ({len(skills)} skills)")
        if not findings:
            print("[OK] all checks passed")
        for f in findings:
            print(f"{f.severity:4} {f.skill:32} {f.code:18} {f.message}")
        print(f"\nsummary: {counts[FAIL]} fail, {counts[WARN]} warn, {counts[INFO]} info")

    if counts[FAIL] or (args.strict and counts[WARN]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
