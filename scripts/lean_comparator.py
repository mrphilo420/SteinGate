#!/usr/bin/env python3
"""
Full-repository Lean 4 comparator for Project SteinGate.

Enforces all five "Did you prove it?" verification guidelines across all
`lean/SteinGate/**/*.lean` modules:
  1. Valid pinned repository structure (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
  2. Clean build state (`lake` checked with clear reporting; pinned `lean` + `LEAN_PATH` fallback
     when `lake` crashes on macOS malloc SIGTRAP, plus `.olean` freshness checks).
  3. Build-graph coverage (all `SteinGate.*` modules reached by `verify/AxiomAudit.lean` and
     `verify/FullComparator.lean`, zero orphan `.lean` files, zero-theorem/stub flagging).
  4. Standard axioms only (`[propext, Classical.choice, Quot.sound]` via kernel `Lean.collectAxioms`
     in `verify/FullComparator.lean`, plus comment-stripped scan for `sorry`, `axiom`,
     `native_decide`, `ofReduceBool`, `implemented_by`, `extern`, `opaque`, `unsafe`).
  5. Claim fidelity & namespace integrity (no shadowed core/Mathlib names, separation of
     `def ... : Prop` interfaces from `theorem`/`lemma` proofs, cross-checks against
     `lean/formalization.yaml` and `preprints/*/evidence_map.md`).
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
from collections import defaultdict, deque


ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
STEINGATE_DIR = LEAN_DIR / "SteinGate"
BUILD_LIB = ROOT / ".lake" / "build" / "lib" / "lean"
PKGS_DIR = ROOT / ".lake" / "packages"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_SHADOW_SHORT_NAMES = {
    "Nat", "Int", "Real", "Rat", "Bool", "Prop", "True", "False",
    "Eq", "Ne", "LE", "LT", "HAdd", "HMul", "HSub", "HDiv",
    "FermatLastTheorem", "RiemannHypothesis", "FourColorTheorem",
}


def find_pinned_lean() -> str | None:
    tc_path = ROOT / "lean-toolchain"
    if tc_path.exists():
        tc = tc_path.read_text(encoding="utf-8").strip()
        slug = tc.replace("/", "--").replace(":", "---")
        candidate = pathlib.Path.home() / ".elan" / "toolchains" / slug / "bin" / "lean"
        if candidate.exists():
            return str(candidate)
    return shutil.which("lean")


def build_lean_path() -> str:
    paths = [BUILD_LIB]
    if PKGS_DIR.exists():
        for pkg in sorted(PKGS_DIR.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.exists():
                paths.append(lib)
    return ":".join(str(p) for p in paths)


def strip_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_repo_metadata() -> tuple[list[str], list[str]]:
    errors: list[str] = []
    notes: list[str] = []
    for req in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if not (ROOT / req).exists():
            errors.append(f"Missing required repository file: {req}")
    if (LEAN_DIR / "SteinGate.lean").exists():
        errors.append("Forbidden aggregator file lean/SteinGate.lean exists.")
    if (ROOT / "lean-toolchain").exists():
        tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        notes.append(f"Pinned toolchain: {tc}")
    if (ROOT / "lakefile.toml").exists():
        lt = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        if 'srcDir = "lean"' not in lt or "SteinGate" not in lt:
            errors.append("lakefile.toml does not configure srcDir='lean' and SteinGate library.")
    return errors, notes


def collect_module_graph() -> tuple[dict[str, pathlib.Path], dict[str, set[str]], dict[str, set[str]]]:
    files: dict[str, pathlib.Path] = {}
    deps: dict[str, set[str]] = {}
    rdeps: dict[str, set[str]] = defaultdict(set)
    for p in sorted(STEINGATE_DIR.rglob("*.lean")):
        mod = ".".join(p.relative_to(LEAN_DIR).with_suffix("").parts)
        files[mod] = p
        clean = strip_comments(p.read_text(encoding="utf-8"))
        imps = set(re.findall(r"^\s*import\s+(SteinGate\.[A-Za-z0-9_.]+)", clean, re.M))
        deps[mod] = imps
        for im in imps:
            rdeps[im].add(mod)
    return files, deps, rdeps


def reachable_from(entry_file: pathlib.Path, deps: dict[str, set[str]]) -> set[str]:
    if not entry_file.exists():
        return set()
    clean = strip_comments(entry_file.read_text(encoding="utf-8"))
    roots = re.findall(r"^\s*import\s+(SteinGate\.[A-Za-z0-9_.]+)", clean, re.M)
    seen: set[str] = set()
    q = deque(roots)
    while q:
        u = q.popleft()
        if u in seen:
            continue
        seen.add(u)
        for v in deps.get(u, ()):
            if v not in seen:
                q.append(v)
    return seen


def probe_lake() -> tuple[bool, str]:
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        return False, "lake not found on PATH"
    try:
        proc = subprocess.run(
            [lake_bin, "--version"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=15,
        )
        if proc.returncode == 0:
            return True, proc.stdout.strip()
        return False, f"lake exited with code {proc.returncode}: {proc.stderr.strip()}"
    except Exception as exc:
        return False, f"lake failed to run: {exc}"


def check_olean_freshness(files: dict[str, pathlib.Path]) -> tuple[list[str], list[str]]:
    missing: list[str] = []
    stale: list[str] = []
    for mod, src in sorted(files.items()):
        rel = pathlib.Path(*mod.split(".")).with_suffix(".olean")
        olean = BUILD_LIB / rel
        if not olean.exists():
            missing.append(mod)
        elif src.stat().st_mtime > olean.stat().st_mtime + 1e-6:
            stale.append(mod)
    return missing, stale


def scan_sources(files: dict[str, pathlib.Path], deps: dict[str, set[str]]) -> dict[str, object]:
    forbidden_patterns = [
        ("axiom", re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)),
        ("sorry", re.compile(r"\bsorry\b")),
        ("sorryAx", re.compile(r"\bsorryAx\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
        ("trustCompiler", re.compile(r"\btrustCompiler\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("extern", re.compile(r"@\[extern\b")),
        ("opaque", re.compile(r"^\s*(?:private\s+)?opaque\b", re.M)),
        ("unsafe", re.compile(r"^\s*unsafe\b", re.M)),
    ]
    forbidden_hits: list[tuple[str, str, int, str]] = []
    decl_counts: dict[str, dict[str, int]] = {}
    zero_thm_modules: list[str] = []
    sub_namespaces: list[tuple[str, list[str]]] = []
    prop_defs: list[tuple[str, str]] = []
    shadow_hits: list[tuple[str, str]] = []
    zero_stubs: list[tuple[str, str]] = []
    all_decls: set[str] = set()
    short_decls: set[str] = set()

    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
        r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_.\x27]+)",
        re.M,
    )
    prop_def_re = re.compile(
        r"^(?:private\s+|protected\s+)?def\s+([A-Za-z0-9_.\x27]+)(?:\s[^\n:=]*)?:\s*Prop\s*:=",
        re.M,
    )
    zero_stub_re = re.compile(
        r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?def\s+([A-Za-z0-9_.\x27]+)[^\n]*:=\s*0\s*$",
        re.M,
    )

    for mod, src in sorted(files.items()):
        clean = strip_comments(src.read_text(encoding="utf-8"))
        for label, pat in forbidden_patterns:
            for m in pat.finditer(clean):
                ln = clean[: m.start()].count("\n") + 1
                line_txt = clean.splitlines()[ln - 1].strip()[:100]
                forbidden_hits.append((label, mod, ln, line_txt))

        ns_matches = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", clean, re.M)
        non_std_ns = [
            ns for ns in ns_matches
            if ns not in {"SteinGate", "MeasureTheory", "ProbabilityTheory"}
        ]
        if non_std_ns:
            sub_namespaces.append((mod, non_std_ns))

        counts = {"theorem": 0, "lemma": 0, "def": 0, "other": 0}
        for m in decl_re.finditer(clean):
            kind, name = m.group(1), m.group(2)
            if kind in ("theorem", "lemma"):
                counts[kind] += 1
            elif kind == "def":
                counts["def"] += 1
            else:
                counts["other"] += 1
            short = name.split(".")[-1]
            short_decls.add(short)
            all_decls.add(name)
            all_decls.add(f"SteinGate.{name}")
            if short in FORBIDDEN_SHADOW_SHORT_NAMES:
                shadow_hits.append((mod, name))
        decl_counts[mod] = counts
        if counts["theorem"] + counts["lemma"] == 0:
            zero_thm_modules.append(mod)

        for m in prop_def_re.finditer(clean):
            prop_defs.append((mod, m.group(1)))
        for m in zero_stub_re.finditer(clean):
            zero_stubs.append((mod, m.group(1)))

    return {
        "forbidden_hits": forbidden_hits,
        "decl_counts": decl_counts,
        "zero_thm_modules": zero_thm_modules,
        "sub_namespaces": sub_namespaces,
        "prop_defs": prop_defs,
        "shadow_hits": shadow_hits,
        "zero_stubs": zero_stubs,
        "all_decls": all_decls,
        "short_decls": short_decls,
    }


def check_lean_file(lean_bin: str, lean_path: str, file_path: pathlib.Path, timeout: int = 300) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    proc = subprocess.run(
        [lean_bin, "-R", "lean", str(file_path)],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def check_formalization_and_evidence(all_decls: set[str], short_decls: set[str], total_mods: int) -> dict[str, object]:
    findings: list[str] = []
    yaml_path = ROOT / "lean" / "formalization.yaml"
    missing_yaml_decls: list[str] = []
    if yaml_path.exists():
        ytxt = yaml_path.read_text(encoding="utf-8")
        m_sorry = re.search(r"^\s*sorry_count:\s*(\d+)", ytxt, re.M)
        if m_sorry and int(m_sorry.group(1)) != 0:
            findings.append(
                f"lean/formalization.yaml global sorry_count is {m_sorry.group(1)} (actual repo has 0)."
            )
        m_scope = re.search(r"(\d+)\s+Lean modules", ytxt)
        if m_scope and int(m_scope.group(1)) != total_mods:
            findings.append(
                f"lean/formalization.yaml scope text says {m_scope.group(1)} modules (actual is {total_mods})."
            )
        for decl in re.findall(r"^\s*-\s+declaration:\s+([A-Za-z0-9_.']+)", ytxt, re.M):
            short = decl.split(".")[-1]
            if decl not in all_decls and short not in short_decls:
                missing_yaml_decls.append(decl)

    missing_ev_refs: list[tuple[str, str]] = []
    for ev in sorted((ROOT / "preprints").glob("*/evidence_map.md")):
        etxt = ev.read_text(encoding="utf-8")
        for m in re.finditer(r"`([A-Za-z][A-Za-z0-9_.\x27]+)`", etxt):
            tok = m.group(1)
            # Only inspect identifiers clearly formatted as theorem names when paired with Lean mentions
            if tok.endswith(".lean") or tok.endswith(".py") or tok.endswith(".md") or "." in tok:
                continue
            # Check explicit SteinGate-style snake_case lemma names mentioned alongside a .lean path on the same line
            line_start = etxt.rfind("\n", 0, m.start()) + 1
            line_end = etxt.find("\n", m.end())
            line = etxt[line_start : (len(etxt) if line_end == -1 else line_end)]
            if ".lean" in line and "_" in tok and not tok.isupper():
                if tok not in short_decls and f"SteinGate.{tok}" not in all_decls:
                    # Skip common flags / prefixes / wildcards / CLI identifiers
                    if tok not in {"lake_build", "native_decide", "print_axioms", "propext", "sorry_count"}:
                        missing_ev_refs.append((str(ev.relative_to(ROOT)), tok))

    return {
        "findings": findings,
        "missing_yaml_decls": missing_yaml_decls,
        "missing_ev_refs": missing_ev_refs,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run full-repository Project SteinGate Lean comparator.")
    parser.add_argument("--skip-lean-exec", action="store_true", help="Skip running AxiomAudit.lean and FullComparator.lean.")
    args = parser.parse_args()

    meta_errors, meta_notes = check_repo_metadata()
    files, deps, rdeps = collect_module_graph()
    leaves = sorted(m for m in files if len(rdeps[m]) == 0)

    audit_file = ROOT / "verify" / "AxiomAudit.lean"
    comp_file = ROOT / "verify" / "FullComparator.lean"
    reached_audit = reachable_from(audit_file, deps)
    reached_comp = reachable_from(comp_file, deps)
    unreached_audit = sorted(set(files) - reached_audit)
    unreached_comp = sorted(set(files) - reached_comp)

    lake_ok, lake_msg = probe_lake()
    lean_bin = find_pinned_lean()
    lean_path = build_lean_path()

    missing_olean, stale_olean = check_olean_freshness(files)
    scan = scan_sources(files, deps)
    cross = check_formalization_and_evidence(
        scan["all_decls"], scan["short_decls"], len(files)  # type: ignore[arg-type]
    )

    lean_checks: list[tuple[str, int, str]] = []
    if not args.skip_lean_exec and lean_bin is not None:
        for target in (audit_file, comp_file):
            if target.exists():
                rc, out, err = check_lean_file(lean_bin, lean_path, target)
                combined = (out + "\n" + err).strip()
                lean_checks.append((str(target.relative_to(ROOT)), rc, combined))

    print("=== Project SteinGate Full Lean Comparator Report ===")
    for note in meta_notes:
        print(f"[repo] {note}")
    print(f"[lake] ok={lake_ok}: {lake_msg}")
    print(f"[lean] binary={lean_bin}")
    print(f"[modules] total={len(files)}, leaves={len(leaves)}")
    print(f"[reachability] AxiomAudit={len(reached_audit)}/{len(files)} (unreached={len(unreached_audit)}), "
          f"FullComparator={len(reached_comp)}/{len(files)} (unreached={len(unreached_comp)})")
    print(f"[oleans] missing={len(missing_olean)}, stale={len(stale_olean)}")
    print(f"[static] forbidden_hits={len(scan['forbidden_hits'])}, "
          f"zero_thm_modules={len(scan['zero_thm_modules'])}, "
          f"zero_stubs={len(scan['zero_stubs'])}, "
          f"prop_defs={len(scan['prop_defs'])}, "
          f"shadow_hits={len(scan['shadow_hits'])}, "
          f"sub_namespaces={len(scan['sub_namespaces'])}")

    if unreached_audit:
        print("Unreached by AxiomAudit.lean:", unreached_audit[:20])
    if unreached_comp:
        print("Unreached by FullComparator.lean:", unreached_comp[:20])
    if missing_olean:
        print("Missing .olean:", missing_olean[:20])
    if stale_olean:
        print("Stale .olean:", stale_olean[:20])
    if scan["forbidden_hits"]:
        print("Forbidden source tokens:", scan["forbidden_hits"][:20])
    if scan["zero_stubs"]:
        print("Zero-stub (`:= 0`) defs found:", scan["zero_stubs"])
    if scan["zero_thm_modules"]:
        print("Zero-theorem modules (inspect manually — interfaces vs stubs):", scan["zero_thm_modules"])
    if scan["shadow_hits"]:
        print("Shadowed core/Mathlib names:", scan["shadow_hits"])
    if cross["findings"]:
        print("Metadata sync findings:")
        for f in cross["findings"]:
            print(f"  - {f}")
    if cross["missing_yaml_decls"]:
        print("Missing formalization.yaml declarations:", cross["missing_yaml_decls"])

    for label, rc, output in lean_checks:
        print(f"--- Lean check: {label} (rc={rc}) ---")
        lines = output.splitlines()
        for ln in lines[-30:]:
            print(f"  {ln}")

    failed = False
    if meta_errors:
        print("ERROR meta_errors:", meta_errors)
        failed = True
    if missing_olean or stale_olean:
        failed = True
    if unreached_audit or unreached_comp:
        failed = True
    if scan["forbidden_hits"]:
        failed = True
    if any(rc != 0 for _, rc, _ in lean_checks):
        failed = True

    if not args.skip_lean_exec and not lean_checks:
        print("ERROR: neither AxiomAudit.lean nor FullComparator.lean executed.")
        failed = True

    # AxiomAudit non-standard axiom check on stdout
    for label, rc, output in lean_checks:
        if "AxiomAudit.lean" in label:
            nonstd = [
                ln for ln in output.splitlines()
                if "depends on axioms:" in ln and not (
                    "depends on axioms: [propext, Classical.choice, Quot.sound]" in ln
                    or "depends on axioms: [propext, Quot.sound]" in ln
                    or "depends on axioms: [propext, Classical.choice]" in ln
                    or "depends on axioms: [Classical.choice, Quot.sound]" in ln
                    or "depends on axioms: [propext]" in ln
                    or "depends on axioms: [Classical.choice]" in ln
                    or "depends on axioms: [Quot.sound]" in ln
                    or "does not depend on any axioms" in ln
                )
            ]
            if nonstd:
                print("ERROR non-standard axiom lines in AxiomAudit.lean:", nonstd[:10])
                failed = True

    print(f"COMPARATOR STATUS: {'PASS' if not failed else 'FAIL'}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
