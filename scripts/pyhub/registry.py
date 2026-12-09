"""Central switch-hub registry and orchestrator for Project SteinGate Python tools."""

from __future__ import annotations

import ast
import importlib.util
import py_compile
import runpy
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parent.parent.parent


@dataclass(frozen=True)
class CommandSpec:
    name: str
    group: str
    path: str
    summary: str
    has_cli: bool = True

    @property
    def abs_path(self) -> Path:
        return ROOT / self.path


COMMANDS: tuple[CommandSpec, ...] = (
    # --- repo ---
    CommandSpec("check-md", "repo", "scripts/check_md.py", "Lint local Markdown files (fences, headings, tables, links, whitespace)."),
    CommandSpec("check-skills", "repo", "scripts/check_skills.py", "Validate local skills/*/SKILL.md frontmatter, links, and scripts."),
    # --- lean ---
    CommandSpec("lean-comparator", "lean", "scripts/lean_comparator.py", "Full-repo Lean 4 comparator (build graph, axioms, claim fidelity)."),
    CommandSpec("lean-index-build", "lean", "scripts/lean_index/build_db.py", "Build the Lean API index SQLite database."),
    CommandSpec("lean-index-imports", "lean", "scripts/lean_index/gen_imports.py", "Generate the Lean extractor with one import per SteinGate module."),
    CommandSpec("lean-index-query", "lean", "scripts/lean_index/query.py", "Query the pinned Lean API index."),
    CommandSpec("lean-index-serve", "lean", "scripts/lean_index/serve.py", "Serve the generated Lean API index static site and search API."),
    CommandSpec("lean-index-site", "lean", "scripts/lean_index/site.py", "Generate the offline HTML site from the Lean API index."),
    CommandSpec("check-refactor", "lean", "tools/check_refactor.py", "Post-refactor audit for namespace/folder flattening."),
    CommandSpec("flatten-namespaces", "lean", "tools/flatten_namespaces.py", "Flatten project sub-namespaces into `SteinGate`."),
    # --- bib ---
    CommandSpec("springer-meta", "bib", "tools/springer_client.py", "Springer Nature Metadata API client for DOI citation checks."),
    CommandSpec("springer-oa", "bib", "tools/springer_oa_client.py", "Springer Nature Open Access API client (JSON & JATS XML)."),
    # --- corpus ---
    CommandSpec("pdf-pipeline", "corpus", "processed/pdf_pipeline.py", "Per-file PDF/DjVu text extraction with SHA-256 cache."),
    CommandSpec("merge-corpus", "corpus", "processed/merge_into_corpus.py", "Backfill global corpus.md from per-file Markdown extractions."),
    CommandSpec("rename-files", "corpus", "processed/rename_files.py", "Standardize PDF/DjVu filenames in processed/."),
    CommandSpec("rename-pending", "corpus", "processed/rename_pending.py", "Propose/apply renames for pending PDFs on disk."),
    CommandSpec("apply-verified-renames", "corpus", "processed/apply_verified_renames.py", "Apply content-verified rename batch."),
    CommandSpec("verify-filenames", "corpus", "processed/verify_filenames.py", "Verify renamed PDFs/DjVus against extracted metadata."),
    CommandSpec("verify-search", "corpus", "processed/verify_search.py", "Verify filenames via external Crossref bibliographic search."),
    # --- numerics ---
    CommandSpec("gaussian-bound", "numerics", "numerics_data/gaussian_bound_port.py", "Exact-rational Python port of certified Gaussian bounds."),
    CommandSpec("d2-pilot", "numerics", "numerics_data/d2_pilot_generator.py", "d=2 pilot per-cell chi^2_1 mass-bracket generator."),
    CommandSpec("d2-congruence", "numerics", "numerics_data/d2_congruence_certs.py", "Rational congruence certificates for d=2 head covariance S.", has_cli=False),
    CommandSpec("d2-eigenvalue-brackets", "numerics", "numerics_data/d2_eigenvalue_brackets.py", "Rigorous rational eigenvalue brackets for d=2 head covariance S.", has_cli=False),
    CommandSpec("d2-eigenvalue-cert", "numerics", "numerics_data/d2_eigenvalue_cert_module.py", "Emit Lean D2EigenvalueCertificateData.lean.", has_cli=False),
    CommandSpec("d2-reduction12", "numerics", "numerics_data/d2_reduction12.py", "Compute 12x12 restriction S' = (B^T B)^{-1} B^T S B.", has_cli=False),
    CommandSpec("d2-cell-mass", "numerics", "numerics_data/d2_cell_mass_generator.py", "Emit Lean D2CellMassCertificate.lean."),
    CommandSpec("d2-cell-mass-analytic", "numerics", "numerics_data/d2_cell_mass_analytic_generator.py", "Emit Lean D2CellMassAnalytic.lean."),
    CommandSpec("d2-cell-mass-cert12", "numerics", "numerics_data/d2_cell_mass_cert12_generator.py", "Emit Lean D2CellMassCertificate12.lean."),
    CommandSpec("d2-transport", "numerics", "numerics_data/d2_transport_generator.py", "Emit Lean D2Transport.lean."),
    CommandSpec("d2-cdf-cell", "numerics", "numerics_data/d2_cdf_cell_generator.py", "Emit Lean GaussianTailCell{1..11}.lean."),
    CommandSpec("d2-cdf-cert", "numerics", "numerics_data/d2_cdf_certificate_generator.py", "Emit Lean D2CDFCertificate.lean."),
    CommandSpec("d2-cdf-transport", "numerics", "numerics_data/d2_cdf_transport_generator.py", "Emit Lean D2CDFTransport.lean."),
    # --- cvm ---
    CommandSpec("cvm-lib", "cvm", "numerics_data/cvm_tests/steingate_cvm.py", "SteinGate CvM reference implementation & self-tests."),
    CommandSpec("cvm-open-attack", "cvm", "numerics_data/cvm_open_attack.py", "Numerical probes on open CvM spectral/BKR claims."),
    CommandSpec("p12-vstat-gap", "cvm", "numerics_data/p12_vstat_gap_order.py", "Order check for P12 empirical-vs-population gap."),
    CommandSpec("surface-cover", "cvm", "numerics_data/surface_cvm/simulate_surface_cover.py", "Synthetic validation for terrain-surface-area cover."),
    CommandSpec("surface-local-scan", "cvm", "numerics_data/surface_cvm/simulate_local_scan.py", "Local surface-scan pilot for terrain-surface-area cover."),
    CommandSpec("surface-composite-scan", "cvm", "numerics_data/surface_cvm/simulate_composite_scan.py", "Studentized and composite local surface scans."),
    CommandSpec("surface-realistic-detection", "cvm", "numerics_data/surface_cvm/simulate_realistic_detection.py", "Realistic detection pilot for surface-area composite scan."),
    CommandSpec("surface-detection-composite", "cvm", "numerics_data/surface_cvm/simulate_detection_composite.py", "Detection-adjusted composite surface scan."),
    CommandSpec("surface-detection-sensitivity", "cvm", "numerics_data/surface_cvm/simulate_detection_sensitivity.py", "Three-point sensitivity sweep for detection model.", has_cli=False),
    CommandSpec("surface-global-realistic", "cvm", "numerics_data/surface_cvm/simulate_global_realistic.py", "Global surface-area CvM under realistic detection."),
    CommandSpec("surface-multiscale-rescue", "cvm", "numerics_data/surface_cvm/simulate_multiscale_rescue.py", "Multiscale / larger-n rescue for realistic detection pilot."),
    # --- torus ---
    CommandSpec("torus-ac-threshold", "torus", "numerics_data/torus_ac_threshold.py", "Arc-condition thresholds for 2 x (n+1) Ising torus."),
    CommandSpec("torus-ac-height3", "torus", "numerics_data/torus_ac_threshold_height3.py", "Height-three arc-condition thresholds for (n+1) x 3 Ising torus."),
    CommandSpec("torus-ac-height-seq", "torus", "numerics_data/torus_ac_height_sequence.py", "Uniform arc thresholds as a function of height."),
)

REGISTRY: dict[str, CommandSpec] = {c.name: c for c in COMMANDS}


def list_commands(group: str | None = None) -> list[CommandSpec]:
    """Return registered commands, optionally filtered by group."""
    if group is None:
        return list(COMMANDS)
    return [c for c in COMMANDS if c.group == group]


def get_command(name: str) -> CommandSpec:
    """Look up a registered command by name."""
    if name not in REGISTRY:
        known = ", ".join(sorted(REGISTRY))
        raise KeyError(f"Unknown hub command {name!r}. Known: {known}")
    return REGISTRY[name]


def inspect_command(name: str) -> dict[str, object]:
    """Return metadata and AST summary for a registered command."""
    spec = get_command(name)
    src = spec.abs_path.read_text(encoding="utf-8", errors="replace")
    tree = ast.parse(src)
    doc = ast.get_docstring(tree) or ""
    defs = [n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    return {
        "name": spec.name,
        "group": spec.group,
        "path": spec.path,
        "summary": spec.summary,
        "has_cli": spec.has_cli,
        "docstring": doc,
        "top_level_defs": defs,
    }


def dispatch(name: str, argv: Iterable[str] = ()) -> int:
    """Execute a registered command in-process via `runpy` and return its exit code."""
    spec = get_command(name)
    script_path = spec.abs_path
    if not script_path.is_file():
        raise FileNotFoundError(f"Registered script missing: {script_path}")

    root_str = str(ROOT)
    script_dir = str(script_path.parent)
    old_argv = sys.argv[:]
    old_path = sys.path[:]
    try:
        for p in (root_str, script_dir):
            if p not in sys.path:
                sys.path.insert(0, p)
        sys.argv = [str(script_path), *list(argv)]
        runpy.run_path(str(script_path), run_name="__main__")
        return 0
    except SystemExit as exc:
        if exc.code is None:
            return 0
        if isinstance(exc.code, int):
            return exc.code
        print(exc.code, file=sys.stderr)
        return 1
    finally:
        sys.argv = old_argv
        sys.path = old_path


def doctor() -> list[tuple[str, bool, str]]:
    """Verify every registered script and shared `pyhub` module exists and compiles."""
    results: list[tuple[str, bool, str]] = []
    pyhub_dir = ROOT / "scripts" / "pyhub"
    for p in sorted(pyhub_dir.rglob("*.py")):
        rel = str(p.relative_to(ROOT))
        try:
            py_compile.compile(str(p), doraise=True)
            results.append((rel, True, "ok"))
        except py_compile.PyCompileError as exc:
            results.append((rel, False, str(exc)))

    for spec in COMMANDS:
        if not spec.abs_path.is_file():
            results.append((spec.path, False, "missing"))
            continue
        try:
            py_compile.compile(str(spec.abs_path), doraise=True)
            results.append((f"{spec.name} ({spec.path})", True, "ok"))
        except py_compile.PyCompileError as exc:
            results.append((f"{spec.name} ({spec.path})", False, str(exc)))
    return results
