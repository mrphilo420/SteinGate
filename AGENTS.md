# AGENTS.md — Project SteinGate

> Audience: AI coding agents working in this Lean 4 / mathlib4 formalization repository.
> Purpose: the stable rules and map. Prefer links and live commands over copied statistics.

## Start here

1. [`lakefile.toml`](lakefile.toml) and [`lean-toolchain`](lean-toolchain): the build root is
   `lean/`, so module `SteinGate.X` is `lean/SteinGate/X.lean`.
2. [`lean/README.md`](lean/README.md) and [`lean/formalization.yaml`](lean/formalization.yaml):
   the library map and machine-readable catalogue.
3. [`preprints/CARVING_PLAN.md`](preprints/CARVING_PLAN.md): the authoritative answer to
   "which Lean file belongs to which paper."
4. For a paper: `preprints/<NN>_<slug>/paper_configuration_record.md` and `evidence_map.md`.
5. [`OPEN_OBLIGATIONS.md`](OPEN_OBLIGATIONS.md): the authoritative open/closed ledger. Lean
   docstrings are not always current.
6. [`docs/proof_pattern_playbook.md`](docs/proof_pattern_playbook.md): the reusable proof
   architectures (attack templates) that have already worked in this repository, with their
   Lean basepoints and the open targets they plausibly apply to.
7. [`scripts/lean_index/README.md`](scripts/lean_index/README.md): the pinned, compiled API
   index (Lean core, Std, Batteries, Mathlib, every Lake dependency, SteinGate). Query it
   before naming a lemma:
   `python3 scripts/lean_index/query.py about ENNReal.ofReal`. It is a snapshot; rebuild it
   when the next task needs declarations added since the last extraction.

## Build and verify

```bash
lake build
lake build SteinGate.Lattice.LatticeCLT
lake build SteinGate.Lattice.LatticeZd SteinGate.RioMixingCovariance.RioCovariance
scripts/verify.sh
scripts/verify.sh --build
```

Local documentation checks:

```bash
python3 scripts/check_skills.py   # frontmatter, name/slug, links, orphan files, script syntax
python3 scripts/check_md.py       # fences, headings, tables, links, whitespace
```

`check_md.py` defaults to `skills/`; pass paths for other trees. Neither check
replaces the live build or `#print axioms`.

- The live `lake build` output is the only source of truth. Do not cite stale `build.log` files.
- An exit-0 build is necessary but not sufficient. Every headline declaration must pass
  `#print axioms` with only `[propext, Classical.choice, Quot.sound]`.
- Add each new headline to `verify/AxiomAudit.lean` and run `scripts/verify.sh` in the same change.
- For lemma lookup, use the compiled API index (`scripts/lean_index/query.py`); it covers the
  full import closure and SteinGate. It is a snapshot, not a build gate: the live `lake build`
  and `#print axioms` still decide correctness.
- A text grep for `sorry` is not authoritative; the word occurs in docstrings. Use
  `#print axioms` / `scripts/verify.sh`. `OPEN_OBLIGATIONS.md` records known admissions.
- Do not hard-code file counts, job counts, or `sorry` counts in documentation. They drift.

## Reporting a closure

When a lemma, module or phase closes, report three things — "done" or the bare statement is
not a report.

1. **What closed.** Module path and the headline declarations, with their exact statements.
2. **Proof route.** One to three sentences naming the substantive idea: the substitution, the
   inequality, the Mathlib lemma doing the work. A reader must see *why* it is true without
   opening the file.
3. **Audit.** Live `#print axioms` output and the `scripts/verify.sh` count.

Worked shape:

> **M5 inner infimum closed** — `MassartOptimization.lean` (188 lines).
> `massartG_ge_kl : -n * binKL (1 - x/n) (1 - x/n - ε) ≤ massartG n ε x lam` for every `lam > 0`;
> `massartG_at_opt : massartG n ε x (ε * n / x) = -n * binKL (1 - x/n) (1 - x/n - ε)`.
> Route: substitute `p = 1 - x/n`, `r = 1 - x/n - ε`, `s = λ/r`; the lower bound is weighted
> AM-GM (`Real.geom_mean_le_arith_mean2_weighted`), attainment is direct algebra.
> Audit: standard three axioms.

This binds subagent output too: a subagent that closes a lemma returns the route, not only the
statement. If the route cannot be stated in a sentence, treat the closure as suspect and check
it before building on it. The repo-wide backfill of these reports lives in
[`docs/closure_reports.md`](docs/closure_reports.md); add new closed threads there and register
their headline declarations in `verify/AxiomAudit.lean`.

## Repository map

| Path | Purpose |
|---|---|
| `lean/SteinGate/<Topic>/*.lean` | The Lean library. Directories are thematic, not import-graph components. |
| `lean/SteinGate/Compatibility.lean` | Compatibility shim for the pinned Lean API. |
| `lean/README.md`, `lean/formalization.yaml` | Library map and formalization catalogue. |
| `preprints/<NN>_<slug>/` | One manuscript per directory: `manuscript.tex`, `paper_configuration_record.md`, `evidence_map.md`, bibliography and class files as needed. Check what each paper actually contains. |
| `preprints/CARVING_PLAN*.md` | Carving plan and import DAG. Read before adding or moving a Lean file. |
| `up_thesis/` | UP Diliman MS Statistics thesis generations. |
| `reasoning_traces/` | Co-Scientist hypotheses, debates, tournaments and evolution logs. |
| `docs/` | Scope notes, plans/specs, `docs/unported/` (modules held back from the build), templates and artifacts. |
| `skills/` | Local agent skills. `skills/steingate-pipeline/SKILL.md` is the paper-workflow orchestrator. |
| `scripts/lean_index/` | Pinned compiled API index: extractor, SQLite builder, `query.py`, offline site generator. Generated data lives under `docs/lean_index/` (gitignored). |
| `Assignment/` | Adviser's PS1/PS2 material. |
| `numerics_data/` | Certified numerics scripts and outputs; large regenerable outputs are gitignored. |
| `archive/` | Historical material, not active work. |
| `LeanMarathon/`, `lean-stat-learning-theory/` | Vendored read-only reference projects. Gitignored; do not edit or commit. |
| `.lake/` | Lake package cache. Do not edit. |
| `lake-manifest.json` | Pinned dependency versions. Do not bump casually. |

## Lean module conventions

- **Namespace:** `SteinGate` is the only project namespace. Do not add a project sub-namespace.
  The only exceptions are namespaces Lean requires for a `structure`, and files that extend
  Mathlib namespaces.
- **Header:** start each module with a `/- ... -/` docstring: topic, positioning, and a roadmap
  marked `✔` formalized / `✗` deliberately not formalized / `⏳` pending / `🔄` in progress.
  Use [`docs/lean-module-template.lean`](docs/lean-module-template.lean).
- **Imports:** `import Mathlib` is the default for library modules. Thin downstream layers may
  import only their upstream `SteinGate.*` module and needed Mathlib modules. Keep the upstream
  edges in DAG order.
- **Style:** tactic proofs against Mathlib are the norm; long `rw`/`exact` chains are acceptable.
  Prefer named Mathlib lemmas over inventing duplicates or `simp` shotgunning.
- **No aggregator file:** do not create `lean/SteinGate.lean`. Lake globs `SteinGate.+` from
  `lean/`; the absence of an aggregator is intentional.
- **No broken modules:** the Lake target globs the whole directory. Move an unfinished module to
  `docs/unported/` with a note instead of leaving it under `lean/SteinGate/`.

## Toolchain and Mathlib pitfalls

- `structure ... where` does not accept grouped field syntax. Put one field per line.
- `ℝ≥0` and `ℝ≥0∞` need `open scoped NNReal ENNReal`; otherwise they parse as propositions.
- `HasSubgaussianMGF`'s measure argument is an `autoParam`; pass it as `(μ := ...)`.
- `rw [someDef]` cannot unfold under expectation notation `P[f]`; use `unfold f`.
- `Measure.isProbabilityMeasure_map` is gone; use `Measure.isProbabilityMeasure_map_iff`
  (forward direction needs a probability source measure).
- `div_le_div_of_le_right` is gone; use `div_le_div_of_nonneg_right` (`hab` first, then `hc`).
- `covariance` and `evariance` now take the random variable and measure explicitly;
  `IsPreBrownianReal` no longer carries `IsProbabilityMeasure P`.

For pinned-version API changes, see [`docs/unported/README.md`](docs/unported/README.md) and
`docs/mathlib_deprecations.md` if present.

## Paper workflow

Use [`skills/steingate-pipeline/SKILL.md`](skills/steingate-pipeline/SKILL.md) for any task that
crosses stages. Do not hand-run a paper lifecycle from memory.

| # | Stage | Skill(s) | Gate |
|---|---|---|---|
| 0 | Pick the paper slice | this file + carving plan | `paper_configuration_record.md` exists |
| 1 | Verify source of truth | `steingate-build-doctor` → `steingate-proof-doctor` | live build exit 0 |
| 2 | Literature search | `deep-research` | verified corpus in the paper bibliography |
| 3 | Lean proof work | `steingate-proof-doctor` → `mathematical-prover` → `steingate-build-doctor` | build rc 0; standard axioms; `scripts/verify.sh` passes |
| 4 | Drafting | `hourglass-paper-writer` → `steingate-paper-drafter` + `steingate-paper-format`; `academic-paper` | hourglass Gates 1–4 (waist, closure, labels); writing-quality check; manuscript builds |
| 5 | Self-review | `academic-paper` (revision) | no unsupported claim, fabricated citation or paper-specific forbidden term |
| 6 | Citation check | `steingate-citation-check` | every DOI verified |
| 7 | Peer-review simulation | `academic-paper-reviewer` | EIC + 3 reviewers + Devil's Advocate |
| 8 | Revise | `steingate-paper-format` + `academic-paper` | reviewer concerns addressed point by point |
| 9 | Re-review and integrity | `academic-paper-reviewer` + `steingate-citation-check` | ready-to-submit verdict |

**Paper-specific constraints belong in the paper's configuration record.** Forbidden legacy
strings, rate conventions, journal quirks and claim limits are per-paper, not global repository
rules. Do not promote one paper's historical constraint into `AGENTS.md`.

Drafting follows the hourglass and claim-calibration contract in
[`skills/hourglass-paper-writer/SKILL.md`](skills/hourglass-paper-writer/SKILL.md),
with the paper-19 production lessons in
[`skills/steingate-paper-drafter/references/paper19-writing-lessons.md`](skills/steingate-paper-drafter/references/paper19-writing-lessons.md).

## Human gates

- **Paper lock:** only the user locks a `paper_configuration_record.md`. `STATUS: LOCKED` is
  ground truth; `STATUS: PROPOSED` is draft.
- **Citation gate:** surface every cited DOI; the user confirms. Never invent a reference.
- **Release:** building and auditing a paper slice is the agent's job. Committing or pushing
  requires explicit permission.

## Hard rules

- Do not cite unpublished self-work. Cite the author's own work only after journal or book
  publication; otherwise present the result in the paper or remove the claim.
- Do not fabricate citations, data, proofs or status labels.
- Do not commit `.lake/`, `LeanMarathon/`, or `lean-stat-learning-theory/`.
- Do not bump `lean-toolchain` or `lake-manifest.json` without a clear reason.
- Use existing project directories. Ask before adding a new top-level directory.
- Do not `lake clean` while edits are unsaved; it forces a full rebuild.
- Do not commit or push without explicit user approval.

## Claude Code

Claude-specific behavior is in [`CLAUDE.md`](CLAUDE.md). It is a short pointer file; `AGENTS.md`
remains the detailed source of truth.
