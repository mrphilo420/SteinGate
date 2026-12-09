---
name: steingate-pipeline
description: "Project-level orchestrator for the SteinGate paper series. Runs the 10-stage lifecycle (slice -> build -> literature -> Lean proof -> draft -> self-review -> citation check -> peer review -> revise -> re-review) and names the skill for each stage: deep-research, steingate-proof-doctor/mathematical-prover, hourglass-paper-writer, steingate-paper-drafter, steingate-paper-format, steingate-citation-check, academic-paper(-reviewer), academic-pipeline, hypothesis-generation. Use for 'start a new paper', 'run the full pipeline for paper #N', 'open a paper workflow', 'what stage is paper #N at'. Stops at 'ready to submit': it does not replace the stage skills or the submission-side skills (lean-comparator-validation, leaneval-submission-triage, arxiv-formalization-package, formalization-case-study)."
metadata:
  version: "1.3.0"
  last_updated: "2026-11-03"
  status: active
  data_access_level: verified_only
  task_type: open-ended
  depends_on:
    - deep-research
    - mathematical-prover
    - academic-paper
    - academic-paper-reviewer
    - academic-pipeline
    - hypothesis-generation
  related_skills:
    - steingate-proof-doctor
    - steingate-citation-check
    - lean-comparator-validation
    - leaneval-submission-triage
    - arxiv-formalization-package
    - formalization-case-study
---

# SteinGate Pipeline — Project Workflow Orchestrator

This is a **project-level orchestrator** for Project SteinGate. It composes the
six local skills into the project's actual lifecycle (Lean formalization →
per-paper manuscript → submission) and bakes in the project's non-negotiable
constraints on every stage.

**It does not do substantive work itself.** Each phase dispatches to the
appropriate local skill. This file is the routing table.

## The 10-stage SteinGate paper pipeline

| # | Stage | Skill to use | Output artifact | Project gate |
|---|---|---|---|---|
| 0 | **Pick the paper slice** | this skill (read `preprints/CARVING_PLAN.md`) | `preprints/<NN>_<slug>/` opened | `paper_configuration_record.md` exists with status `LOCKED` or `PROPOSED` |
| 1 | **Verify source-of-truth builds** | `mathematical-prover` (Phase 0) + `steingate-proof-doctor` | exit 0 from `lake build` | source of truth is non-stale; `build.log` is informational only |
| 2 | **Phase-1 literature search** | `deep-research` (mode: `quick brief` or `lit-review`) | literature corpus | the corpus is added to `preprints/<NN>/sn-bibliography.bib` |
| 3 | **Lean proof work** (if any new lemmas needed) | `steingate-proof-doctor` (delegates to `mathematical-prover`) | updated `.lean` file | **`lake build` rc=0**; `#print axioms` = standard three; `scripts/verify.sh` passes |
| 4 | **Drafting** | `hourglass-paper-writer` (structure, waist, claim calibration) → `steingate-paper-drafter` (wraps `academic-paper`; read `references/paper19-writing-lessons.md` and, for proof-bearing papers, `references/formal-verification-presentation.md`) + `steingate-paper-format` | `manuscript.tex` draft | passes `Writing Quality Check`, the paper's non-negotiables, `figure-qa`, and the analytic-body/footnote check |
| 5 | **Self-review (agent-internal)** | `academic-paper` (mode: `revision`) | revised draft | passes the paper's configuration-record non-negotiables; no fabricated citations |
| 6 | **Citation check (iron rule)** | `steingate-citation-check` (delegates to `academic-pipeline` → `integrity_verification_agent`) | clean bib | every DOI verified; known-missing refs flagged |
| 7 | **Peer review simulation** | `academic-paper-reviewer` (mode: `full`) | reviewer reports | EIC + 3 reviewers + Devil's Advocate; 4-dimension scoring |
| 8 | **Revise** | `academic-paper` (mode: `revision` / `revision-coach`) | revised `manuscript.tex` | reviewer concerns addressed (point-by-point) |
| 9 | **Re-review + final integrity check** | `academic-paper-reviewer` (mode: `re-review`) + `steingate-citation-check` + `steingate-paper-format` (bundle sync) | "ready to submit" verdict | all five-Type citation hallucination patterns cleared; no reconciliation defects; source and bundle PDF text identical; page and figure counts updated |

If the paper's configuration record is still `PROPOSED`, stage 0 requires a
user confirmation step before drafting. The carving plan and any addenda define
the slice.

## Submission-side and arXiv skills

The 10-stage pipeline ends at "ready to submit." These skills cover the
external paths and do not replace stages 0–9.

| Skill | Use when |
|---|---|
| `lean-comparator-validation` | The submission must pass the official LeanEval comparator (`lake test`, nanoda, Lean kernel, axioms) and be packaged as a public exact-commit source repo. |
| `leaneval-submission-triage` | A LeanEval/math-challenge submission fails at `problem_catalog_verification`, returns 404/409/422, or the question is whether a benchmark problem is open, archived, or restorable. |
| `arxiv-formalization-package` | A `preprints/` paper is being prepared for arXiv: `sn-jnl` format, TikZ figures, pdfLaTeX gate, metadata, source-only tarball. |
| `formalization-case-study` | A paper about a completed Lean/Mathlib formalization needs statement fidelity, proof architecture, an evidence map, and honest benchmark scope. |

## The 4-role agent pattern (Lean-side)

The proof-side stages (1, 3) follow a 4-role agent pattern adapted from
`LeanMarathon/agents/`. Each role has a single concern; handoff is
explicit. The same project artifacts serve as the system of record for all four
roles — there is no separate "blueprint" file in this project; the
`evidence_map.md` and the `paper_configuration_record.md` together play the
blueprint role.

| Role | Project artifact | Stage in the pipeline | Concern |
|---|---|---|---|
| **Blueprinter** | `paper_configuration_record.md` (the locked statement + framing); `preprints/CARVING_PLAN.md` (the DAG) | Stage 0 | Cold-start: open a paper slice, lock the statement + DAG. **No proofs written here** — only `sorry`-bodied declarations if Lean statements need to be added before proofs. |
| **Target-Reviewer** | `evidence_map.md` (read-only) | Stage 0 (after Blueprinter), Stage 1 (before Worker) | Read-only: check that the locked statements cover the paper's thesis and that no orphan / extra declarations are present. **No Lean compilation, no editing.** |
| **Worker** | `lean/SteinGate/<File>.lean` | Stage 3 | Per-node proof work: prove one dynamic leaf (one `sorry` in the DAG). Respects local scope. **No upstream-parent escape hatch** — missing helpers are introduced as local refinement, not as blockers. |
| **Refiner** | `evidence_map.md` (illness-area edits) + `lean/SteinGate/<File>.lean` (target statement edits) | Stage 5 / Stage 8 | Issue triage: receive a flagged defect (reconciliation drift, manifest↔code drift, citation mismatch), classify against the source, repair with minimal scope creep. **No scope creep** — touch only the nodes that close the issue. |

The DAG-orchestrated proof discharge (Stage 3) iterates Worker → CI gate
(live `lake build`) → Refiner (if fail) → repeat. Each round closes one or more
dynamic leaves; the loop terminates when the paper's `evidence_map.md` has all
rows marked verified and `lake build` exits 0.

## How to dispatch (recipe)

When invoked with a paper-slice request:

1. **Open the carving plan** — `preprints/CARVING_PLAN.md` (or the relevant addendum). Read the entry for the target paper. Record the file list, the import DAG edges, and the "consumes" / "consumed by" relationships.
2. **Open the configuration record** — `preprints/<NN>_<slug>/paper_configuration_record.md`. Read the locked constraints. Mirror them verbatim into the dispatch.
3. **Open the evidence map** — `preprints/<NN>_<slug>/evidence_map.md`. This is the dependency-ordered declaration table the manuscript will cite.
3b. **Pull the proof-context brief** — query the pinned API index before any proof work:
   `python3 scripts/lean_index/query.py about <key constants>`, `find ...`,
   `show ...`, `uses ...`, `used-by ...`. Pass the exact names, signatures and
   modules to `steingate-proof-doctor`. The manual is
   [`../../scripts/lean_index/README.md`](../../scripts/lean_index/README.md).
4. **Run stage 1 (build verify)** — invoke `steingate-proof-doctor`'s `lake-build` check. The build must pass before any further work.
5. **Choose the entry point** based on what the user actually asked:
   - "Start a new paper" → stages 2 → 9
   - "Finish paper #N" → check current stage in the configuration record's `Operational Mode` / `Status` line, resume from there
   - "Revise paper #N based on reviewer comments" → stages 8 → 9
   - "Run citation check on paper #N" → stage 6
   - "Add a lemma to paper #N" → stage 3
   - "Generate a hypothesis for paper #N+1" → `hypothesis-generation`, then stages 3 → 9
   - "Re-derive the math before formalizing" → `mathematical-prover` Phase 0.5
6. **Walk the stages.** At each gate, surface the project-level constraint that gates it. Do not auto-override; the human-in-the-loop gates are listed below.
7. **Track state in** `preprints/<NN>_<slug>/PIPELINE_STATE.md` (create from the template at [`references/PIPELINE_STATE_template.md`](references/PIPELINE_STATE_template.md) if absent) — a small progress dashboard adapted from `academic-pipeline/templates/pipeline_status_template.md` for the SteinGate 10-stage pipeline and 4-role agent pattern.

## Human-in-the-loop gates (do not auto-cross)

These gates require the user. Surface and stop; do not proceed unilaterally.

- **Paper lock** — `paper_configuration_record.md` says `STATUS: PROPOSED`. The user must lock it.
- **Iron-rule citation pass** — every DOI must be confirmed by the user. The agent surfaces; the user confirms.
- **Submission to journal** — never auto-submit. The agent produces a submission-ready bundle; the user submits.

## Project non-negotiables — propagated to every stage

These constraints are applied to every dispatched stage. The dispatcher
surfaces them at the gate that gates them; it does not re-decide them. The
paper-specific ones come from that paper's configuration record.

1. **Paper-specific constraints.** Read forbidden terms, rate conventions and
   scope limits from the paper's configuration record and inject them into every
   dispatched stage. Do not hard-code them in this skill.
2. **Reporting, not re-proving — unless the paper's contract says analytic.**
   By default, drafting stages cite Lean declarations as black-box theorems and
   do not re-derive proofs in prose. When the target audience is not proof
   engineers (a statistics or applied-probability venue, for instance) and the
   configuration record says the body proofs must be analytic, the body carries
   the paper's own argument and the declarations move to one footnote per proof
   plus the artifact appendix. A body proof that consists only of declaration
   names is the defect *declaration-list proof*; rewrite it.
3. **Self-containment.** Each paper restates earlier-in-DAG results inline as
   hypotheses or cited facts.
4. **Lee–Yang is the method**, not "the iid Bernoulli local-CLT." Rate contrast
   is framed as regimes, not head-to-head.
5. **Iron-rule citations.** Every DOI is verified before submission.
6. **Zero `sorry` proof tokens** in paper-eligible `.lean` files. A text grep
   for "sorry" is not authoritative because the word occurs in docstrings.
   Verify with `#print axioms` / `scripts/verify.sh`; `lake build` is necessary
   but not sufficient.

## When the project-specific helper skills kick in

The two project-specific helper skills in this folder are wrappers that
encapsulate the local-skill calls together with the project constraints:

- **[`steingate-proof-doctor`](../steingate-proof-doctor/SKILL.md)** — wraps `mathematical-prover` and adds the project's `SteinGate` namespace style, the plan-id header convention, the paper's forbidden-term list, the no-aggregator-file rule, and the live-`lake build` + `#print axioms` verification protocol (`scripts/verify.sh`).
- **[`steingate-citation-check`](../steingate-citation-check/SKILL.md)** — wraps `academic-pipeline` → `integrity_verification_agent` and adds the project's specific known-missing references and DOI digit-fix audit.

Both Lean-side helpers share the pinned API index:
[`../../scripts/lean_index/README.md`](../../scripts/lean_index/README.md). Stage 1 and
Stage 3 should begin with `python3 scripts/lean_index/query.py about/find/show/uses`, and
the proof doctor passes that brief to `mathematical-prover`. The index is a snapshot; rebuild
it when the proof change must be visible to later stages.

The other four local skills (`deep-research`, `academic-paper`, `academic-paper-reviewer`, `hypothesis-generation`) are dispatched **as-is**, but with the project constraints injected into their mode parameters. Do not wrap them — let them run unmodified against the project constraints.

## Failure modes specific to this project

(Drawn from the project's own history as documented in `CARVING_PLAN.md` and the
`evidence_map.md` files.)

- **Declaration-list proof.** A proof environment whose content is declaration
  names, cross-references and a claim that the development covers the result.
  It reads as authority rather than evidence and hides the uncovered step. Write
  the argument; move the names into one footnote; keep the record in the
  appendix.
- **Local-path leakage.** `.lean` module names, script names, worktree names,
  internal ledger names and "the source tree is openly available" phrasing in a
  manuscript. The paper names results, not files. Check the built PDF text with
  `pdftotext`, not only the source.
- **Stale `build.log` files.** Per-paper `build.log` may be stale. Trust the live `lake build` output, not the log.
- **"sorry" grep false positives.** A textual grep for `sorry` returns ~6 matches per file in some cases; these are prose in docstrings, not proof tokens. The authoritative check is `#print axioms` / `scripts/verify.sh`; the `lake build` sorry linter is a supporting signal.
- **Lean-toolchain drift.** `lean-toolchain` is pinned to `v4.34.0-rc2`; mathlib pinned in `lake-manifest.json`. Do not bump casually.
- **Import graph drift.** If a new file is added, run `grep -rh "^import SteinGate\." lean/SteinGate/ | sort -u` and cross-check the result against the carving plan's DAG. Update both `CARVING_PLAN.md` and the affected paper's `evidence_map.md`.
- **Mistranscription → wrong-statement syndrome.** Per the `mathematical-prover` skill's Phase 0.5, a published-paper erratum (a published Lemma 2 with a sign error) was caught only by fresh-context re-derivation. Always run Phase 0.5 for any new Lean target whose content is a nontrivial algebraic/calculus/inequality claim.
- **`lake clean` mid-edit.** A `lake clean` blows away `.olean` files; the next build is a full rebuild. Do not run it unless everything is saved.

## See also

- [`AGENTS.md`](../../AGENTS.md) — primary entry point, layout, build commands, full constraints list.
- [`preprints/CARVING_PLAN.md`](../../preprints/CARVING_PLAN.md) — the carving plan and import DAG.
- `preprints/CARVING_PLAN*.md` — the carving plan and its addenda, when present.
- [`.github/agents/steingate-lean-author.md`](../../.github/agents/steingate-lean-author.md) — the Lean-code authoring custom agent.
- [`.github/agents/steingate-paper-drafter.md`](../../.github/agents/steingate-paper-drafter.md) — the manuscript-drafting custom agent.
- Architectural inspiration: `LeanMarathon/agents/` (4-role agent pattern: Blueprinter / Target-Reviewer / Worker / Refiner) and `lean-stat-learning-theory/vibe-recipe/` (decompose aggressively / minimize context pollution). Read these if you are designing a new project-specific helper skill.
