---
name: steingate-paper-drafter
description: "Project drafting wrapper for the SteinGate series manuscripts. Wraps academic-paper (full/revision) and hourglass-paper-writer, then runs the mandatory STE-flavored ASD-STE100 rewrite (prose only, not strict mode), the ste-lint per100w gate (at least 40% drop), figure QA, the steingate-citation-check DOI gate and a configuration-record self-review. Also enforces the analytic-body / Lean-footnote presentation rule on proofs, the closed-form solutions table, local-path hygiene and the two-version bundle sync. Use for 'draft paper #N', 'apply the STE gate', 'run the writing quality check', 'revise the manuscript'. Not for LaTeX class/bibliography mechanics (`steingate-paper-format`) or DOI verification (`steingate-citation-check`); it calls them rather than reimplementing them."
---

# steingate-paper-drafter

This skill wraps the **[academic-paper](../academic-paper/SKILL.md)** skill (Springer Nature `sn-jnl` pipeline) with the **STE writing quality gate** from [`references/ste-writing-skill.md`](references/ste-writing-skill.md).

The STE gate is a mandatory post-draft step that rewrites manuscript prose into ASD-STE100 Simplified Technical English. This removes "AI slop" (em-dashes, passive voice, marketing adjectives, stacked hedges, long run-ons) while preserving mathematical content, citation keys, and formal theorem statements.

## Workflow

### Phase 1 — Paper loading (same as academic-paper)

1. Read `paper_configuration_record.md` — locked topic, journal, word count, constraints.
2. Read `evidence_map.md` — dependency-ordered Lean declarations the paper cites.
3. Read the corresponding entry in `CARVING_PLAN.md` (or the relevant addendum) — narrative thesis, what it consumes, what consumes it.
4. Read the actual `.lean` source files and re-grep `import SteinGate.*` to confirm the DAG hasn't drifted.

### Phase 2 — Source-of-truth verification (same as steingate-build-doctor)

5. Run `lake build SteinGate.<Module>` on every file the paper covers. Confirm exit 0.
6. The on-disk `build.log` is unreliable; the live build is canonical.

### Phase 3 — Drafting (same as academic-paper, springer-journal-article pipeline)

7. Load [`../hourglass-paper-writer/SKILL.md`](../hourglass-paper-writer/SKILL.md)
   first. It owns the hourglass contract, the waist sentence, the closure test and
   the claim-calibration ladder. Then read
   [`references/paper19-writing-lessons.md`](references/paper19-writing-lessons.md)
   before drafting. It carries the evidence-label discipline, self-citation rule,
   figure/layout checks and the final pre-submission checklist learned from paper
   19. If the paper reports Lean-checked results, also read
   [`references/formal-verification-presentation.md`](references/formal-verification-presentation.md)
   before writing the first proof. Then use the `academic-paper` skill in `full`
   mode with:
   - Journal: Springer Nature `sn-jnl`
   - Reference style: `sn-mathphys-num` (numbered) or `sn-mathphys-ay`
     (author-year), whichever the configuration record locks
   - Single-author byline
8. Produce `manuscript.tex` and verify the project build command exits 0. Use `tectonic -X compile manuscript.tex` when `latexmk` is unavailable.
   Where `academic-paper`'s paragraph-length guidance (2–8 sentences)
   conflicts with the hourglass six-sentence ceiling, the hourglass ceiling
   wins; the abstract keeps its own 6–12 sentence budget.

### Phase 3b — Formal-verification presentation (proof-bearing papers)

A paper that reports Lean-checked results has two audiences: readers who will
judge the mathematics, and readers who will ask what the machine checked. Serve
both, in that order. The full contract is in
[`references/formal-verification-presentation.md`](references/formal-verification-presentation.md).
The hard rules at drafting time:

- **The body proof is an argument.** Give the substitution, the inequality, the
  limiting step. If the proof reads as a list of declaration names, it is the
  named defect *declaration-list proof*; rewrite it.
- **Lean lives in footnotes.** One footnote per proof, at the end, naming the
  declarations and what each one checks. Appendix A carries the artifact record
  and the proof-status ledger and is exempt from the footnote rule.
- **The abstract states the split.** "The proofs are analytic. A Lean 4
  development independently checks the core statements; the named remainder is
  open." Never "every theorem is formally verified" for partial coverage.
- **Show the solutions.** Put a table of closed forms early, reference it from
  the introduction, and put mathematics in the cells rather than theorem numbers.
- **Check displayed identities at a small instance** ($n=1$, $d=1$, $d=2$)
  before writing them into a proof. A transcription check, not a proof.
- **Computed figures are consistency checks.** Say so in the caption and say that
  no theorem depends on them.
- **No local paths.** No `.lean` module names, script names, worktree names or
  internal ledger names in the manuscript. The data-availability statement says
  what a reader can obtain, not where the author keeps it.
- **Language.** Read the language from the configuration record; when the venue
  allows either, use American English and scan for the usual British residue.

### Phase 4 — STE writing quality gate (NEW — this skill's addition)

9. **Run the STE linter** on the draft:
   ```
   python3 scripts/ste-lint.py preprints/<NN>_<slug>/manuscript.tex
   ```
   Record the `per100w` score.

10. **Apply the STE writing skill** from [`references/ste-writing-skill.md`](references/ste-writing-skill.md):
    - Mode: **STE-flavored** (not strict — the strict mode's ~900-word dictionary lockdown is too narrow for mathematical prose).
    - The STE rules apply to **prose only**: abstracts, introductions, discussions, conclusions, section commentary, figure captions, footnotes.
    - The STE rules **do not** apply to:
      - Mathematical equations, displayed formulas, or inline math (`$...$`, `\[...\]`)
      - Theorem/lemma/proof environments
      - Citation keys (`\cite{...}`)
      - Code listings or algorithm pseudocode
      - Proper names, identifiers, or bibliographic entries
      - Direct quotations from other sources
    - Self-lint checklist (from the STE skill):
      1. Any sentence over 20 words? Split it.
      2. Any semicolon? Replace with a period.
      3. Any contraction? Expand it.
      4. Any passive voice with a known actor? Make it active.
      5. Any "-ing" main verb, nominalization ("perform an analysis"), or phrasal verb ("spin up")? Replace with a plain verb.
      6. Same thing named two ways? Pick one name.

11. **Re-lint the STE pass**:
    ```
    python3 scripts/ste-lint.py preprints/<NN>_<slug>/manuscript.tex
    ```
    The `per100w` score must drop by **at least 40%** from the pre-STE score. If it does not, re-apply the skill with stricter mode.

12. **Verify the project build still passes** after the STE rewrite. If the build breaks, fix only the LaTeX-breaking changes (escaped characters, fragile commands inside `\cite`, etc.) — do not back out the STE fixes.

### Phase 4b — Figure QA

Run the figure gate from the repository root:

```
python3 skills/steingate-paper-format/scripts/figure-qa.py preprints/<NN>_<slug>/manuscript.tex --render
```

Every inline TikZ figure and included PDF must compile on its own with no
text-box collision. Inspect the PNG previews at final width. This is a
mechanical check, not a substitute for looking at the page.

### Phase 5 — Citation integrity (same as steingate-citation-check)

13. Run `steingate-citation-check` on the manuscript. Every DOI must be WebSearch-verified.

### Phase 6 — Self-review

14. Re-read the manuscript against the paper's `paper_configuration_record.md`:
    - Apply its forbidden terms, rate conventions and scope limits verbatim.
    - Rate contrast as regimes, not head-to-head.
    - Reporting, not re-proving.
    - Self-containment: restate (don't re-derive) definitions and earlier-in-DAG theorems.
    - Honest scope statements (per-paper from CARVING_PLAN).
15. Run the paper-19 final checklist
    (`references/paper19-writing-lessons.md` §9) as a deliverable, not a habit:
    status labels, no unpublished self-citation, every DOI verified, every
    figure rendered and inspected, no stale conjecture/open sentence, and the
    manuscript, configuration record, evidence map and README agreeing.
16. Run the formal-verification checklist
    (`references/formal-verification-presentation.md` §10): analytic body
    proofs, declarations confined to footnotes and the artifact appendix,
    solutions table referenced, computed figures labeled as consistency checks,
    no local file/script/worktree/ledger names, and the language scan clean.
    When two versions exist, rebuild both and sync source, arXiv bundle, tarball
    and top-level PDF; then update every page and figure count.

## STE rules applied in this skill

The full STE rule set is in [`references/ste-writing-skill.md`](references/ste-writing-skill.md). The paper-drafter applies these rules at the **paragraph and sentence level** during Phase 4:

### Word-level rules (always apply)

| Instead of | Use |
|---|---|
| begin, commence, initiate | start |
| utilize, leverage | use |
| facilitate | help |
| ensure | make sure |
| prior to | before |
| subsequent to | after |
| regarding, concerning | about |
| obtain, acquire | get |
| demonstrate | show |
| additionally, furthermore, moreover | also |
| comprehensive | full, complete |
| seamless, robust, cutting-edge, etc. | (omit marketing adjectives) |
| in order to | to |
| a variety of | (omit or specify) |
| due to the fact that | because |
| it is important to note | (omit — just state the fact) |

### Sentence-level rules (always apply)

- Active voice: "Theorem 3 implies the bound" not "the bound is implied by Theorem 3".
- Use a verb for an action: "analyze the rate" not "perform an analysis of the rate".
- No stacked auxiliaries: not "it is important to note that this may help to improve". Write "this improves the rate."
- No `-ing` main verb where a simple tense works.
- No contractions: write "do not" not "don't", "it is" not "it's".
- No semicolons: write two sentences.
- One topic per paragraph, max six sentences.

### Mode selection

| Context | Mode |
|---|---|
| Abstract | STE-flavored |
| Introduction | STE-flavored |
| Theorem/proof/definition | **exempt** (preserve formal language) |
| Derivation prose | STE-flavored |
| Discussion | STE-flavored |
| Figure captions | STE-flavored (short imperative style) |
| Footnotes | STE-flavored (strict if procedural) |
| Bibliography entries | **exempt** (citation style governs) |

## Project constraints (enforced at every phase)

- **Paper-specific non-negotiables.** Read forbidden terms, rate conventions and
  scope limits from `preprints/<NN>_<slug>/paper_configuration_record.md` and
  apply them verbatim. Do not add paper-specific strings or exponents to this
  skill.
- **Rate contrast as regimes**, not head-to-head.
- **Reporting, not re-proving.**
- **Iron-rule citations.** Every DOI verified.
- **Self-containment.** Restate — do not re-derive.

## References

| File | Purpose |
|---|---|
| [`references/paper19-writing-lessons.md`](references/paper19-writing-lessons.md) | Hourglass structure, evidence labels, self-citation rule, figure/layout checks and final checklist from paper 19 |
| [`references/formal-verification-presentation.md`](references/formal-verification-presentation.md) | Analytic body proofs, declarations in footnotes, artifact appendix, solutions table, local-path hygiene, version and bundle sync |
| [`references/ste-writing-skill.md`](references/ste-writing-skill.md) | The distilled ASD-STE100 agent skill (strict + flavored modes) |
| [`references/experiment-results.md`](references/experiment-results.md) | Cross-model experiment: STE cuts slop by 50–74% |
| [`references/experiment-results-openai.md`](references/experiment-results-openai.md) | gpt-5.5 per-category detail |
| [`references/before-after-samples.md`](references/before-after-samples.md) | Real baseline-vs-STE side-by-sides |
| [`scripts/ste-lint.py`](scripts/ste-lint.py) | Heuristic anti-slop linter (violations per 100 words) |
| [`scripts/run-openai.py`](scripts/run-openai.py) | Reproduction script for the OpenAI experiment |

## Related skills

| Skill | Relationship |
|---|---|
| [`hourglass-paper-writer`](../hourglass-paper-writer/SKILL.md) | Structural and claim-calibration layer: hourglass contract, waist sentence, closure test, named defects. Load it before Phase 3. |
| [`steingate-paper-format`](../steingate-paper-format/SKILL.md) | LaTeX-side: sn-jnl class, sn-mathphys-num style, project build command and figure QA. Use for formatting after drafting. |
| [`academic-paper`](../academic-paper/SKILL.md) | The 12-agent writing pipeline (modes: full, revision, revision-coach, etc.). This skill wraps it with the STE gate. |
| [`steingate-citation-check`](../steingate-citation-check/SKILL.md) | Citation-integrity gate — run after the STE rewrite. |
| [`steingate-pipeline`](../steingate-pipeline/SKILL.md) | Project-level orchestrator. The paper-drafter is one stage (Stage 4). |
| [`paper-review`](../paper-review/SKILL.md) | Review skill — complementary to drafting. |
