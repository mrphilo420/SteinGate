---
name: hourglass-paper-writer
description: "Use whenever the user asks to draft, restructure, diagnose, or review a scientific paper, thesis chapter, or manuscript section (title, abstract, introduction, methods, results, discussion, conclusion), or asks whether a paper flows, has a clear story, or reads well. Enforces the hourglass contract: broad context narrows monotonically to numbered questions, the core stays narrow, and the discussion widens back without introducing new claims. Binds structure to evidence discipline: every claim carries a status label, every estimate an uncertainty, every citation a verified source. Use for 'structure my paper', 'review my intro', 'reverse outline', 'hourglass check', 'my discussion feels weak', 'tighten my abstract', 'does this title overclaim', 'is this proof just citing Lean declarations'."
metadata:
  version: "1.1.0"
  last_updated: "2026-11-03"
  status: active
  data_access_level: verified_only
  task_type: open-ended
  depends_on: []
  related_skills:
    - academic-paper
    - academic-paper-reviewer
    - paper-review
    - deep-research
---

# Hourglass Paper Writer

A paper is not a container for sections. It is a controlled change of scope. The
reader starts with the field, is walked down to one answerable question, is held
there while the evidence is presented, and is then walked back out to what the
answer means. That path is the hourglass. Everything in this skill exists to
make the path checkable rather than merely admired.

**The one idea.** The hourglass is a *monotonicity contract on scope*, not a
section order. A paper can have Introduction, Methods, Results, Discussion in the
right order and still fail the hourglass, because its introduction widens after
stating the question, or its discussion asserts a field-level implication that no
result licenses.

## When to use this

- "Structure my paper" / "does this paper have a clear story"
- "Review my introduction" / "my discussion feels weak" / "the ending is flat"
- "Reverse outline this manuscript" / "hourglass check"
- "Tighten the abstract" / "does this title overclaim"
- "Turn these results into a paper"
- "The reviewer says the contribution is unclear"

Not for: constructing or checking proofs, applying a journal's document class,
verifying citations, or running a full multi-stage paper pipeline. This skill
owns shape and claim calibration. It calls those steps rather than
reimplementing them.

## Modes

Default to **diagnose** when a draft exists. Do not start rewriting sentences
before the shape is known to be sound; that is how a well-written paper keeps a
broken argument.

| Mode | Input | Output |
|---|---|---|
| `outline` | question, evidence inventory, target venue | a filled `templates/hourglass-outline.md` |
| `draft` | outline or notes | section prose, one section at a time |
| `diagnose` | existing manuscript | level trace, named defects, closure table, fix order |
| `revise` | manuscript + findings | edited sections plus a change log |
| `extract` | manuscript | title, abstract, highlights only |
| `review` | manuscript | severity-ranked report in the shape of `templates/structure-review.md` |

`diagnose` and `review` differ in scope: `diagnose` returns a repair plan for the
author; `review` returns a verdict a third party could act on.

## Before writing a single sentence

Read, in this order, and never draft from memory of the paper:

1. The manuscript itself, all of it. Structural advice from an abstract alone is
   guesswork.
2. The project's constraint record: target venue and its guidelines, length,
   forbidden terms, notation conventions and scope limits.
3. The result inventory: which theorems, tables, figures or experiments exist,
   and what status each one has.
4. The project outline, or the paper's slice of the larger argument.

If a fact is not in one of these, it is not available for the draft. Ask, or
leave a marked gap. Do not fill it with plausible prose.

## The contract

Five gates, applied in order. A later gate cannot rescue an earlier one.

### Gate 1 — Shape: the level trace

Tag every paragraph with the scope level it operates at, then check that the
sequence is monotone.

| Level | Unit of analysis | Usually lives in |
|---|---|---|
| **L0** | the field and why it matters | Introduction ¶1 |
| **L1** | the subfield or problem class | Introduction ¶1–2 |
| **L2** | the specific gap or failure | Introduction ¶2–3 |
| **L3** | the question or objective | end of Introduction |
| **L4** | the object, design, dataset, or formal setting | Methods / Preliminaries |
| **L5** | the result | Results / Proofs |
| **L6** | the implication, bounded | Discussion |

Pass conditions:

- L0 → L3 is non-increasing. Once the paper has narrowed, it does not widen
  again before the waist.
- L4 and L5 are flat. The core never makes field-level claims.
- L5 → L6 is non-decreasing, and every step up is licensed by a named result.
- No paragraph jumps more than one level. A jump of two is a missing paragraph,
  not a stylistic choice.

### Gate 2 — Waist: one sentence

The narrowest point must be statable in one sentence, with no citations and no
field-level framing:

> We *[operation]* *[object]* under *[conditions]* to establish *[result]*.

If you cannot produce that sentence, the paper has no waist; it has a topic.
Write the sentence before drafting the abstract. For a theoretical paper the
object is the formal setting and the operation is the proof; for an empirical
paper the object is the design and the operation is the comparison.

### Gate 3 — Closure: questions in, answers out

Extract the numbered questions from the end of the Introduction and the answers
from the Conclusion. They must match in **count, order, and label**.

| Question | Answered where | Claim status |
|---|---|---|
| (i) … | §5.1, Theorem 4.2 | PROVED |
| (ii) … | §5.3, Table 2 | NUMERICAL |
| (iii) … | §6 | OPEN — stated as such |

An objective with no answer is an orphan objective. An answer with no objective
is an orphan result. Either one is a structural defect, not a wording problem.

### Gate 4 — Calibration: the verb matches the evidence

One evidence status per claim, carried unchanged from abstract to conclusion.
The full ladder is in [`references/claim-and-evidence.md`](references/claim-and-evidence.md);
the short form is:

> `proves` ← proof · `shows` ← measurement · `indicates` ← association ·
> `suggests` ← inference · `may` ← speculation.

The abstract may never use a stronger verb than the weakest link in the body's
support chain.

### Gate 5 — Production

The paper compiles, every reference resolves, every figure was rendered and
inspected, every citation was verified against its source, and the declarations
match what actually happened. Formatting mechanics and citation verification are
separate passes; this gate is a checklist, not a rewrite.

## Section playbook (short form)

Full move sequences, sentence frames and worked before/after rewrites are in
[`references/section-playbook.md`](references/section-playbook.md).

| Section | Its job | Pass test | Characteristic failure |
|---|---|---|---|
| Title | Name the object and the finding, searchably | A reader can predict the result | Asserts more than the abstract |
| Abstract | The whole hourglass in one paragraph | Every number also appears in the body | Drifts from the final results |
| Introduction | Narrow L0 → L3 and hand off | Ends on a numbered question | Funnel leak after the questions |
| Related work | Build the gap, not a bibliography | Ends with what is still open | Paper-by-paper summary |
| Methods / Preliminaries | Hold the waist | A competent reader could repeat it | Justification omitted |
| Results / Proofs | Answer the questions in order | One finding per paragraph | Results section explains |
| Discussion | Widen from L5 to L6 | Every widening traces to a result | Re-states the results |
| Conclusion | Close the loop | Same questions, same order | Introduces a new claim |
| Declarations | State what happened | Matches the process | AI use described vaguely |

### Paragraph-level hard rules

- **Claim first, consequence last.** A paragraph opens with the sentence that
  states its point and closes with the sentence that hands off to the next. A
  topic sentence placed at the end of a paragraph forces the reader through the
  evidence before knowing what it is for; that is a reverse paragraph, not a
  topic sentence.
- One claim per paragraph. Six sentences is the working ceiling; past that the
  paragraph is two paragraphs. The abstract is the exception: it is one
  paragraph by convention, and its six moves may run to ten or twelve
  sentences.
- Every sentence earns its place by advancing the level trace or supplying
  evidence. Transition words are not structure. "However" does not create a
  contrast that is not there.
- No sentence may be true of a different paper. If "Recent years have seen
  growing interest in X" could open a thousand manuscripts, it carries no
  information and must be replaced with a specific, citable statement.

## Pick the archetype before applying the template

The waist is not always "Methods and Results". Applying the empirical template
to a theorem paper produces a fake Methods section and a Results section that
apologises for being mathematics.

| Archetype | Narrow core | Waist sentence test | Typical failure |
|---|---|---|---|
| Empirical (IMRaD) | Methods + Results | name the design and the primary outcome | methods creep into results |
| Theoretical / mathematical | Preliminaries + Results + Proofs | state the main theorem with all hypotheses | hypotheses appear mid-proof |
| Formalization | Statement + module + axiom audit | name the declaration and its axiom footprint | "verified" claimed for partial coverage |
| Computational / ML | Data + model + evaluation protocol | name baseline, metric, split | benchmark claim without ablation |
| Qualitative | Sampling + coding + theme derivation | name the analytic procedure and audit trail | themes presented without procedure |

For a math or formalization paper the hourglass still holds: the Introduction
narrows to the theorem, the Preliminaries and Proofs are the waist, and the
Discussion widens to consequences. What changes is that L5 is a proof, not a
measurement, and the pass test is an axiom audit rather than a confidence
interval.

When the audience is not proof engineers, the waist is the *mathematical*
argument. Keep the analytic proof in the body, confine declaration names to
footnotes, and put the artifact record and proof-status ledger in an appendix. A
proof that lists declarations instead of arguing is the named defect
*declaration-list proof*.

## Deterministic checks

Run the scanner before reading closely. It measures shape; it does not judge
quality, and it cannot see whether a claim is true.

```
python3 skills/hourglass-paper-writer/scripts/hourglass_scan.py \
  path/to/manuscript.tex
```

It reports section word shares, paragraph and sentence lengths, the abstract
budget, whether a narrow core is identifiable, whether the Discussion introduces
new formal content, whether a limitations paragraph exists, and a bounded list
of overclaim and hedge patterns. The abstract range is a deliberately wide
default (120–350); pass `--abstract-range` to match the venue. `--json` for
machine use, `--strict` to exit non-zero on any warning or failure.

Treat its output as a list of places to look, not as findings. A flagged
sentence may be correct; an unflagged section may be hollow.

## Output contract

### `draft` mode

Return prose plus a short header stating: the question the section answers, the
level the section operates at, and the claim status of anything asserted. Never
return a section without saying what it is for.

### `diagnose` / `review` mode

Use [`templates/structure-review.md`](templates/structure-review.md). Minimum
contents:

1. **Verdict** — at most 60 words, no hedging.
2. **Level trace** — one row per paragraph, or per section for long papers.
3. **Waist sentence** — quoted, or `NOT FOUND` with the reason.
4. **Closure table** — question, location, status.
5. **Findings** — severity (blocking, major, minor), named defect, location, why
   it matters, concrete fix.
6. **Fix order** — at most four items, structural before cosmetic.
7. **Rubric** — the eight criteria, total out of 16, and the band.

Every finding cites a location. "The discussion is weak" is not a finding.
"The discussion states a field-level implication in ¶2 that no result licenses;
either cite Theorem 4.2 or downgrade to 'suggests'" is a finding.

## Named defects

Use these names in review comments; they make the defect actionable and
searchable. Definitions, symptoms and fixes are in
[`references/diagnostics.md`](references/diagnostics.md).

| Defect | One-line test |
|---|---|
| Funnel leak | does the Introduction widen after the questions? |
| Diffuse waist | can you state the waist sentence? |
| Methods creep | does Results describe how something was done? |
| Results re-run | does Discussion repeat numbers instead of interpreting? |
| Unlicensed widening | does each implication trace to a named result? |
| Orphan objective | is every numbered question answered? |
| Orphan result | does every result answer a stated question? |
| New-claim conclusion | does the Conclusion add a claim or number? |
| Abstract drift | do abstract numbers and labels match the body? |
| Title overclaim | does the title assert more than the abstract? |
| Citation laundering | does the cited work actually support the sentence? |
| Hedge mismatch | is the verb stronger than the evidence? |
| Reverse paragraph | does evidence precede its claim? |
| Table narration | does prose read out cells one by one? |
| Declaration-list proof | does the proof argue, or list verification artifacts? |

## Adapting to a project

This skill is the structural layer, not the whole workflow. When a project
supplies its own pipeline, the project wins on facts and this skill wins on
shape.

- A paper's constraints come from its own configuration or venue file, never
  from this skill. Length, forbidden terms, notation conventions and scope
  limits are per-paper.
- Evidence labels, status-surface synchronisation and the self-citation rule are
  project rules as much as writing rules. If the project has a stronger form,
  apply the stronger form.
- Run the prose-quality gate after the structure is sound. Rewriting sentences
  in a section that should not exist is wasted work.
- Formatting belongs to the venue's document class; citation verification
  belongs to a dedicated integrity pass.
- If the project requires a closure report (what changed, the route, the audit),
  give it one.

## References

| File | Purpose |
|---|---|
| [`references/section-playbook.md`](references/section-playbook.md) | Move sequences, sentence frames and before/after rewrites for every section |
| [`references/claim-and-evidence.md`](references/claim-and-evidence.md) | Status labels, verb ladder, hedging, scope statements, citation and disclosure rules |
| [`references/diagnostics.md`](references/diagnostics.md) | Reverse outline, the named defects in full, and the scoring rubric |
| [`templates/hourglass-outline.md`](templates/hourglass-outline.md) | One-page structural plan to fill before drafting |
| [`templates/structure-review.md`](templates/structure-review.md) | Output skeleton for `diagnose` and `review` |
| [`scripts/hourglass_scan.py`](scripts/hourglass_scan.py) | Structural telemetry: word shares, waist detection, defect heuristics |

## Related skills

| Skill | Relationship |
|---|---|
| [`academic-paper`](../academic-paper/SKILL.md) | The full multi-agent writing pipeline when the task is a whole paper from scratch. |
| [`academic-paper-reviewer`](../academic-paper-reviewer/SKILL.md) | Multi-persona peer-review simulation for a submission-ready draft. |
| [`paper-review`](../paper-review/SKILL.md) | Technical and editorial proofing. Pairs with the structural review here; run both. |
| [`deep-research`](../deep-research/SKILL.md) | Literature search and evidence synthesis before the gap argument is written. |
| [`academic-pipeline`](../academic-pipeline/SKILL.md) | Stage orchestration when the work spans research, drafting and review. |
