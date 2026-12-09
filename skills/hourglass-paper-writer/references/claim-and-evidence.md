# Claim and evidence discipline

Structure tells the reader where they are. Evidence discipline tells them how
much to believe. A paper with a perfect hourglass and an uncalibrated claim is
still wrong, because the reader leaves with more confidence than the artifact
supports.

This file is the operational form of that discipline. The labels below are a
convention: adopt them wholesale, or map them onto the project's own labels.
What matters is that one label is chosen and carried consistently.

---

## 1. The status labels

Every substantive claim carries exactly one label. The label is part of the
claim and travels with it wherever the claim appears.

| Label | Meaning | What must exist in the artifact |
|---|---|---|
| `PROVED` | Machine-checked in a proof assistant, with no admitted goals and standard axioms only | The artifact builds; the project's audit command was run and its output recorded |
| `PROVED-BY-HAND` | Complete paper proof, not formalized | A proof in the manuscript, with every cited lemma either proved or cited |
| `PROVED-COMPUTER-ASSISTED` | Exact or ball-arithmetic certificate, outside a proof assistant | A reproducible script and its output, archived |
| `CONDITIONAL` | Proved implication from named hypotheses | The hypotheses are stated as assumptions, not buried in a proof |
| `NUMERICAL` | Finite-precision evidence only | The experiment, its precision, and its seed |
| `OPEN` | No proof; the exact missing statement is named | A precise statement of what would close it |

Two rules that are broken most often:

- **`PROVED` requires the audit, not the intention.** An artifact that builds
  with an admitted goal still builds (`sorry` in Lean, `Admitted` in Coq). Run
  the audit.
- **Partial coverage is not `PROVED`.** If one clause of a theorem is
  machine-checked and another is hand-proved, the theorem's label is the weakest
  clause's label, and the paper says which is which.

---

## 2. The verb ladder

Match the verb to the evidence. The ladder runs from strongest to weakest:

| Verb | Licensed by | Not licensed by |
|---|---|---|
| proves, establishes, guarantees, rules out | deductive proof, kernel-checked, or a complete hand proof | a simulation, a special case, a numerical agreement |
| shows, demonstrates, finds | direct measurement with an adequate design | an association from an observational design |
| indicates, is associated with, predicts | observed association, limited design | a mechanism claim |
| suggests, is consistent with, points to | indirect inference, triangulation | a measured effect |
| may, could, might, we speculate | explicitly flagged speculation | anything measured |

**The weakest-link rule.** The abstract may not use a stronger verb than the
weakest link in the body's support chain. If §5 proves a special case and §6
extrapolates, the abstract says "for [special case]" or it says "suggests".

**The consistency rule.** The same claim gets the same verb in the abstract,
the Introduction's contribution list, the Results heading, the Discussion's
first paragraph, and the Conclusion. Drift between these five surfaces is the
single most common integrity defect in a revised manuscript.

---

## 3. Hedging

Hedging is not politeness. It is a measurement of uncertainty, and it must be
calibrated in both directions.

**Under-hedging** (overclaim):

- "X causes Y" from a cross-sectional association.
- "We prove" for a numerical check.
- "All" or "always" from a finite sample.
- "Novel" or "first" without a documented search.
- "Significantly" with no test.

**Over-hedging** (a defect too, and less often caught):

- "may potentially suggest" for a directly measured effect.
- "it seems that" for a theorem.
- Three hedges in one sentence. The reader cannot tell what is uncertain.

**The calibration test.** For each hedge, ask: *what observation would remove
it?* If nothing would, the hedge is decoration and should be deleted. If
something would, the hedge is load-bearing and the paper should say what that
observation is.

---

## 4. Scope statements

A claim without a scope is a claim about everything. State, for each headline
result:

1. **The population or class**: which objects, which data, which measures.
2. **The regime**: parameter range, sample size, dimension, assumptions.
3. **The boundary**: what the artifact does *not* cover, stated as precisely as
   the positive claim.

Frames:

- *For [class] satisfying (A1)–(A3), and for [regime], …*
- *This does not establish [X]; doing so would require [specific missing
  statement].*
- *The bound is not uniform in [parameter]; §6 explains why.*

The boundary sentence is not a weakness. It is what makes the positive claim
auditable, and reviewers read it as competence rather than as retreat.

---

## 5. Numbers

Every reported number needs enough context to be checked.

| Element | Requirement |
|---|---|
| Estimate | The point estimate, with the same precision as the table |
| Uncertainty | Confidence or credible interval, or an explicit standard error |
| Sample | `n`, and the unit of `n` (subjects, cells, runs) |
| Units | Stated once, consistently |
| Test | Name of the test, the statistic, the degrees of freedom |
| p-value | Two or three significant figures, not `p < 0.05` as a finding |
| Software | Version and key package versions for anything computed |
| Randomness | Seed, or a statement that the result is deterministic |

Rules:

- An effect size without an interval is a rumour.
- "Significant" is a statistical term. Use it only with a test, and never as a
  synonym for "large" or "important".
- Do not round a number in the abstract differently from the body.
- A percentage change needs its baseline. "A 40% improvement" over what?

---

## 6. Negative and unexpected results

- Report them. A paper that reports only confirming results is a brochure.
- Give the negative result its own paragraph with the same number discipline as
  a positive one.
- Distinguish "we found no effect" from "we could not detect an effect". The
  second needs a power statement.
- An unexpected result that contradicts the paper's framing is a finding, not
  an embarrassment. Discuss it in the Discussion under mechanism, and say what
  it implies for the interpretation.

---

## 7. Status surfaces must agree

When a claim changes status, every surface that carries it changes in the same
edit:

- the manuscript: abstract, theorem or result statements, status table;
- the project's result inventory or evidence map;
- the project's configuration record, if it carries a status table;
- the project README or status page;
- the proof-assistant audit file, if a machine-checked headline is added;
- any verification log.

A reader must never find the abstract, the theorem, the status table and the
result inventory disagreeing. If they do, the manuscript is not submission-ready,
regardless of how well it is written.

---

## 8. No conjecture after it is proved

When the paper's last conjecture becomes a theorem:

- remove the `conjecture` environment and its status row;
- change the title if it advertises a conjecture;
- remove "conjectural" from the abstract, contributions, discussion and
  conclusion;
- keep the proof label honest: hand, computer-assisted, or machine-checked.

Do not keep a "Conjecture" heading because the paragraph is convenient. The
heading is a status claim.

---

## 9. Citations

The iron rule: **every citation is verified against the DOI, Crossref, or the
publisher record; zero fabricated citations.** Verification is a separate pass
before submission.

Additional rules that belong to the writing layer:

- **A citation supports the clause it is attached to.** If it supports a weaker
  claim, weaken the sentence.
- **No unpublished self-citation.** The author's own work may be cited only
  after journal or book publication. Not "companion preprint", not "in
  preparation", not a repository URL. If the result is needed, present it in the
  paper or remove the claim.
- **Disclose companion submissions in the cover letter**, not in the
  bibliography.
- **Do not cite to signal membership in a literature.** It is visible, and it
  weakens the gap argument.

---

## 10. Disclosure

- AI-use disclosure must match what actually happened: which tool, which task,
  what a human checked. Describing generated text as "language editing" is a
  false statement.
- Funding, conflicts, ethics approval and data availability are stated even
  when the answer is "none".
- If a figure was generated or substantially edited by a tool, say so in the
  caption or the declarations, per the venue's policy.

---

## 11. The claim audit

Run this on the finished draft, before the structural review.

1. Highlight every sentence that asserts something about the world, the data,
   or the mathematics. Ignore navigation and definitions.
2. For each, write the label in the margin.
3. For each, write the location of the support: theorem number, table cell,
   figure panel, or citation.
4. Any claim with no support location is either a definition, a speculation, or
   a defect. Classify it.
5. Any claim whose label is stronger than its support is a defect.
6. Compare the five surfaces (abstract, contribution list, results heading,
   discussion ¶1, conclusion). The weakest label wins; propagate it.

The output of the audit is a table, not a feeling:

| Claim | Where stated | Support | Label | Verdict |
|---|---|---|---|---|
| Point masses deviate by at most (4.7) | Abs., Thm 4.2, Concl. | Theorem 4.2 | `PROVED` | OK |
| The method is faster than the sinc route | Discussion ¶2 | None | — | **Delete or measure** |
| The bound is sharp | Abstract | §6.4, example | `NUMERICAL` | **Downgrade to "appears sharp numerically"** |

---

## 12. Worked rewrites

**Overclaim.**

> We prove that the estimator is optimal.

If the proof covers a special case:

> We prove that the estimator is optimal within the class (A1)–(A3); §6 shows
> that the argument does not extend beyond (A2), and whether the estimator is
> optimal there is open.

**Unsupported novelty.**

> This is the first method to handle dependent data.

> We are not aware of a method that handles dependent data without a mixing
> assumption; the closest are [X] and [Y], which require [assumption].

**Simulation reported as proof.**

> The algorithm converges for all inputs.

> The algorithm converged on all 10⁴ randomly generated instances; we have no
> proof of convergence, and §7 states the open case.

**Hedge collapse.**

> The results may potentially suggest a possible association.

> The results indicate an association (estimate, CI); they do not identify a
> mechanism.
