# Diagnostics

How to find out what is actually wrong with a manuscript, in an order that does
not waste the author's time. The rule that governs everything here: **do not
edit sentences in a section whose job is wrong.** Rewriting prose in a
misplaced section produces a well-written mistake.

---

## 1. Reverse outline

The reverse outline is the only structural diagnostic that reliably finds
problems the author cannot see, because it removes the prose that hides them.

**Procedure.**

1. Number every paragraph in the manuscript, including the abstract.
2. For each paragraph, write one line:

   ```
   ¶12 | L2 | claim: existing methods require a mixing assumption
             | answers: —            | supports: gap for Q1
             | evidence: cites [3],[7] | sentences: 5
   ```

3. Fill the `level` column from L0 to L6 (see `SKILL.md` §Gate 1).
4. Read the `claim` column alone, top to bottom. It should read as a coherent
   argument with no missing steps. If it does not, the prose is not the problem.
5. Read the `level` column alone. It should be monotone down, flat, monotone up.
6. Read the `answers` column. It should cover every numbered question exactly
   once.
7. Read the `evidence` column. Every row with a claim needs a support location.

**What the outline exposes.**

- A paragraph whose claim duplicates the previous paragraph's claim.
- A paragraph with no claim (usually background or throat-clearing).
- A paragraph that answers a question never asked.
- A level sequence like L2, L3, L1, L2 — the funnel leak.
- A long run of L6 paragraphs in the Discussion that never touch L5.

Do the outline before reading for style. Style findings made before the outline
are usually symptoms of structural problems and will be thrown away after the
restructure.

---

## 2. The named defects

Each defect has a test the author can run without you. Cite the name in the
review; it survives into the revision letter.

### D1 — Funnel leak

**Test.** Find the numbered questions in the Introduction. Does any later
sentence in the Introduction widen back to field-level context?

**Why it matters.** The reader has been told what the paper answers and is then
asked to care about the field again. The question loses its edge.

**Fix.** Move the widening sentence before the gap paragraph, or delete it. The
Introduction ends on the question, not on the field.

### D2 — Diffuse waist

**Test.** Write the waist sentence without looking at the paper:

> We *[operation]* *[object]* under *[conditions]* to establish *[result]*.

**Why it matters.** If you cannot, the paper has a topic rather than a
contribution, and every section will be slightly off because none of them knows
what it is narrowing to.

**Fix.** Write the waist sentence first, then re-derive the section order from
it. Sections that do not serve it are either cut or moved to an appendix.

### D3 — Methods creep

**Test.** Does the Results section contain a procedure that is not described in
Methods ("we then re-ran", "we additionally controlled for")?

**Why it matters.** The reader cannot judge a result whose procedure appears
after the result, and reviewers read it as post hoc.

**Fix.** Move the procedure to Methods, or mark it explicitly as a follow-up
analysis in a clearly labelled subsection.

### D4 — Results re-run

**Test.** Read the first Discussion paragraph. Does it re-list results rather
than interpret them? One headline number per question is expected. A second pass
over the same numbers, or a number that is not the answer to a stated question,
is the defect.

**Why it matters.** The Discussion's job is interpretation. A paragraph that
recounts the Results spends the paper's widest section on its narrowest content.

**Fix.** Keep one headline number per question, attach an interpretation to it,
and spend the rest of the paragraph on mechanism, comparison and limitation.

### D5 — Unlicensed widening

**Test.** For each implication sentence in the Discussion, name the result that
licenses it. No name → unlicensed.

**Why it matters.** This is where papers overreach, and it is the defect
reviewers punish most.

**Fix.** Either attach the result ("Theorem 4.2 licenses this for [regime]") or
downgrade the verb to `suggests` and add the boundary.

### D6 — Orphan objective

**Test.** List the numbered questions. For each, find the section that answers
it.

**Why it matters.** An unanswered question is a broken promise; the reader
finishes the paper unsure whether the work is incomplete or the Introduction was
inflated.

**Fix.** Answer it, label it `OPEN` with the missing statement, or remove it
from the Introduction. Do not leave it silently unaddressed.

### D7 — Orphan result

**Test.** For each Results subsection, name the question it answers.

**Why it matters.** An orphan result is either a contribution the Introduction
failed to advertise, or an analysis that does not belong in this paper.

**Fix.** Add the objective, move the result to an appendix, or cut it.

### D8 — New-claim conclusion

**Test.** Does the Conclusion contain a claim, number, citation, or theorem that
appears nowhere earlier?

**Why it matters.** The Conclusion is the most-read section after the abstract.
A new claim there bypasses review of its evidence.

**Fix.** Move the claim to Results (with support) or delete it.

### D9 — Abstract drift

**Test.** Compare every number, qualifier and verb in the abstract with the body.

**Why it matters.** The abstract is written early and revised late, if at all.
Drift is the most common integrity defect in a revised manuscript.

**Fix.** Rewrite the abstract last, from the finished Results and Conclusion.

### D10 — Title overclaim

**Test.** Does the title contain a word the abstract cannot support: novel,
first, complete, optimal, universal, exact, always?

**Why it matters.** The title is the claim most people will read and cite.

**Fix.** Replace the word with the scope. "Optimal" becomes "optimal under
(A1)–(A3)" or "sharp for [class]".

### D11 — Citation laundering

**Test.** Open the cited work. Does it support the sentence it is attached to?

**Why it matters.** It is the most common form of accidental fabrication, and it
survives copy-editing.

**Fix.** Weaken the sentence, find the correct source, or remove the citation
and the claim.

### D12 — Hedge mismatch

**Test.** Put the claim's verb and its evidence label side by side.

**Why it matters.** `proves` with `NUMERICAL` support, or `may suggest` with a
direct measurement, both mislead in opposite directions.

**Fix.** Move the verb along the ladder in `claim-and-evidence.md` §2.

### D13 — Reverse paragraph

**Test.** Read only the last sentence of each paragraph. Does it state the
paragraph's point?

**Why it matters.** The reader spends the paragraph not knowing what the
evidence is for. This is what the old "topic sentence at the end" advice
produces.

**Fix.** Swap the first and last sentences, then repair the connective tissue.

### D14 — Table narration

**Test.** Does the prose read out cells ("the first row shows … the second row
shows …")?

**Why it matters.** The table already does that. Prose should state the pattern
the table reveals.

**Fix.** Replace the narration with one sentence naming the pattern and one
naming the exception.

---

### D15 — Declaration-list proof

**Test.** Does the proof contain an argument a reader can follow on the page, or
does it consist of declaration names, cross-references and a statement that the
verification covers the result?

**Why it matters.** The reader cannot open the artifacts from the page, so the
proof has been transferred to a file outside the paper. It reads as an appeal to
authority, and it hides exactly which step the development does not cover. In a
statistics or applied-probability venue it also reads as a missing proof.

**Fix.** Write the argument: the substitution, the inequality, the summation by
parts, the limiting step. Move the declarations into a single footnote at the end
of the proof. Keep the complete list in the artifact appendix, where a reader who
wants it can find it.

---

## 3. The rubric

Score each criterion 0, 1 or 2. Use the anchors, not impressions. The total is
less important than the pattern of zeros.

| Criterion | 0 | 1 | 2 |
|---|---|---|---|
| **Shape** | level trace non-monotone, or no identifiable waist | monotone but with one jump > 1 level | monotone L0→L3→L5→L6, no jumps |
| **Waist** | no waist sentence | waist sentence exists but needs hedging to be true | one clean sentence, no citations |
| **Closure** | orphan objectives or results | answers exist but order or labels differ | count, order and labels all match |
| **Calibration** | verb stronger than evidence somewhere | one inconsistent surface | all five surfaces agree |
| **Evidence trace** | claims with no support location | support exists but is indirect or misplaced | every claim traces to theorem, table, figure or citation |
| **Section hygiene** | methods creep, results re-run, or new-claim conclusion | one minor violation | none |
| **Abstract fidelity** | numbers or labels disagree with body | wording differs but values agree | abstract is a faithful compression |
| **Citation integrity** | any unverified DOI or laundered citation | all verified, one weak attribution | all verified and precisely attached |

**Bands.**

- 14–16: structurally sound. Remaining work is prose and production.
- 10–13: structurally ready for a targeted revision. Correctness, citation
  integrity and venue fit are not assessed by this rubric.
- 6–9: the paper needs a restructure before line editing is worth doing.
- 0–5: the contribution is not yet identifiable. Return to `outline` mode.

Report the zeros first. A 15/16 with a zero on citation integrity is not a good
paper; it is a retraction waiting to happen.

---

## 4. Fix order

Structural fixes are cheap while the draft is fluid and expensive after the
prose is polished. Always order findings:

1. **Shape and waist.** Section order, missing sections, orphan objectives.
2. **Claims and evidence.** Labels, scope, unsupported sentences, citation
   attribution.
3. **Section-level moves.** Paragraph order within a section, missing
   limitation paragraph, missing justification.
4. **Paragraph and sentence.** Topic sentences, length, transitions.
5. **Production.** Compilation, figures, references, declarations.

A review that leads with comma splices in a paper with an unlicensed Discussion
has misjudged its own priorities.

---

## 5. What structural review cannot tell you

State these limits when you report, so the author knows what has *not* been
checked:

- Whether the mathematics is correct. That is a technical review and, for formal
  proofs, a proof-assistant audit.
- Whether the statistics are appropriate for the design. Structural review can
  see a missing interval; it cannot see a wrong model.
- Whether the experiments are reproducible. It can see a missing seed; it cannot
  re-run the pipeline.
- Whether the literature is complete. It can see a gap argument with no
  citations; it cannot know what the author failed to find.
- Whether the venue will accept it. Fit, novelty and scope are editorial
  judgements.

Say "not checked" rather than implying coverage. A review that claims to have
verified correctness it did not verify is the same defect as a paper that claims
`PROVED` without the audit.

---

## 6. Writing the finding

A finding has four parts and no adjectives:

1. **Location** — section, paragraph, sentence.
2. **Defect name** — from §2.
3. **Why it matters** — one sentence, tied to the reader.
4. **Concrete fix** — an action, optionally a rewritten sentence.

> **§5.2 ¶2 — Unlicensed widening (D5).** The paragraph claims the method
> "applies to any dependent data", but Theorem 5.4 assumes α-mixing with a
> stated rate. A reader who tests the claim on a non-mixing process will find it
> false. Fix: restrict to the α-mixing class, or state the general case as
> `OPEN` with the missing step named.

That is a finding. "The discussion could be stronger" is not.
