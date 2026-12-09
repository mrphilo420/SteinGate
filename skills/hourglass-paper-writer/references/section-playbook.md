# Section playbook

Move sequences, sentence frames and failure modes for each part of the
hourglass. The frames are scaffolds, not templates: a frame that is true of any
paper is not yet a sentence.

---

## Title

**Job.** Let a reader predict the finding, and let a search engine find the
paper.

**Move sequence.**

1. Name the object (system, population, theorem class, dataset).
2. Name the operation or the finding.
3. Add the qualifier that limits the claim: the regime, the method, the setting.

**Frames.**

- *[Object] under [condition]: [finding or method].*
- *[Operation] of [object] yields [result].*
- *[Phenomenon] in [setting]: [mechanism or bound].*

**Pass tests.**

- Cover the abstract and the title still tells you what was found.
- The three words a reader would search for are present.
- No word in the title is unsupported by the abstract.

**Failure modes.**

- *Empty frame*: "A Study of X", "Towards a Better Understanding of Y". The
  title names a topic, not a result.
- *Overclaim*: "Novel", "first", "complete", "optimal", "universal", "exact"
  when the body proves a special case. These words are claims, not decoration.
- *Vague colon*: everything after the colon is aspirational ("…: Insights and
  Implications").
- *Question title*: acceptable in some venues, but it postpones the finding and
  reads as a proposal rather than a result. Prefer the answer.

**Verb-led titles.** Some journals and fields encourage a declarative sentence
("Fixed boundary spins move the zeros of two-row Ising cylinders"). Many
journals prefer a noun phrase. The invariant is not the grammar; it is that the
title states the object *and* the finding. Check the venue, do not generalise.

---

## Abstract

**Job.** The whole hourglass in one paragraph, within the venue's word range (a
common default is 150–300 words), with the same claim labels as the body.

**Move sequence (one or two sentences each).**

1. **Context** — the field state, specific enough to be citable.
2. **Gap** — what is not known, not possible, or not proved.
3. **Objective** — what this paper asks, stated as questions or as one aim.
4. **Approach** — the design, dataset, or formal setting, in one sentence.
5. **Results** — the principal numbers or theorems, with uncertainty and scope.
6. **Implication** — what changes, bounded by the evidence.

**Frames.**

- *We ask (i) …, (ii) …, and (iii) …*
- *Using [design] on [data], we find [effect] ([CI]), n = [n].*
- *We prove that, under [hypotheses], [statement].*
- *This settles [question] in [regime]; [regime] remains open.*

**Pass tests.**

- Every number in the abstract also appears in the body, with the same value.
- Every status label matches the body. If the body says `CONDITIONAL`, the
  abstract does not say "we prove".
- A reader who stops after the abstract can state the claim and its limits.
- Word count is inside the venue's range.

**Failure modes.**

- *Abstract drift*: written early, never revised after the results changed.
- *Methods abstract*: three sentences of procedure, one of result.
- *Hedge collapse*: "may suggest a potential role" for a measured effect.
- *Citation stuffing*: citations in an abstract, which most venues disallow.
- *Undefined abbreviation*: an acronym that first appears here.

---

## Keywords

The venue's number of terms, commonly five to seven, and terms a searcher would
actually use, drawn from the title and the methods. Not a restatement of the
title. Include the method and the object; do not include words no one searches
for ("novel", "framework", "analysis").

---

## Introduction

**Job.** Walk the reader from L0 to L3 and hand off a question they now want
answered.

**Move sequence.**

| ¶ | Level | Content | Ends with |
|---|---|---|---|
| 1 | L0 | What the field agrees on, with primary citations | why it matters |
| 2 | L1 | The subfield's current capability | what it cannot yet do |
| 3 | L2 | The specific gap, stated precisely | why existing work does not close it |
| 4 | L3 | This paper's questions, numbered | the waist preview |
| 5 | L3 | Contributions, mapped to the questions | a one-paragraph roadmap |

The roadmap is expected in mathematics and in long papers; it is optional and
sometimes discouraged in short empirical papers. Ask the venue.

**Frames.**

- *[Field] has established [consensus] ([cites]). What remains open is [gap].*
- *Existing approaches either [limitation A] or [limitation B]; neither yields
  [what the question needs].*
- *We therefore ask: (i) …? (ii) …? (iii) …?*
- *Our contributions are: (1) …; (2) …; (3) ….*

**Pass tests.**

- Each paragraph is one notch narrower than the one before it.
- The numbered questions appear verbatim again in the Conclusion.
- Every contribution maps to a section that delivers it.
- The last sentence of the Introduction could not open a different paper.

**Failure modes.**

- *Funnel leak*: after stating the questions, the text returns to "the broader
  importance of X". This is the most common structural break in otherwise good
  papers.
- *Reverse paragraph*: evidence first, claim last. The reader spends the
  paragraph not knowing what it is for.
- *Gap by assertion*: "no study has examined X" without a search scope and a
  date. Either qualify it ("to our knowledge, as of [date], no study in
  [population] has …") or remove it.
- *Contribution inflation*: four contributions, three of which are the same
  theorem restated.
- *Missing waist preview*: the Introduction ends on the gap, not on the move
  that closes it.

---

## Related work

**Job.** Build the gap. This is an argument, not an annotated bibliography.

**Move sequence.**

1. Group prior work by *approach*, not by author or year.
2. For each group: what it achieves, and what it structurally cannot.
3. End with the sentence that states what remains open — the same gap the
   Introduction named.

**Frames.**

- *One line of work [approach] yields [strength] but assumes [restriction].*
- *A second line [approach] removes [restriction] at the cost of [weakness].*
- *Neither handles [the regime this paper addresses].*

**Pass tests.**

- Removing any single citation weakens the gap argument. If it does not, the
  citation is decoration.
- The section ends closer to this paper's question than it began.
- No paragraph is a list of "Author et al. did X. Author et al. did Y."

**Failure modes.**

- *Citation parade*: one sentence per paper, no synthesis.
- *Straw man*: prior work summarised at its weakest.
- *Moving target*: related work is written before the method and never revisited
  after the contribution changes.

**Placement.** A separate Related Work section suits empirical and computational
papers. Mathematics usually folds it into the Introduction. Do not do both: a
two-page Introduction followed by a two-page Related Work that repeats it is a
structural defect.

---

## Methods / Preliminaries / Study design

**Job.** Hold the waist. Give the reader everything needed to judge and repeat
the work, and nothing that belongs to the argument.

**Move sequence.**

1. Setting: objects, data, assumptions, notation.
2. Procedure: what was done, in reproducible detail.
3. Justification: why this procedure rather than the obvious alternative.
4. Limitations of the procedure itself (not of the conclusions).

**Frames.**

- *We model [object] as [formal setting] under assumptions (A1)–(A3).*
- *We chose [method] over [alternative] because [reason tied to the question].*
- *This design cannot distinguish [X] from [Y]; we return to this in §6.*

**Pass tests.**

- Numbered objectives and numbered subsections correspond.
- Every symbol is defined before it is used, or in a notation table.
- Every assumption is stated once, numbered, and reused verbatim.
- A competent reader in the field could repeat the procedure from this section
  alone.

**Failure modes.**

- *Justification omitted*: the method is described but never defended.
- *Methods creep*: new procedure appears in Results ("we then re-ran …").
- *Hidden assumption*: a hypothesis appears for the first time inside a proof.
- *Notation drift*: the same object gets two symbols, or one symbol two objects.

---

## Results / Proofs / Findings

**Job.** Answer the questions, in the order they were asked, without
interpreting them.

**Move sequence, per paragraph.**

1. State the finding.
2. Give the number, theorem, or figure that supports it.
3. State the caveat or boundary that limits it.

**Frames.**

- *[Outcome] increases with [predictor] (Fig. 2): [estimate] ([CI]), n = [n].*
- *Theorem 4.2 gives [statement] under (A1)–(A3).*
- *The effect is absent for [subgroup]; we do not have power to distinguish
  [X] from [Y] there.*

**Pass tests.**

- Subsections follow the numbered questions.
- Each paragraph contains exactly one finding.
- Interpretation words ("because", "this suggests", "consistent with a
  mechanism") appear only where the design licenses them.
- Every table and figure is referenced in the order it appears.
- Negative and unexpected results are stated, not buried.

**Failure modes.**

- *Table narration*: prose that reads out every cell. Put the table in the
  paper and state the pattern it shows.
- *Results that explain*: causal language smuggled into a descriptive section.
- *Significance as finding*: "p < 0.05" reported without an effect size.
- *Orphan result*: a result that answers no stated question.
- *Figure orphan*: a figure never referenced, or referenced after the reader
  needed it.

**Mathematics and formalization.** State theorems before proving them, keep
hypotheses in the theorem statement rather than in the proof, and put the
verification status next to the statement rather than in a closing remark. If
the proof-assistant coverage is partial, say which clause is machine-checked and
which is not; "formally verified" is not a section-level label.

The proof itself is an argument, not a citation of the verification. A proof that
lists declaration names has changed the subject from mathematics to bookkeeping;
put the declarations in one footnote at the end of the proof and keep the
artifact record in an appendix. Give the closed forms in a table early enough
that a reader can see what the paper solves. The full convention is in
[`../../steingate-paper-drafter/references/formal-verification-presentation.md`](../../steingate-paper-drafter/references/formal-verification-presentation.md).

---

## Discussion

**Job.** Widen from the specific findings to their bounded meaning. The funnel
reverses here, and only here.

**Move sequence.**

| ¶ | Move | Ends with |
|---|---|---|
| 1 | Answer each question with its headline number or theorem | the strongest claim the data supports |
| 2 | Explain the mechanism, and compare with prior work | where this agrees and where it does not |
| 3 | Limitations: design, measurement, generalisability, analysis choices | the direction of the likely bias |
| 4 | Implications for theory and practice | what would falsify the claim |
| 5 | (Optional) Next questions that this work makes tractable | a specific, feasible next step |

**Frames.**

- *The data answer (i) with [estimate]; (ii) remains unresolved because …*
- *This is consistent with [mechanism], but the design cannot separate it from
  [alternative].*
- *The main limitation is [X], which would bias [estimate] [up/down] if [Y].*
- *If [prediction] fails to hold in [setting], the interpretation in ¶2 does not
  survive.*

**Pass tests.**

- Every widening sentence names the result that licenses it.
- The limitation paragraph states a *direction* of bias, not just a list.
- No new data, no new theorem, no new number that is absent from Results.
- The verb strength matches the evidence ladder.

**Failure modes.**

- *Results re-run*: the numbers are repeated instead of interpreted.
- *Unlicensed widening*: "these findings have important implications for
  policy" with no path from estimate to policy.
- *Limitations theatre*: "the sample was small" without saying what that does
  to the conclusion.
- *New result in Discussion*: an analysis that appears only here.
- *Salami hedge*: "may potentially suggest that" for a direct measurement.

---

## Conclusion

**Job.** Close the loop. Nothing new.

**Move sequence.**

1. Restate each question and its answer, in the same order and with the same
   labels.
2. One sentence on why the answer matters.
3. One sentence on the next step, if the venue expects it.

**Pass tests.**

- Count, order and labels match the Introduction exactly.
- The word count is often about 5% of the paper; follow the venue.
- Removing the Conclusion loses no information that appears elsewhere.

**Failure modes.**

- *New-claim conclusion*: a claim, number, or citation that appears only here.
- *Summary dump*: a paragraph that repeats the abstract.
- *Orphan question*: a question from the Introduction that is quietly dropped.
- *Overreach*: the conclusion claims the field-level implication that the
  Discussion carefully hedged.

---

## Acknowledgments and declarations

**Job.** State what happened, specifically.

- **Acknowledgments**: name people and say what they did. "We thank A. B. for
  the proof of Lemma 3.2 and C. D. for comments on §4." Not "we thank everyone
  who helped".
- **Funding**: grant numbers and agencies, or an explicit "none".
- **Conflict of interest**: an explicit statement either way.
- **Author contributions**: CRediT roles if the venue uses them.
- **Ethics**: approval body and protocol number, or a statement that approval
  was not required.
- **Data and code availability**: a repository with a persistent identifier, or
  a stated reason why the data cannot be shared.
- **AI-use disclosure**: what tool, for what task, and what was checked by a
  human. This must match the actual process. Do not describe AI-assisted
  rewriting as "language editing" if the tool generated text.

---

## References

**Job.** Support specific claims, precisely.

**Rules.**

1. A citation sits at the end of the clause it supports, not at the end of the
   paragraph. A citation at the end of a five-sentence paragraph claims all five.
2. The cited work must actually support the sentence. If it supports a weaker
   version, weaken the sentence.
3. Primary sources for specific claims; reviews for consensus and for
   orientation.
4. Every entry needs a DOI or another persistent identifier. No DOI from
   memory.
5. Never cite unpublished self-work. If the result is needed, present it in the
   paper or remove the claim.
6. Match the venue's style exactly; the journal's class or reference-style file
   governs.

**Failure modes.**

- *Citation laundering*: a real paper cited for a claim it does not make.
- *Ghost citation*: a citation that resolves but whose metadata is wrong.
- *Orphan entry*: a bibliography item never cited, or a citation with no entry.
- *Secondary citation*: citing a review for a primary result without checking
  the primary source.

---

## Worked rewrite — Introduction opening

**Before.**

> In recent years, there has been growing interest in lattice local central
> limit theorems. Many authors have studied this problem. However, existing
> methods have various limitations. In this paper, we propose a new approach
> that is more general and more robust than previous work.

Four sentences, zero information. Every sentence is true of hundreds of papers,
and "more general and more robust" is unfalsifiable.

**After.**

> The pointwise lattice local central limit theorem bounds the deviation of an
> integer-supported measure's point masses from a matching Gaussian density
> ([Esseen 1945]; [Petrov 1975]).

> The classical route passes through a Berry–Esseen smoothing inequality and a
> sinc-kernel argument that recovers point masses from the distribution
> function's jumps.

> That route requires relating the distribution function to the characteristic
> function, which is the step that obstructs composition with defect-based
> arguments.

> We ask whether the point masses can be bounded directly, by inverting the
> characteristic function on a single period and controlling the Gaussian tail
> outside the inversion band.

The second version narrows at every paragraph (L0 → L1 → L2 → L3) and contains
claims a reader can check and disagree with. That is the test. Compressing those
four paragraphs into one would violate Gate 1's one-level-per-paragraph rule,
even though every individual sentence is fine.

---

## Worked rewrite — Discussion opening

**Before.**

> In this paper, we have studied the lattice local CLT. We proposed a new
> method and obtained some results. These results are very important and have
> broad implications for probability theory.

**After.**

> The bound in Theorem 4.2 answers question (i): for any integer-supported
> measure satisfying the cubic characteristic-function hypothesis, the point
> mass at $m$ deviates from the Gaussian density by at most the explicit
> expression in (4.7). It does not answer question (ii): the cubic hypothesis is
> assumed, not derived, so no rate follows for a growing parameter. The
> contribution is therefore a wrapper, not a rate theorem, and the two
> downstream arguments in §6.2 are the only routes to a rate that this note
> makes available.

The second version answers the stated questions in order, states what is *not*
answered, and forbids the reader from inferring a rate. Widening without a
licence is the failure this rewrite removes.
