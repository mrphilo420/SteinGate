/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M4: Andersen–Dobric (1987) Theorem 5.5's core chaining step

**Main result.** *Formalize the visible, self-contained "chaining" argument at the heart of
N. T. Andersen, V. Dobrić (1987), "The Central Limit Theorem for Stochastic Processes,"
Ann. Probab. 15(1), 164–177, Theorem 5.5's proof (p. 176): if a process `g` is eventually
equicontinuous (in outer probability) at scale `δ` with respect to a totally-bounded
pseudometric `ρ`, and its values at a finite `δ`-net are jointly controlled (e.g. by a
finite-dimensional CLT), then the sup-process `‖g‖_T` is itself controlled in outer
probability — the key step Ossiander (1987) cites this theorem for (M4's piece (c)).*

**Provenance.** The full Theorem 5.5 is genuinely the source cited by Ossiander (confirmed by
locating and reading the actual 1987 paper this session, correcting an earlier session's
mislocation of a *different*, follow-up paper by the same authors). Its full proof, however,
also invokes: Theorem 3.6 and Proposition 3.2 of a *third* paper (N. T. Andersen (1985), "The
central limit theorem for non-separable valued functions," Z. Wahrsch. 70, 445–455) for the
equivalence between (5.5.1) and (5.5.2); this paper's own Theorem 2.12 for the equivalence
between (5.5.2), (5.5.3), (5.5.4); and this paper's own Theorem 5.3 for the final corollaries
(5.5.5)–(5.5.6). None of those three supporting results is available this session. **What is
formalized here is exactly the one self-contained computational step visible on p. 176** — the
chaining/union-bound argument itself, which does not depend on any of those three external
results. It is the substantive content that shows "(5.5.4) [equicontinuity] ⟹ eventually
bounded," the load-bearing implication in the direction M4 actually needs.

**Scope, honestly stated.** This is a genuine, useful, standalone lemma, but it is **not** the
full Theorem 5.5 — obtaining the actual weak-convergence conclusion `f ∈ CLT(B(T), ‖·‖_T)`
(Ossiander's target) from this chaining step still needs the missing supporting equivalences
above, plus the function-level measurable envelope — **now kernel-proved in
`lean/SteinGate/MeasurableEnvelope.lean`** (2026-07-06: `measurableEnvelope`, with
`outerProb_exists_abs_lt_eq_measure_envelope` stated in exactly this file's
`{ω | ∃ s : T, a < |g ω s|}` tail-set shape) — to make the outer-probability bookkeeping
fully rigorous for a genuinely uncountable `T`. This file closes one precise, real piece of
M4's residual (c), not all of it.

**Reference.** N. T. Andersen, V. Dobrić (1987), "The Central Limit Theorem for Stochastic
Processes," *Ann. Probab.* 15(1), 164–177, proof of Theorem 5.5, p. 176.
-/
import Mathlib
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory
open scoped ENNReal

variable {Ω T : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The core chaining step of Andersen–Dobric (1987) Theorem 5.5's proof** (p. 176): if the
process `g` is (a) eventually equicontinuous at scale `δ` in outer probability, and (b) its
values at a finite `δ`-net (from total boundedness of `ρ`) are jointly controlled, then the
sup-process itself is controlled in outer probability. This is the visible "chaining" content
of the proof: `‖g‖_T ≤ w_ρ(g,δ) + max_i|g(t_i)|` via the net, then a union bound. -/
theorem eventualBoundedness_of_equicontinuous_and_net
    (g : Ω → T → ℝ) (ρ : T → T → ℝ) (δ a ε : ℝ) (hε : 0 ≤ ε)
    (k : ℕ) (t : Fin k → T) (hnet : ∀ s : T, ∃ i, ρ s (t i) < δ)
    (hequi : outerProb μ {ω | ∃ s s' : T, ρ s s' < δ ∧ a < |g ω s - g ω s'|}
      ≤ ENNReal.ofReal (ε / 2))
    (hfdd : μ {ω | ∃ i, a < |g ω (t i)|} ≤ ENNReal.ofReal (ε / 2)) :
    outerProb μ {ω | ∃ s : T, 2 * a < |g ω s|} ≤ ENNReal.ofReal ε := by
  have hsub : {ω | ∃ s : T, 2 * a < |g ω s|}
      ⊆ {ω | ∃ s s' : T, ρ s s' < δ ∧ a < |g ω s - g ω s'|} ∪ {ω | ∃ i, a < |g ω (t i)|} := by
    intro ω ⟨s, hs⟩
    obtain ⟨i, hi⟩ := hnet s
    by_cases hcase : a < |g ω (t i)|
    · exact Or.inr ⟨i, hcase⟩
    · push Not at hcase
      left
      refine ⟨s, t i, hi, ?_⟩
      by_contra hcon
      push Not at hcon
      have habs : |g ω s| ≤ |g ω s - g ω (t i)| + |g ω (t i)| := by
        have heq : g ω s = (g ω s - g ω (t i)) + g ω (t i) := by ring
        calc |g ω s| = |(g ω s - g ω (t i)) + g ω (t i)| := by rw [← heq]
          _ ≤ |g ω s - g ω (t i)| + |g ω (t i)| := abs_add_le _ _
      linarith
  calc outerProb μ {ω | ∃ s : T, 2 * a < |g ω s|}
      ≤ outerProb μ ({ω | ∃ s s' : T, ρ s s' < δ ∧ a < |g ω s - g ω s'|}
          ∪ {ω | ∃ i, a < |g ω (t i)|}) := measure_mono hsub
    _ ≤ outerProb μ {ω | ∃ s s' : T, ρ s s' < δ ∧ a < |g ω s - g ω s'|}
          + outerProb μ {ω | ∃ i, a < |g ω (t i)|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hequi hfdd
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

end SteinGate
