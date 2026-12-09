/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl fourth term: from the pointwise core to an outer-probability comparison

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `GineNicklOscillationMonotone.lean`,
`GineNicklFourthTermNestedCell.lean`, `GineNicklFirstTermOuterProb.lean`,
`GineNicklThirdTermOuterProb.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). The term-4 counterpart of
`outerProb_thirdTerm_le`: lifts `gineNickl_fourthTerm_pointwise_le`'s deterministic pointwise
inequality (the core behind eq. `(3.211)`) to a genuine outer-probability comparison, via
`outerProb_mono`. With this, all four terms of Giné–Nickl's stopping-time decomposition have both
a deterministic pointwise core *and* an outer-probability lift — the uniform shape every one of
them needs before the remaining (much larger) step, composing with the maximal-tail bound over the
`Ñ_k`-indexed family at each level, is attempted. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTimeConstruction
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory

/-- **Fourth term, lifted to outer probability.** Given `gineNickl_fourthTerm_pointwise_le`'s
pointwise hypothesis held at every `ω` (the consecutive-link deviation bound), the exceedance
outer-probability of the increment term `|a k - a (k-1)|·I{k≤τ}` above any threshold `t` is
dominated by that of the previous-level threshold term `alpha (k-1)·I{k≤τ}`, with
`τ(ω) := stoppingTimeUpTo (fun l => ell l ω) alpha j r` the genuine, `ω`-dependent stopping time. -/
theorem outerProb_fourthTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r) (t : ℝ)
    (hosc : ∀ ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω) :
    outerProb μ {ω | t < |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)}
      ≤ outerProb μ {ω | t < alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)} := by
  apply outerProb_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  exact gineNickl_fourthTerm_pointwise_le (fun l => a l ω) (fun l => ell l ω) alpha
    hjk hkr (hosc ω)

end SteinGate
