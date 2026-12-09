/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl third term: from the pointwise core to an outer-probability comparison

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `GineNicklOscillationMonotone.lean`,
`GineNicklThirdTermNestedCell.lean`, `GineNicklFirstTermOuterProb.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). The term-3 counterpart of `outerProb_firstTerm_le`: lifts
`gineNickl_thirdTerm_pointwise_le`'s deterministic pointwise inequality (the core behind eq.
`(3.209)`) to a genuine outer-probability comparison, via `outerProb_mono`. The oscillation
sequence `ell` and the chain values `a` are now genuinely `ω`-dependent (functions `Ω → ℝ` at each
level), while the threshold sequence `alpha : ℕ → ℝ` stays deterministic (matching the source's
own `α_{n,k}`, a fixed truncation schedule, not a random quantity) — so the stopping time itself,
`stoppingTimeUpTo (fun l => ell l ω) alpha j r`, is genuinely random, built pointwise in `ω` from
the genuine `stoppingTimeUpTo` construction. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTimeConstruction
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory

/-- **Third term, lifted to outer probability.** Given `gineNickl_thirdTerm_pointwise_le`'s
pointwise hypotheses held at every `ω` (the same-cell oscillation bound and the nesting-induced
monotonicity fact), the exceedance outer-probability of the deviation term
`|f - a k|·I{τ=k}` above any threshold `t` is dominated by that of the previous-level
threshold term `alpha (k-1)·I{τ=k}` — the deterministic pointwise domination transfers to the two
random quantities' tail outer-probabilities via `outerProb_mono`, with `τ(ω) :=
stoppingTimeUpTo (fun l => ell l ω) alpha j r` the genuine, `ω`-dependent stopping time. -/
theorem outerProb_thirdTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (t : ℝ) (hosc : ∀ ω, |f ω - a k ω| ≤ ell k ω) (hmono : ∀ ω, ell k ω ≤ ell (k - 1) ω) :
    outerProb μ {ω | t < |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)}
      ≤ outerProb μ {ω | t < alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)} := by
  apply outerProb_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  exact gineNickl_thirdTerm_pointwise_le (f ω) (fun l => a l ω) (fun l => ell l ω) alpha
    hjk hkr (hosc ω) (hmono ω)

end SteinGate
