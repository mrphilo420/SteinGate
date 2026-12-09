/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl third term, instantiated against the genuine nested-cell construction

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `GineNicklOscillationMonotone.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). The capstone composition of today's thread: instantiates
`gineNickl_thirdTerm_pointwise_le`'s `ell` parameter as the genuine `nestedCellOscillation`
(the metric diameter of the level-`k` nested cell, `GineNicklOscillationMonotone.lean`) and
discharges its `hmono` hypothesis via `nestedCellOscillation_le_of_lt` — so the third term's
pointwise core now holds against the *actual* nested bracket-cell construction, with no bare
monotonicity assumption left. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTimeConstruction
import SteinGate.GineNickl.GineNicklOscillationMonotone

namespace SteinGate

/-- **Third term's pointwise core, instantiated against the genuine nested-cell construction.**
Same conclusion as `gineNickl_thirdTerm_pointwise_le`, but with `ell` replaced throughout by the
actual `nestedCellOscillation T j s` (the metric diameter of the level-`k` nested bracket cell)
and the stopping time built on it — so the only hypotheses left are the same-cell deviation bound
`hosc` (deviation within a cell is bounded by the cell's own diameter — the definitional content
of `ell` being a diameter) and metric boundedness of the level-`(k-1)` cell (`hbdd`, automatic for
a genuine finite-L²-diameter bracket). The nesting-monotonicity hypothesis `gineNickl_thirdTerm_pointwise_le`
needed as a bare assumption is gone, discharged by `nestedCellOscillation_le_of_lt`. -/
theorem gineNickl_thirdTerm_pointwise_le_of_nestedCell
    {α ι : Type*} [PseudoMetricSpace α] (T : ℕ → ι → Set α) (s : ℕ → ι)
    (f : ℝ) (a alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hosc : |f - a k| ≤ nestedCellOscillation T j s k)
    (hbdd : Bornology.IsBounded (nestedCell T j s (k - 1))) :
    |f - a k| *
        (if stoppingTimeUpTo (nestedCellOscillation T j s) alpha j r = k then (1 : ℝ) else 0)
      ≤ alpha (k - 1) *
        (if stoppingTimeUpTo (nestedCellOscillation T j s) alpha j r = k then (1 : ℝ) else 0) :=
  gineNickl_thirdTerm_pointwise_le f a (nestedCellOscillation T j s) alpha hjk hkr hosc
    (nestedCellOscillation_le_of_lt T j s hjk hbdd)

end SteinGate
