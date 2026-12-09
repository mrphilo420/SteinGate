/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl fourth term, instantiated against the genuine nested-cell construction

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `GineNicklOscillationMonotone.lean`,
`GineNicklThirdTermNestedCell.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). The fourth-term counterpart
of `gineNickl_thirdTerm_pointwise_le_of_nestedCell`: instantiates `gineNickl_fourthTerm_pointwise_le`'s
`ell` parameter as the genuine `nestedCellOscillation`, and discharges its consecutive-link
deviation hypothesis (`hosc`, `|a k - a (k-1)| ≤ ell (k-1)`) via `abs_sub_le_nestedCellOscillation`
— both `a k` and `a (k-1)` (standing for `π_k f`, `π_{k-1} f`) lie in the level-`(k-1)` nested
cell (`a k` by nestedness, `a (k-1)` by definition of the level-`(k-1)` projection), so their
deviation is bounded by that cell's own diameter. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTimeConstruction
import SteinGate.GineNickl.GineNicklOscillationMonotone

namespace SteinGate

/-- **Fourth term's pointwise core, instantiated against the genuine nested-cell construction.**
Same conclusion as `gineNickl_fourthTerm_pointwise_le`, but with `ell` replaced by
`nestedCellOscillation T j s` and the consecutive-link deviation bound discharged from both
projections lying in the level-`(k-1)` cell (`ha_k`, `ha_k1`), rather than assumed directly. -/
theorem gineNickl_fourthTerm_pointwise_le_of_nestedCell
    {ι : Type*} (T : ℕ → ι → Set ℝ) (s : ℕ → ι)
    (a alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hbdd : Bornology.IsBounded (nestedCell T j s (k - 1)))
    (ha_k : a k ∈ nestedCell T j s (k - 1)) (ha_k1 : a (k - 1) ∈ nestedCell T j s (k - 1)) :
    |a k - a (k - 1)| *
        (if k ≤ stoppingTimeUpTo (nestedCellOscillation T j s) alpha j r then (1 : ℝ) else 0)
      ≤ alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (nestedCellOscillation T j s) alpha j r then (1 : ℝ) else 0) :=
  gineNickl_fourthTerm_pointwise_le a (nestedCellOscillation T j s) alpha hjk hkr
    (abs_sub_le_nestedCellOscillation T j s hbdd ha_k ha_k1)

end SteinGate
