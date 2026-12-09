/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Parametrized arc-exclusion generalization of the Rouché-free arc condition

`lean/SteinGate/LeeYangArcCondition.lean` kernel-proves
`arc_condition_of_partition_sum_bound`: under ferromagnetic couplings
`a_e ∈ [0,1]`, if `2^n − Q(1) < (√2)^n` (`n = |V|`, `Q` the Ising partition
polynomial), then every root `ζ` of `Q` satisfies `Re ζ ≤ 0`.

This file proves a genuine **generalization**: instead of excluding only the
right half-circle (`Re ζ > 0`), we exclude the half-plane `Re ζ > t` for any
real threshold `t ≥ −1`, under the analogous hypothesis with `2` replaced by
`2 + 2t` throughout. The original theorem is exactly the special case `t = 0`.

## Proof idea

Identical contradiction structure to the `t = 0` case, with the single
numeric fact `Re ζ > 0 ⟹ ‖1+ζ‖² > 2` replaced by its parametrized version
`Re ζ > t ⟹ ‖1+ζ‖² > 2 + 2t` (an immediate consequence of the *unchanged*
identity `‖1+ζ‖² = 2 + 2·Re ζ`, i.e. `norm_one_add_sq`). The perturbation
bound `‖(1+ζ)^n − Q(ζ)‖ ≤ 2^n − Q(1)` (`perturbation_bound`) does not depend
on `t` at all, so it is reused verbatim.

## Main result

* `norm_one_add_gt_of_re_gt` — parametrized numeric lemma:
  `‖ζ‖ = 1 → Re ζ > t → ‖1+ζ‖² > 2 + 2t`.
* `arc_condition_of_partition_sum_bound_param` — the generalized arc-exclusion
  theorem: for `t ≥ −1`, if `2^n − Q(1) < (√(2+2t))^n`, every root satisfies
  `Re ζ ≤ t`.
* `arc_condition_of_partition_sum_bound_of_param` — sanity check / corollary:
  instantiating at `t = 0` recovers exactly
  `arc_condition_of_partition_sum_bound`.
-/
import Mathlib
import SteinGate.LeeYang.LeeYangArcCondition

namespace SteinGate

open Real

/-- **Parametrized left-half-circle exclusion.** If `‖ζ‖ = 1` and
`Re ζ > t`, then `‖1+ζ‖² > 2 + 2t`. This is the direct generalization of
`norm_one_add_gt_sqrt_two` (which is the case `t = 0`), obtained from the
same identity `‖1+ζ‖² = 2 + 2·Re ζ` (`norm_one_add_sq`). -/
lemma norm_one_add_gt_of_re_gt {ζ : ℂ} (hnorm : ‖ζ‖ = 1) {t : ℝ} (hgt : t < ζ.re) :
    2 + 2 * t < ‖1 + ζ‖ ^ 2 := by
  rw [norm_one_add_sq hnorm]
  linarith

/-- **Parametrized quantitative arc condition — Rouché-free.** *For
ferromagnetic couplings `a_e ∈ [0,1]` and any threshold `t ≥ −1`, if the
partition function at unit fugacity satisfies*
`Q(1) > 2^|V| − (√(2+2t))^|V|`, *then every root of the partition polynomial
satisfies `Re ζ ≤ t`.*

This exactly generalizes `arc_condition_of_partition_sum_bound`, which is the
special case `t = 0` (where `√(2+2·0) = √2`). The excluded region is the
half-plane `Re ζ > t`; taking the supremum `t` for which the hypothesis holds
gives an explicit excluded arc around `ζ = 1` on the unit circle.

Proof: identical contradiction structure to the `t = 0` base case. The circle
theorem pins `‖ζ‖ = 1`; if `Re ζ > t` then `‖(1+ζ)^n‖ > (√(2+2t))^n`
(`norm_one_add_gt_of_re_gt`), while the (t-independent) perturbation bound
gives `‖(1+ζ)^n‖ ≤ 2^n − Q(1) < (√(2+2t))^n` — contradiction. -/
theorem arc_condition_of_partition_sum_bound_param {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (L : List (V × V × ℝ)) (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (t : ℝ) (ht : -1 ≤ t)
    (hbound : ((2 : ℝ) ^ Fintype.card V - (isingZ L : ℝ))
      < (Real.sqrt (2 + 2 * t)) ^ Fintype.card V) :
    ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ t := by
  intro ζ hζ
  set n := Fintype.card V
  have h2t : (0:ℝ) ≤ 2 + 2 * t := by linarith
  -- The circle theorem gives |ζ| = 1
  have habs : ∀ p ∈ L, |p.2.2| ≤ 1 := fun p hp => abs_le.mpr ⟨by linarith [hL0 p hp], hL1 p hp⟩
  have hnorm : ‖ζ‖ = 1 := isingPolynomial_roots_norm L habs hζ
  -- Q(ζ) = 0 (ζ is a root)
  have hroot : (isingPolynomial L).eval ζ = 0 := Polynomial.isRoot_of_mem_roots hζ
  rw [isingPolynomial_eval] at hroot
  -- Suppose for contradiction that Re ζ > t
  by_contra hcontra
  rw [not_le] at hcontra
  -- |1+ζ|² > 2 + 2t
  have hnormsq : 2 + 2 * t < ‖1 + ζ‖ ^ 2 := norm_one_add_gt_of_re_gt hnorm hcontra
  -- |(1+ζ)^n| = |1+ζ|^n
  have hnormpow : ‖(1 + ζ) ^ n‖ = ‖1 + ζ‖ ^ n := Complex.norm_pow _ n
  -- Key: Q(ζ) = 0, so (1+ζ)^n = (1+ζ)^n - Q(ζ)
  have hdiff : (1 + ζ) ^ n - isingPartitionFun L ζ = (1 + ζ) ^ n := by
    rw [hroot]; ring
  -- Perturbation bound: |(1+ζ)^n| ≤ 2^n - Q(1) < (√(2+2t))^n  (t-independent)
  have hperturb : ‖(1 + ζ) ^ n - isingPartitionFun L ζ‖
      ≤ (2 : ℝ) ^ n - ((isingZ L : ℝ) : ℝ) :=
    perturbation_bound L hL0 hL1 hnorm
  rw [hdiff] at hperturb
  rw [hnormpow] at hperturb
  -- |1+ζ| > √(2+2t): from |1+ζ|² > 2+2t
  have hnorm_1z_gt_sqrt : Real.sqrt (2 + 2 * t) < ‖1 + ζ‖ := by
    rw [Real.sqrt_lt h2t (norm_nonneg _)]
    exact hnormsq
  -- Perturbation bound gives |1+ζ|^n ≤ 2^n - isingZ L  (after norm_pow rewrite)
  have h_perturb : ‖1 + ζ‖ ^ n ≤ (2 : ℝ) ^ n - (isingZ L : ℝ) := hperturb
  -- Hypothesis: 2^n - isingZ L < (√(2+2t))^n
  have h_rhs_lt : (2 : ℝ) ^ n - (isingZ L : ℝ) < (Real.sqrt (2 + 2 * t)) ^ n := by
    exact_mod_cast hbound
  -- Contradiction: (√(2+2t))^n < ‖1+ζ‖^n ≤ 2^n - isingZ L < (√(2+2t))^n
  have hnne0 : n ≠ 0 := Fintype.card_ne_zero
  have hlhs : (Real.sqrt (2 + 2 * t)) ^ n < ‖1 + ζ‖ ^ n :=
    pow_lt_pow_left₀ hnorm_1z_gt_sqrt (Real.sqrt_nonneg _) hnne0
  linarith

/-- **Sanity check: `t = 0` recovers the original theorem.** Instantiating
`arc_condition_of_partition_sum_bound_param` at `t = 0` (where
`√(2 + 2·0) = √2`) gives exactly `arc_condition_of_partition_sum_bound`,
demonstrating that the parametrized theorem is a genuine generalization and
not merely a parallel copy. -/
theorem arc_condition_of_partition_sum_bound_of_param {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (L : List (V × V × ℝ)) (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (hbound : ((2 : ℝ) ^ Fintype.card V - (isingZ L : ℝ))
      < (Real.sqrt 2) ^ Fintype.card V) :
    ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ 0 := by
  have hbound' : ((2 : ℝ) ^ Fintype.card V - (isingZ L : ℝ))
      < (Real.sqrt (2 + 2 * (0:ℝ))) ^ Fintype.card V := by
    simpa using hbound
  simpa using
    arc_condition_of_partition_sum_bound_param L hL0 hL1 0 (by norm_num) hbound'

end SteinGate
