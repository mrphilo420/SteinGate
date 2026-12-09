/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`n` two-shift geometric faithfulness bridge

Plan-id: SB-SAC-B15 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Second step toward closing `hAtomless` for the `(c₁.succ, c₂.succ)` pair
family at general `n ≥ 3`. `GeneralNTwoShiftMvNullity.lean` established that
`totalMv2 off w X base` is nonzero (hence its zero set is null) for ANY fixed `X`,
`base`, and formal region combo `(off, w)`. This file shows that, on the TRUE region
determined by `X` and `s₁` (with `base := fun i => toroidalShift (X i) s₂`, `s₂`
FIXED), the formal object's evaluation equals the REAL two-shift `omegaBarSqD`
difference — `omegaBarSqD_two_shift_diff_eq`. The proof is structurally identical to
`GeneralNGeometricBridge.lean`'s `omegaBarSqD_shift_diff_eq`, with every occurrence of
the raw dataset `X` (in its role as the SUBTRACTED base) replaced by
`toroidalShiftDataset X s₂` — both `crossMvDiff2`/`pairMvDiff2`'s faithfulness lemmas
(`eval_crossMvDiff2_shift_eq`, `eval_pairMvDiff2_shift_eq`) reuse
`eval_crossFactorAvgPolyShiftedPt`/`eval_pairFactorAvgPolyShiftedPt` and
`toroidalShift_eq_on_region` UNCHANGED, since the "point being formally shifted by
`s₁`" role is still played by `X i`, exactly as before. -/
import SteinGate.Spatial.GeneralNTwoShiftMvNullity
import SteinGate.Spatial.GeneralNGeometricBridge

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

theorem eval_crossMvDiff2_shift_eq {d : ℕ} (w : Fin d → Bool) (xVal s baseVal : Fin d → ℝ)
    (hx : ∀ k, xVal k ∈ Set.Ico (0:ℝ) 1) (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ k, (1 ≤ xVal k + s k) ↔ w k = true) :
    MvPolynomial.eval s (crossMvDiff2 w xVal baseVal)
      = crossFactorAvg (toroidalShift xVal s) - crossFactorAvg baseVal := by
  unfold crossMvDiff2
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_C, eval_crossFactorAvgPolyShiftedPt]
  rw [show (fun k => xVal k + s k - (if w k then (1:ℝ) else 0))
      = toroidalShift xVal s from (toroidalShift_eq_on_region xVal s hx hs w hw).symm]
  rw [eval_crossFactorAvgPoly]

theorem eval_pairMvDiff2_shift_eq {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal s baseX baseY : Fin d → ℝ)
    (hx : ∀ k, xVal k ∈ Set.Ico (0:ℝ) 1) (hy : ∀ k, yVal k ∈ Set.Ico (0:ℝ) 1)
    (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1)
    (hwI : ∀ k, (1 ≤ xVal k + s k) ↔ wI k = true)
    (hwJ : ∀ k, (1 ≤ yVal k + s k) ↔ wJ k = true)
    (hw : ∀ k, w k = true ↔ toroidalShift yVal s k ≤ toroidalShift xVal s k) :
    MvPolynomial.eval s (pairMvDiff2 w wI wJ xVal yVal baseX baseY)
      = pairFactorAvg (toroidalShift xVal s) (toroidalShift yVal s) - pairFactorAvg baseX baseY := by
  unfold pairMvDiff2
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_C, eval_pairFactorAvgPolyShiftedPt]
  rw [show (fun k => xVal k + s k - (if wI k then (1:ℝ) else 0)) = toroidalShift xVal s from
    (toroidalShift_eq_on_region xVal s hx hs wI hwI).symm]
  rw [show (fun k => yVal k + s k - (if wJ k then (1:ℝ) else 0)) = toroidalShift yVal s from
    (toroidalShift_eq_on_region yVal s hy hs wJ hwJ).symm]
  exact congrArg (· - pairFactorAvg baseX baseY)
    (eval_pairFactorAvgPoly w (toroidalShift xVal s) (toroidalShift yVal s) hw)

/-- **The two-shift geometric faithfulness bridge.** On the true region determined by
`X` and `s₁` (`off i` = point `i`'s own toroidal wrap w.r.t. `s₁`, `w i j` = the true
sign comparison of the `s₁`-shifted points `i`, `j`), the real `omegaBarSqD` two-shift
difference equals the formal `totalMv2` object's evaluation, with `base := fun i =>
toroidalShift (X i) s₂` (a fixed constant once `X, s₂` are fixed) as the subtracted
base. -/
theorem omegaBarSqD_two_shift_diff_eq {n d : ℕ} (X : Fin n → Fin d → ℝ) (s1 s2 : Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1) (hs1 : ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1)
    (off : Fin n → Fin d → Bool) (hoff : ∀ i k, (1 ≤ X i k + s1 k) ↔ off i k = true)
    (w : Fin n → Fin n → Fin d → Bool)
    (hw : ∀ i j k, w i j k = true
      ↔ toroidalShift (X j) s1 k ≤ toroidalShift (X i) s1 k) :
    omegaBarSqD (toroidalShiftDataset X s1) - omegaBarSqD (toroidalShiftDataset X s2)
      = MvPolynomial.eval s1
          (totalMv2 off w X (fun i => toroidalShift (X i) s2)) := by
  set base : Fin n → Fin d → ℝ := fun i => toroidalShift (X i) s2 with hbasedef
  have hXInCube : InCube X := fun i k => Set.Ico_subset_Icc_self (hX i k)
  have hShift1InCube : InCube (toroidalShiftDataset X s1) := by
    intro i k; unfold toroidalShiftDataset toroidalShift
    exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
  have hShift2InCube : InCube (toroidalShiftDataset X s2) := by
    intro i k; unfold toroidalShiftDataset toroidalShift
    exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
  rw [omegaBarSqD_computing_formula (toroidalShiftDataset X s1) hShift1InCube,
    omegaBarSqD_computing_formula (toroidalShiftDataset X s2) hShift2InCube]
  simp only [toroidalShiftDataset]
  have hcrossDiff : (2 / (n:ℝ)) * (∑ i : Fin n, crossFactorAvg (toroidalShift (X i) s1))
      - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorAvg (base i)
      = MvPolynomial.eval s1 (MvPolynomial.C (2 / (n:ℝ)) * crossMvSum2 off X base) := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← mul_sub]
    congr 1
    unfold crossMvSum2
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (eval_crossMvDiff2_shift_eq (off i) (X i) s1 (base i) (hX i) hs1 (hoff i)).symm
  have hsplitShift1 := symmetric_double_sum_split
    (fun i j => pairFactorAvg (toroidalShift (X i) s1) (toroidalShift (X j) s1)) (fun i j =>
      pairFactorAvg_comm (toroidalShift (X i) s1) (toroidalShift (X j) s1))
  have hsplitBase := symmetric_double_sum_split
    (fun i j => pairFactorAvg (base i) (base j)) (fun i j => pairFactorAvg_comm (base i) (base j))
  have hdiagShift1 : ∀ i : Fin n,
      pairFactorAvg (toroidalShift (X i) s1) (toroidalShift (X i) s1) = 1 / 2 ^ d :=
    fun i => pairFactorAvg_diag _
  have hdiagBase : ∀ i : Fin n, pairFactorAvg (base i) (base i) = 1 / 2 ^ d :=
    fun i => pairFactorAvg_diag _
  have keyS : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then pairFactorAvg (toroidalShift (X i) s1) (toroidalShift (X j) s1) else 0)
      - (∑ i : Fin n, ∑ j : Fin n, if i < j then pairFactorAvg (base i) (base j) else 0)
      = MvPolynomial.eval s1 (pairMvSum2 off w X base) := by
    rw [← Finset.sum_sub_distrib]
    unfold pairMvSum2
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact (eval_pairMvDiff2_shift_eq (w i j) (off i) (off j) (X i) (X j) s1 (base i) (base j)
        (hX i) (hX j) hs1 (hoff i) (hoff j) (hw i j)).symm
    · simp
  have hpairDiff : (1 / (n:ℝ)^2) * (∑ i : Fin n, ∑ j : Fin n,
        pairFactorAvg (toroidalShift (X i) s1) (toroidalShift (X j) s1))
      - (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactorAvg (base i) (base j)
      = MvPolynomial.eval s1 (MvPolynomial.C (2 / (n:ℝ)^2) * pairMvSum2 off w X base) := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, hsplitShift1, hsplitBase]
    simp_rw [hdiagShift1, hdiagBase]
    rw [← keyS]
    ring
  unfold totalMv2
  rw [MvPolynomial.eval_sub, ← hpairDiff, ← hcrossDiff]
  ring

end SteinGate
