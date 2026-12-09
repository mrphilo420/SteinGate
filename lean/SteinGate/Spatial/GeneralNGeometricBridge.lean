/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`n` geometric faithfulness bridge

Plan-id: SB-SAC-B11 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Fourth step toward closing `hAtomless` for `omegaBarSqD`'s toroidal-shift
bootstrap at general `n ≥ 3`. `GeneralNMvNullity.lean` established that the FORMAL
`MvPolynomial (Fin d) ℝ`-in-`s` object `totalMv off w X` is nonzero (hence its zero set
is null) for `n ≥ 1`, `d ≥ 1`, ANY fixed data `X`, and ANY formal region combo
`(off, w)`. This file closes the remaining gap: showing that, on the TRUE region
determined by `X` and `s` (i.e. `off i` is point `i`'s actual toroidal wrap relative to
`s`, and `w i j` is the actual sign comparison between the two SHIFTED points), the
formal object's evaluation equals the REAL `omegaBarSqD` difference —
`omegaBarSqD_shift_diff_eq`. Combined with `totalMv_ae_null`, this gives: for every
fixed dataset `X` (with all coordinates in `[0,1)`), the event
`{s : omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}` is contained in a finite
union of null sets (one per formal region combo actually realized), hence is itself
null.

**The three faithfulness pieces.**
1. `eval_crossMvDiff_shift_eq`: `crossMvDiff`'s evaluation equals the real
   `crossFactorAvg (toroidalShift xVal s) - crossFactorAvg xVal`, on the true own-wrap
   region — reuses `toroidalShift_eq_on_region` (`ToroidalShiftRegionDecomposition.lean`)
   directly, no `n`-specific work needed.
2. `eval_pairMvDiff_shift_eq`: `pairMvDiff`'s evaluation equals the real
   `pairFactorAvg (shift x s) (shift y s) - pairFactorAvg x y`, on the true own-wrap
   regions for BOTH points plus the true pairwise comparison wrap — reuses
   `toroidalShift_eq_on_region` (applied twice) and `eval_pairFactorAvgPoly`
   (`PairFactorAvgPolynomial.lean`).
3. `omegaBarSqD_shift_diff_eq`: assembles both pointwise facts across all `n` points and
   `n(n-1)/2` pairs into the full `omegaBarSqD` difference, using
   `omegaBarSqD_computing_formula`, the diagonal collapse `pairFactorAvg_diag` (self-pair
   terms cancel identically before and after shift, since a shifted point paired with
   itself is still on the diagonal), and a new combinatorial helper
   `symmetric_double_sum_split` (any symmetric `f : Fin n → Fin n → ℝ`'s full double sum
   splits as `Σᵢ f i i + 2·Σ_{i<j} f i j`, using `pairFactorAvg_comm`).

**What this file does NOT establish.** The finite-union-of-regions argument itself (this
file gives the ingredients — faithfulness on the true region, plus `totalMv_ae_null`'s
per-region nullity — but not yet the explicit "the true region is one of finitely many
formal combos" packaging), and the Fubini/Tonelli step lifting per-`X` nullity to the
joint `(X, s)` measure, and the final `hAtomless` wiring — all still open, scoped as
explicit follow-up. -/
import SteinGate.Spatial.GeneralNMvNullity
import SteinGate.Spatial.ToroidalShiftRegionDecomposition
import SteinGate.Spatial.ToroidalShiftN2RegionDecomposition
import SteinGate.Spatial.ToroidalShiftBootstrap

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-! ### Faithfulness: `crossMvDiff` on the true region -/

theorem eval_crossFactorAvgPolyShiftedPt {d : ℕ} (w : Fin d → Bool) (xVal s : Fin d → ℝ) :
    MvPolynomial.eval s (crossFactorAvgPolyShiftedPt w xVal)
      = eval (fun k => xVal k + s k - (if w k then (1:ℝ) else 0)) (crossFactorAvgPoly d) := by
  unfold crossFactorAvgPolyShiftedPt
  show (MvPolynomial.aeval s) ((bind₁ (fun k => X k + MvPolynomial.C (xVal k)
        - MvPolynomial.C (if w k then (1:ℝ) else 0))) (crossFactorAvgPoly d))
      = eval (fun k => xVal k + s k - (if w k then (1:ℝ) else 0)) (crossFactorAvgPoly d)
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have hfun : (fun i => (MvPolynomial.eval s)
        (MvPolynomial.X i + MvPolynomial.C (xVal i) - MvPolynomial.C (if w i then (1:ℝ) else 0)))
      = (fun k => xVal k + s k - (if w k then (1:ℝ) else 0)) := by
    funext k; simp; ring
  rw [hfun]

theorem eval_crossMvDiff_shift_eq {d : ℕ} (w : Fin d → Bool) (xVal s : Fin d → ℝ)
    (hx : ∀ k, xVal k ∈ Set.Ico (0:ℝ) 1) (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ k, (1 ≤ xVal k + s k) ↔ w k = true) :
    MvPolynomial.eval s (crossMvDiff w xVal)
      = crossFactorAvg (toroidalShift xVal s) - crossFactorAvg xVal := by
  unfold crossMvDiff
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_C, eval_crossFactorAvgPolyShiftedPt]
  rw [show (fun k => xVal k + s k - (if w k then (1:ℝ) else 0))
      = toroidalShift xVal s from (toroidalShift_eq_on_region xVal s hx hs w hw).symm]
  rw [eval_crossFactorAvgPoly]

/-! ### Faithfulness: `pairMvDiff` on the true region -/

theorem eval_pairFactorAvgPolyShiftedPt {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal s : Fin d → ℝ) :
    MvPolynomial.eval s (pairFactorAvgPolyShiftedPt w wI wJ xVal yVal)
      = eval (Sum.elim (fun k => xVal k + s k - (if wI k then (1:ℝ) else 0))
          (fun k => yVal k + s k - (if wJ k then (1:ℝ) else 0))) (pairFactorAvgPoly w) := by
  unfold pairFactorAvgPolyShiftedPt
  show (MvPolynomial.aeval s) ((bind₁ (Sum.elim
        (fun k => X k + MvPolynomial.C (xVal k) - MvPolynomial.C (if wI k then (1:ℝ) else 0))
        (fun k => X k + MvPolynomial.C (yVal k) - MvPolynomial.C (if wJ k then (1:ℝ) else 0))))
        (pairFactorAvgPoly w))
      = eval (Sum.elim (fun k => xVal k + s k - (if wI k then (1:ℝ) else 0))
          (fun k => yVal k + s k - (if wJ k then (1:ℝ) else 0))) (pairFactorAvgPoly w)
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have hfun : (fun i => (MvPolynomial.eval s)
        (Sum.elim
          (fun k => MvPolynomial.X k + MvPolynomial.C (xVal k)
            - MvPolynomial.C (if wI k then (1:ℝ) else 0))
          (fun k => MvPolynomial.X k + MvPolynomial.C (yVal k)
            - MvPolynomial.C (if wJ k then (1:ℝ) else 0)) i))
      = Sum.elim (fun k => xVal k + s k - (if wI k then (1:ℝ) else 0))
          (fun k => yVal k + s k - (if wJ k then (1:ℝ) else 0)) := by
    funext v; cases v <;> simp <;> ring
  rw [hfun]

theorem eval_pairMvDiff_shift_eq {d : ℕ} (w wI wJ : Fin d → Bool) (xVal yVal s : Fin d → ℝ)
    (hx : ∀ k, xVal k ∈ Set.Ico (0:ℝ) 1) (hy : ∀ k, yVal k ∈ Set.Ico (0:ℝ) 1)
    (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1)
    (hwI : ∀ k, (1 ≤ xVal k + s k) ↔ wI k = true)
    (hwJ : ∀ k, (1 ≤ yVal k + s k) ↔ wJ k = true)
    (hw : ∀ k, w k = true ↔ toroidalShift yVal s k ≤ toroidalShift xVal s k) :
    MvPolynomial.eval s (pairMvDiff w wI wJ xVal yVal)
      = pairFactorAvg (toroidalShift xVal s) (toroidalShift yVal s) - pairFactorAvg xVal yVal := by
  unfold pairMvDiff
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_C, eval_pairFactorAvgPolyShiftedPt]
  rw [show (fun k => xVal k + s k - (if wI k then (1:ℝ) else 0)) = toroidalShift xVal s from
    (toroidalShift_eq_on_region xVal s hx hs wI hwI).symm]
  rw [show (fun k => yVal k + s k - (if wJ k then (1:ℝ) else 0)) = toroidalShift yVal s from
    (toroidalShift_eq_on_region yVal s hy hs wJ hwJ).symm]
  exact congrArg (· - pairFactorAvg xVal yVal)
    (eval_pairFactorAvgPoly w (toroidalShift xVal s) (toroidalShift yVal s) hw)

/-! ### A combinatorial helper: symmetric double sums split as diagonal + 2·off-diagonal -/

/-- For any symmetric `f`, the full `n × n` double sum equals the diagonal sum plus twice
the strict-upper-triangle sum. Used to split `omegaBarSqD_computing_formula`'s
`Σᵢ Σⱼ pairFactorAvg (X i) (X j)` term into the (`X`-independent) diagonal contribution
and the pairwise `i < j` contribution matching `pairMvSum`'s indexing convention. -/
theorem symmetric_double_sum_split {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j
      = (∑ i : Fin n, f i i) + 2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then f i j else 0) := by
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, f i j
      = f i i + (∑ j : Fin n, (if i < j then f i j else 0))
        + (∑ j : Fin n, (if j < i then f i j else 0)) := by
    intro i
    have hpt : ∀ j : Fin n, f i j
        = (if j = i then f i j else 0) + (if i < j then f i j else 0)
          + (if j < i then f i j else 0) := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.mpr h.le]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 2
    rw [Finset.sum_ite_eq' Finset.univ i (fun j => f i j)]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlt : (∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0))
      = ∑ i : Fin n, ∑ j : Fin n, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x < y
    · rw [ite_eq_left h, ite_eq_left h, hf]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hlt]
  ring

/-! ### Full assembly: the real omegaBarSqD difference equals eval s (totalMv ...) -/

/-- **The geometric faithfulness bridge.** On the true region determined by `X` and `s`
(`off i` = point `i`'s own toroidal wrap, `w i j` = the true sign comparison of the
shifted points `i`, `j`), the real `omegaBarSqD` shift-difference equals the formal
`totalMv` object's evaluation. Combined with `totalMv_ae_null`, this is the remaining
ingredient (short of the finite-union-of-regions packaging and Fubini/Tonelli) needed
to conclude `{s : omegaBarSqD (shift X s) = omegaBarSqD X}` is null for every fixed `X`. -/
theorem omegaBarSqD_shift_diff_eq {n d : ℕ} (X : Fin n → Fin d → ℝ) (s : Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1) (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1)
    (off : Fin n → Fin d → Bool) (hoff : ∀ i k, (1 ≤ X i k + s k) ↔ off i k = true)
    (w : Fin n → Fin n → Fin d → Bool)
    (hw : ∀ i j k, w i j k = true
      ↔ toroidalShift (X j) s k ≤ toroidalShift (X i) s k) :
    omegaBarSqD (toroidalShiftDataset X s) - omegaBarSqD X
      = MvPolynomial.eval s (totalMv off w X) := by
  have hXInCube : InCube X := fun i k => Set.Ico_subset_Icc_self (hX i k)
  have hShiftInCube : InCube (toroidalShiftDataset X s) := by
    intro i k
    unfold toroidalShiftDataset toroidalShift
    exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
  rw [omegaBarSqD_computing_formula (toroidalShiftDataset X s) hShiftInCube,
    omegaBarSqD_computing_formula X hXInCube]
  simp only [toroidalShiftDataset]
  have hcrossDiff : (2 / (n:ℝ)) * (∑ i : Fin n, crossFactorAvg (toroidalShift (X i) s))
      - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorAvg (X i)
      = MvPolynomial.eval s (MvPolynomial.C (2 / (n:ℝ)) * crossMvSum off X) := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← mul_sub]
    congr 1
    unfold crossMvSum
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (eval_crossMvDiff_shift_eq (off i) (X i) s (hX i) hs (hoff i)).symm
  have hsplitShift := symmetric_double_sum_split
    (fun i j => pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X j) s)) (fun i j =>
      pairFactorAvg_comm (toroidalShift (X i) s) (toroidalShift (X j) s))
  have hsplitOrig := symmetric_double_sum_split
    (fun i j => pairFactorAvg (X i) (X j)) (fun i j => pairFactorAvg_comm (X i) (X j))
  have hdiagShift : ∀ i : Fin n,
      pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X i) s) = 1 / 2 ^ d :=
    fun i => pairFactorAvg_diag _
  have hdiagOrig : ∀ i : Fin n, pairFactorAvg (X i) (X i) = 1 / 2 ^ d :=
    fun i => pairFactorAvg_diag _
  have keyS : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X j) s) else 0)
      - (∑ i : Fin n, ∑ j : Fin n, if i < j then pairFactorAvg (X i) (X j) else 0)
      = MvPolynomial.eval s (pairMvSum off w X) := by
    rw [← Finset.sum_sub_distrib]
    unfold pairMvSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact (eval_pairMvDiff_shift_eq (w i j) (off i) (off j) (X i) (X j) s (hX i) (hX j) hs
        (hoff i) (hoff j) (hw i j)).symm
    · simp
  have hpairDiff : (1 / (n:ℝ)^2) * (∑ i : Fin n, ∑ j : Fin n,
        pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X j) s))
      - (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactorAvg (X i) (X j)
      = MvPolynomial.eval s (MvPolynomial.C (2 / (n:ℝ)^2) * pairMvSum off w X) := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, hsplitShift, hsplitOrig]
    simp_rw [hdiagShift, hdiagOrig]
    rw [← keyS]
    ring
  unfold totalMv
  rw [MvPolynomial.eval_sub, ← hpairDiff, ← hcrossDiff]
  ring

end SteinGate
