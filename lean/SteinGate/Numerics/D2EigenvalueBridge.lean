/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-BRIDGE-1: the head-covariance extraction bridge `d2_headCovRaw = MR`

Ledger item 12.21c, Gap A (see `docs/unported/GAP_A_ROUTE_2026-11-03.md`).  This
module ties the *probability-facing* head covariance

`d2_headCovRaw = Vᵀ · cvmGalerkinActiveCovMatrix 2 4 · V`  (`CvMGalerkinD2Certificate.lean`)

to the *numerics-facing* rational artifact

`MR = d2_headCovData.map (algebraMap ℚ ℝ)`  (`D2HistogramArtifact.lean`),

so that everything proved about the extracted integer/rational block — the
LDLᵀ congruence `d2_cert_0_cong`, the inertia certificate `sigPos_MR = 12` —
transfers to the honest real covariance without a gap.

The bridge has two halves:

* `d2_headCovData_eq_comp` — the stored 32×32 array is the computable top-left
  block `d2_headCovComp` of the official rational Galerkin matrix, kernel-verified
  via `cvmCovInt256` and `decide` over `ℤ`.
* `d2_headCovRaw_eq_MR` — entrywise, the honest real congruence collapses to
  that same block.  The head basis is one-hot, so both sums collapse by
  `Finset.sum_eq_single`; the surviving entry is `cvmCovRat`, which matches
  `CvMCov` by `cvmCovRat_cast_eq_CvMCov`.

## Roadmap

- ✔ `d2_headCovComp` — computable top-left 32×32 rational block.
- ✔ `d2_headCovData_eq_comp` — extracted array = computable block.
- ✔ `sum_head_basis_mul` / `sum_head_basis_mul_right` — one-hot sum collapse.
- ✔ `oneHot_congr_apply` — generic one-hot congruence extracts a principal block.
- ✔ `d2_headCovRaw_eq_MR` — the extraction bridge.
- ⏳ `d2_charpoly_eq` — characteristic polynomial of the rational block (owned by
  the follow-up degree-32 module).
- ⏳ per-bracket eigenvalue enclosure — owned by the Rouché/Taylor follow-up.
-/
import SteinGate.Numerics.D2HistogramArtifact
import SteinGate.CvM.CvMGalerkinD2Certificate
import SteinGate.CvM.CvMGalerkinHeadTail

open Matrix
open SteinGate

namespace SteinGate

/-! ## §1 The computable top-left block and its extraction equality -/

/-- The computable top-left 32×32 block of the official rational Galerkin matrix. -/
def d2_headCovComp : Matrix (Fin 32) (Fin 32) ℚ :=
  fun i j => cvmCovRat (d := 2) (m := d2_m)
    ((cvmGalerkinActiveEquivFin 2 d2_m).symm
      ⟨i.val, i.isLt.trans_le (by norm_num [d2_N, d2_m, d2_K] : 32 ≤ d2_N)⟩)
    ((cvmGalerkinActiveEquivFin 2 d2_m).symm
      ⟨j.val, j.isLt.trans_le (by norm_num [d2_N, d2_m, d2_K] : 32 ≤ d2_N)⟩)

def cvmCornerCdf1Int4 (c : Bool) (r : Fin 4) : ℤ :=
  if c then 4 - (r.val : ℤ) else (r.val : ℤ)

theorem cvmCornerCdf1Int4_cast (c : Bool) (r : Fin 4) :
    (cvmCornerCdf1Int4 c r : ℚ) / 4 = cvmCornerCdf1Rat c ((r.val : ℚ) / 4) := by
  unfold cvmCornerCdf1Int4 cvmCornerCdf1Rat
  split_ifs <;> push_cast <;> ring

def crossFactorPairInt4 (cA cB : Bool) (rA rB : Fin 4) : ℤ :=
  if cA = cB then (if cA then 4 - max (rA.val : ℤ) rB.val else min (rA.val : ℤ) rB.val)
  else (if cA then max 0 ((rB.val : ℤ) - rA.val) else max 0 ((rA.val : ℤ) - rB.val))

theorem crossFactorPairInt4_cast (cA cB : Bool) (rA rB : Fin 4) :
    (crossFactorPairInt4 cA cB rA rB : ℚ) / 4
      = crossFactorPairRat cA cB ((rA.val : ℚ) / 4) ((rB.val : ℚ) / 4) := by
  have hmax : ∀ a b : ℤ, ((max a b : ℤ) : ℚ) / 4 = max ((a : ℚ) / 4) ((b : ℚ) / 4) := by
    intro a b; rcases le_total a b with h | h
    · have hq : (a : ℚ) / 4 ≤ (b : ℚ) / 4 :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
      rw [max_eq_right h, max_eq_right hq]
    · have hq : (b : ℚ) / 4 ≤ (a : ℚ) / 4 :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
      rw [max_eq_left h, max_eq_left hq]
  have hmin : ∀ a b : ℤ, ((min a b : ℤ) : ℚ) / 4 = min ((a : ℚ) / 4) ((b : ℚ) / 4) := by
    intro a b; rcases le_total a b with h | h
    · have hq : (a : ℚ) / 4 ≤ (b : ℚ) / 4 :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
      rw [min_eq_left h, min_eq_left hq]
    · have hq : (b : ℚ) / 4 ≤ (a : ℚ) / 4 :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
      rw [min_eq_right h, min_eq_right hq]
  unfold crossFactorPairInt4 crossFactorPairRat
  cases cA <;> cases cB <;> simp only [reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  · exact hmin _ _
  · rw [hmax]; simp only [Int.cast_zero, zero_div, Int.cast_sub, Int.cast_natCast, sub_div]
  · rw [hmax]; simp only [Int.cast_zero, zero_div, Int.cast_sub, Int.cast_natCast, sub_div]
  · rw [show ((4 - max (rA.val : ℤ) rB.val : ℤ) : ℚ) / 4
        = 1 - ((max (rA.val : ℤ) rB.val : ℤ) : ℚ) / 4 by push_cast; ring, hmax]
    simp only [Int.cast_natCast]

def cvmCovInt256 (a b : CvMGalerkinActiveIndex 2 4) : ℤ :=
  16 * (∏ k : Fin 2, crossFactorPairInt4 (a.1 k) (b.1 k) (a.2 k) (b.2 k))
    - (∏ k : Fin 2, cvmCornerCdf1Int4 (a.1 k) (a.2 k))
      * (∏ k : Fin 2, cvmCornerCdf1Int4 (b.1 k) (b.2 k))

theorem cvmCovInt256_cast (a b : CvMGalerkinActiveIndex 2 4) :
    (cvmCovInt256 a b : ℚ) / 256 = cvmCovRat a b := by
  unfold cvmCovInt256 cvmCovRat cvmCrossPairProbRat cvmCornerCdfRat
  have hp1 : ((∏ k : Fin 2, crossFactorPairInt4 (a.1 k) (b.1 k) (a.2 k) (b.2 k) : ℤ) : ℚ) / 16
      = ∏ k : Fin 2, crossFactorPairRat (a.1 k) (b.1 k) ((a.2 k : ℚ) / 4) ((b.2 k : ℚ) / 4) := by
    simp only [Fin.prod_univ_two, Int.cast_mul]
    rw [← crossFactorPairInt4_cast, ← crossFactorPairInt4_cast]
    ring
  have hp2 : ((∏ k : Fin 2, cvmCornerCdf1Int4 (a.1 k) (a.2 k) : ℤ) : ℚ) / 16
      = ∏ k : Fin 2, cvmCornerCdf1Rat (a.1 k) ((a.2 k : ℚ) / 4) := by
    simp only [Fin.prod_univ_two, Int.cast_mul]
    rw [← cvmCornerCdf1Int4_cast, ← cvmCornerCdf1Int4_cast]
    ring
  have hp3 : ((∏ k : Fin 2, cvmCornerCdf1Int4 (b.1 k) (b.2 k) : ℤ) : ℚ) / 16
      = ∏ k : Fin 2, cvmCornerCdf1Rat (b.1 k) ((b.2 k : ℚ) / 4) := by
    simp only [Fin.prod_univ_two, Int.cast_mul]
    rw [← cvmCornerCdf1Int4_cast, ← cvmCornerCdf1Int4_cast]
    ring
  simp only [Nat.cast_ofNat]
  rw [← hp1, ← hp2, ← hp3]
  push_cast
  ring

/-- The stored extraction array is the computable top-left block. -/
theorem d2_headCovData_eq_comp : d2_headCovData = d2_headCovComp := by
  have hm4 : d2_m = 4 := rfl
  have hInt : (List.finRange 32).all (fun i => (List.finRange 32).all (fun j =>
      (d2_headCovData_rows.getD i.val []).getD j.val 0 ==
        cvmCovInt256
          ((cvmGalerkinActiveEquivFin 2 4).symm
            ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩)
          ((cvmGalerkinActiveEquivFin 2 4).symm
            ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩))) = true := by
    decide
  ext i j
  simp only [d2_headCovData, matOfRowsZ, Matrix.of_apply, d2_headCovComp]
  have hi := (List.all_eq_true.mp hInt) i (by simp)
  have hj := beq_iff_eq.mp ((List.all_eq_true.mp hi) j (by simp))
  have hcov : cvmCovRat (d := 2) (m := d2_m)
        ((cvmGalerkinActiveEquivFin 2 d2_m).symm
          ⟨i.val, i.isLt.trans_le (by norm_num [d2_N, d2_m, d2_K] : 32 ≤ d2_N)⟩)
        ((cvmGalerkinActiveEquivFin 2 d2_m).symm
          ⟨j.val, j.isLt.trans_le (by norm_num [d2_N, d2_m, d2_K] : 32 ≤ d2_N)⟩)
      = (cvmCovInt256
          ((cvmGalerkinActiveEquivFin 2 4).symm ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩)
          ((cvmGalerkinActiveEquivFin 2 4).symm ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) : ℚ) / 256 := by
    dsimp only [d2_m]
    exact (cvmCovInt256_cast _ _).symm
  rw [hcov, hj]

/-! ## §2 The one-hot collapse of the head basis -/

/-- The canonical embedding `Fin d2_r → Fin d2_N` (`32 ≤ 64`). -/
def d2_emb (i : Fin d2_r) : Fin d2_N :=
  ⟨i.val, i.isLt.trans_le (by norm_num [d2_r, d2_N, d2_m, d2_K])⟩

@[simp] theorem d2_emb_val (i : Fin d2_r) : (d2_emb i).val = i.val := rfl

/-- **Left collapse.** Summing a one-hot column of the head basis against a vector
picks out the corresponding active index. -/
theorem sum_head_basis_mul (i : Fin d2_r) (X : D2ActiveIndex → ℝ) :
    (∑ a : D2ActiveIndex,
        (if (d2_activeEquivFin a).val = i.val then (1 : ℝ) else 0) * X a)
      = X ((d2_activeEquivFin).symm (d2_emb i)) := by
  classical
  set w : D2ActiveIndex := (d2_activeEquivFin).symm (d2_emb i) with hwdef
  have hw : d2_activeEquivFin w = d2_emb i := Equiv.apply_symm_apply _ _
  have hwv : (d2_activeEquivFin w).val = i.val := by simp [hw]
  rw [Finset.sum_eq_single w]
  · rw [ite_eq_left hwv, one_mul]
  · intro b _ hb
    have hbv : (d2_activeEquivFin b).val ≠ i.val := by
      intro h
      refine hb (d2_activeEquivFin.injective (Fin.ext ?_))
      rw [hwv]; exact h
    rw [ite_eq_right hbv, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Right collapse.** The same statement for the row index of the second factor. -/
theorem sum_head_basis_mul_right (j : Fin d2_r) (X : D2ActiveIndex → ℝ) :
    (∑ a : D2ActiveIndex,
        X a * (if (d2_activeEquivFin a).val = j.val then (1 : ℝ) else 0))
      = X ((d2_activeEquivFin).symm (d2_emb j)) := by
  classical
  set w : D2ActiveIndex := (d2_activeEquivFin).symm (d2_emb j) with hwdef
  have hw : d2_activeEquivFin w = d2_emb j := Equiv.apply_symm_apply _ _
  have hwv : (d2_activeEquivFin w).val = j.val := by simp [hw]
  rw [Finset.sum_eq_single w]
  · rw [ite_eq_left hwv, mul_one]
  · intro b _ hb
    have hbv : (d2_activeEquivFin b).val ≠ j.val := by
      intro h
      refine hb (d2_activeEquivFin.injective (Fin.ext ?_))
      rw [hwv]; exact h
    rw [ite_eq_right hbv, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The head basis, evaluated entrywise. -/
theorem d2_headBasisActiveReal_apply (a : D2ActiveIndex) (i : Fin d2_r) :
    d2_headBasisActiveReal a i
      = if (d2_activeEquivFin a).val = i.val then (1 : ℝ) else 0 := by
  have h : d2_headBasisActiveQ a i
      = if (d2_activeEquivFin a).val = i.val then (1 : ℚ) else 0 := rfl
  rw [d2_headBasisActiveReal, Matrix.map_apply, h]
  split <;> simp

/-- The `r` one-hot columns selected by a bijection `e : ι ≃ Fin N`. -/
def oneHotCols {ι : Type*} {r N : ℕ} (e : ι ≃ Fin N) : Matrix ι (Fin r) ℝ :=
  fun a k => if (e a).val = k.val then (1 : ℝ) else 0

/-- The head basis is exactly the one-hot columns of `d2_activeEquivFin`. -/
theorem d2_headBasisActiveReal_eq_oneHotCols :
    (d2_headBasisActiveReal : Matrix D2ActiveIndex (Fin d2_r) ℝ)
      = oneHotCols (r := d2_r) (N := d2_N) d2_activeEquivFin := by
  funext a k
  exact d2_headBasisActiveReal_apply a k

/-- **Generic one-hot collapse.** For a bijection `e : ι ≃ Fin N` with `r ≤ N`, the
congruence of `C` by the `r` one-hot columns of `e` extracts the corresponding
principal submatrix block.  Both sums collapse by `Finset.sum_eq_single`, the
surviving index being the preimage of the row/column coordinate. -/
theorem oneHot_congr_apply {ι : Type*} [Fintype ι] {r N : ℕ} (e : ι ≃ Fin N) (hr : r ≤ N)
    (C : Matrix ι ι ℝ) (i j : Fin r) :
    ((oneHotCols (r := r) (N := N) e)ᵀ * C * oneHotCols (r := r) (N := N) e) i j
      = C (e.symm ⟨i.val, i.isLt.trans_le hr⟩) (e.symm ⟨j.val, j.isLt.trans_le hr⟩) := by
  classical
  simp only [oneHotCols, Matrix.mul_apply, Matrix.transpose_apply]
  have hinner : ∀ q : ι, (∑ a : ι, (if (e a).val = i.val then (1 : ℝ) else 0) * C a q)
      = C (e.symm ⟨i.val, i.isLt.trans_le hr⟩) q := by
    intro q
    set w : ι := e.symm ⟨i.val, i.isLt.trans_le hr⟩ with hwdef
    have hw : e w = ⟨i.val, i.isLt.trans_le hr⟩ := Equiv.apply_symm_apply _ _
    have hwv : (e w).val = i.val := by simp [hw]
    rw [Finset.sum_eq_single w]
    · rw [ite_eq_left hwv, one_mul]
    · intro b _ hb
      have hbv : (e b).val ≠ i.val := by
        intro h
        refine hb (e.injective (Fin.ext ?_))
        rw [hwv]; exact h
      rw [ite_eq_right hbv, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl (fun q _ => by rw [hinner q])]
  set w : ι := e.symm ⟨j.val, j.isLt.trans_le hr⟩ with hwdef
  have hw : e w = ⟨j.val, j.isLt.trans_le hr⟩ := Equiv.apply_symm_apply _ _
  have hwv : (e w).val = j.val := by simp [hw]
  rw [Finset.sum_eq_single w]
  · rw [ite_eq_left hwv, mul_one]
  · intro b _ hb
    have hbv : (e b).val ≠ j.val := by
      intro h
      refine hb (e.injective (Fin.ext ?_))
      rw [hwv]; exact h
    rw [ite_eq_right hbv, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-! ## §3 The bridge -/

/-- The surviving entry of the congruence, identified with the rational block entry. -/
theorem d2_headCovRaw_entry (i j : Fin d2_r) :
    (d2_headBasisActiveRealᵀ * cvmGalerkinActiveCovMatrix 2 d2_m * d2_headBasisActiveReal) i j
      = algebraMap ℚ ℝ (cvmCovRat (d := 2) (m := d2_m)
          ((cvmGalerkinActiveEquivFin 2 d2_m).symm (d2_emb i))
          ((cvmGalerkinActiveEquivFin 2 d2_m).symm (d2_emb j))) := by
  rw [d2_headBasisActiveReal_eq_oneHotCols,
    oneHot_congr_apply (r := d2_r) (N := d2_N) d2_activeEquivFin
      (by norm_num [d2_r, d2_N, d2_m, d2_K])]
  exact (cvmCovRat_cast_eq_CvMCov (by norm_num [d2_m, d2_K])
    ((cvmGalerkinActiveEquivFin 2 d2_m).symm (d2_emb i))
    ((cvmGalerkinActiveEquivFin 2 d2_m).symm (d2_emb j))).symm

/-- **The extraction bridge.** The honest real head covariance `Vᵀ C V` is exactly
the stored rational 32×32 block cast to ℝ. -/
theorem d2_headCovRaw_eq_MR : d2_headCovRaw = MR := by
  ext i j
  change ((d2_headBasisActiveRealᵀ * cvmGalerkinActiveCovMatrix 2 d2_m * d2_headBasisActiveReal)
      i j) = (d2_headCovData.map (algebraMap ℚ ℝ)) i j
  rw [d2_headCovData_eq_comp]
  change ((d2_headBasisActiveRealᵀ * cvmGalerkinActiveCovMatrix 2 d2_m * d2_headBasisActiveReal)
      i j) = algebraMap ℚ ℝ (d2_headCovComp i j)
  unfold d2_headCovComp
  exact d2_headCovRaw_entry i j

end SteinGate
