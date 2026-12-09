/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Concrete `d=2, K=3` certificate (ledger item 12.22c3, B1 resolution)

**Plan-id:** SB-P11-GALERKIN-D2K3-CERT.

**The `(d,J)` decision.** The library's step-basis API is hard-wired to the mesh
`m = 4^K` (`fixedNet d (4^K)`, `cvmStepBasis μ K`, `cvmGalerkinRatMatrixFin d m`).
Under that convention `(d,K) = (2,3)` means

`m = 4^3 = 64`, `N = 2^2 · m^2 = 16384`, head rank `r = 32`.

The ledger's "256×256 matrix / 256×32 head basis" corresponds to `m = 2^J = 8`
(`N = 4 · 8² = 256`), which the current `4^K` machinery cannot express: it would
require a general-`m` step basis and a re-derivation of the Haar projection layer.
That variant is therefore re-scoped as a separate grid-generalisation item; this
file closes the definitional `m = 4^K` specialization.

**Parameters.** `d = 2`, `K = 3`, `m = 64`, `N = 16384`, `r = 32`.

**What this file supplies.**

✔ `d2K3_N_eq` — the active grid size is `16384`.
✔ `d2K3_headBasisFin_orthonormal` — `Vᵀ V = I_32` on `Fin 16384`.
✔ `d2K3_verifyOrthonormal` — the rational checker accepts the basis.
✔ `d2K3_residualTraceRat_eq` — the residual trace identity in `ℚ`.
✔ `d2K3_residualTraceRat_cast` — soundness in `ℝ`.
✔ `cvmCovOperator_stepBasis_inner_d2K3` — the `d=2, K=3` specialization of the
  generic closed form `cvmCovOperator_stepBasis_inner_eq_active_closed_form`.

**Definitions.** `d2K3_covMatrix` (the exact rational `16384×16384` covariance
matrix), `d2K3_headBasisFin`, `d2K3_residualTraceRat`, `d2K3_headBasisFinReal`.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinRationalMatrix
import SteinGate.CvM.CvMGalerkinRationalHead
import SteinGate.CvM.CvMGalerkinHeadDiagonalization
import SteinGate.CvM.CvMCellIntegralCovAssembly

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal Classical InnerProductSpace

/-! ## §1 Concrete parameters -/

/-- The Galerkin level `K = 3`. -/
def d2K3_K : ℕ := 3

/-- The mesh parameter `m = 4^K = 64`. -/
def d2K3_m : ℕ := 4 ^ d2K3_K

/-- The active grid size `N = 2^d · m^d = 4 · 64² = 16384`. -/
def d2K3_N : ℕ := 2 ^ 2 * d2K3_m ^ 2

/-- The head rank `r = 32`. -/
def d2K3_r : ℕ := 32

/-- The active grid size is `16384`. -/
theorem d2K3_N_eq : d2K3_N = 16384 := by norm_num [d2K3_N, d2K3_m, d2K3_K]

/-- The head rank is positive. -/
theorem d2K3_r_pos : 0 < d2K3_r := by norm_num [d2K3_r]

/-- The head rank fits in the active grid. -/
theorem d2K3_r_le_N : d2K3_r ≤ d2K3_N := by norm_num [d2K3_r, d2K3_N, d2K3_m, d2K3_K]

/-! ## §2 Head basis on `Fin 16384` -/

/-- The concrete head basis: the partial identity selecting the first `r` standard
basis vectors out of the `N`-dimensional active-grid space. -/
def d2K3_headBasisFin : Matrix (Fin d2K3_N) (Fin d2K3_r) ℚ :=
  fun i j => if i.val = j.val then 1 else 0

/-- **Orthonormality:** `Vᵀ V = I_32` on `Fin 16384`. -/
theorem d2K3_headBasisFin_orthonormal : d2K3_headBasisFinᵀ * d2K3_headBasisFin = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, d2K3_headBasisFin, Matrix.one_apply]
  have hrN : d2K3_r ≤ d2K3_N := d2K3_r_le_N
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    let w : Fin d2K3_N := ⟨j.val, j.isLt.trans_le hrN⟩
    have hwv : w.val = j.val := rfl
    have hwf :
        (if w.val = j.val then (1:ℚ) else 0) * (if w.val = j.val then (1:ℚ) else 0) = 1 := by
      rw [ite_eq_left hwv]; ring
    have h0 : ∀ b ∈ (Finset.univ : Finset (Fin d2K3_N)), b ≠ w →
        (if b.val = j.val then (1:ℚ) else 0) * (if b.val = j.val then (1:ℚ) else 0) = 0 := by
      intro b _ hbne
      by_cases hb : b.val = j.val
      · exact (hbne (Fin.val_injective (hb.trans hwv.symm))).elim
      · rw [ite_eq_right hb]; ring
    have h1 : w ∉ (Finset.univ : Finset (Fin d2K3_N)) →
        (if w.val = j.val then (1:ℚ) else 0) * (if w.val = j.val then (1:ℚ) else 0) = 0 :=
      fun h => (h (Finset.mem_univ _)).elim
    have hsum := Finset.sum_eq_single w h0 h1
    exact hsum.trans hwf
  · rw [ite_eq_right hjk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hij : i.val = j.val
    · have hne_val : j.val ≠ k.val := fun h => hjk (Fin.val_injective h)
      have hik : i.val ≠ k.val := fun h => hne_val (hij.symm.trans h)
      simp only [ite_eq_left hij, ite_eq_right hik, mul_zero]
    · simp only [ite_eq_right hij, zero_mul]

private lemma decide_eq_true_of_eq {p : Prop} (d : Decidable p) (hp : p) :
    @decide p d = true := by
  cases d with
  | isFalse h => exact (h hp).elim
  | isTrue _ => rfl

private theorem verifyOrthonormalRat_eq_true_of_eq {n rk : ℕ}
    (V : Matrix (Fin n) (Fin rk) ℚ) (h : Vᵀ * V = 1) :
    verifyOrthonormalRat V = true := by
  unfold verifyOrthonormalRat
  exact decide_eq_true_of_eq _ h

/-- `verifyOrthonormalRat` accepts the `Fin 16384` head basis. -/
theorem d2K3_verifyOrthonormal : verifyOrthonormalRat d2K3_headBasisFin = true :=
  verifyOrthonormalRat_eq_true_of_eq d2K3_headBasisFin d2K3_headBasisFin_orthonormal

/-! ## §3 Covariance matrix and residual trace -/

/-- The exact rational `16384×16384` covariance matrix for `d=2, m=64`. -/
noncomputable def d2K3_covMatrix : Matrix (Fin d2K3_N) (Fin d2K3_N) ℚ :=
  cvmGalerkinRatMatrixFin 2 d2K3_m

/-- The exact rational residual trace `τ = tr(C) − tr(Vᵀ C V)`. -/
noncomputable def d2K3_residualTraceRat : ℚ :=
  residualTraceRat d2K3_headBasisFin d2K3_covMatrix

/-- The residual trace unfolds to the difference of traces. -/
theorem d2K3_residualTraceRat_eq :
    d2K3_residualTraceRat =
      d2K3_covMatrix.trace - (d2K3_headBasisFinᵀ * d2K3_covMatrix * d2K3_headBasisFin).trace :=
  rfl

/-! ## §4 Head basis cast to `ℝ` -/

/-- The head basis cast to `ℝ`. -/
noncomputable def d2K3_headBasisFinReal : Matrix (Fin d2K3_N) (Fin d2K3_r) ℝ :=
  d2K3_headBasisFin.map (Rat.castHom ℝ : ℚ →+* ℝ)

/-- Soundness: the rational residual trace equals the honest real-valued trace residual. -/
theorem d2K3_residualTraceRat_cast :
    ((d2K3_residualTraceRat : ℚ) : ℝ)
      = ((d2K3_covMatrix.map (Rat.castHom ℝ : ℚ →+* ℝ))
          * (1 - d2K3_headBasisFinReal * d2K3_headBasisFinRealᵀ)).trace :=
  residualTraceRat_cast d2K3_headBasisFin d2K3_covMatrix

/-! ## §5 The `d=2, K=3` closed-form specialization -/

set_option maxRecDepth 8000 in
/-- **The `d=2, K=3` closed form.** The step-basis covariance inner product at every pair of
active-grid points is the product of the per-axis closed forms, with the `(1/4^2)` fiber
factor. This is `cvmCovOperator_stepBasis_inner_eq_active_closed_form` at `d=2`, `K=3`
(`m = 64`). -/
theorem cvmCovOperator_stepBasis_inner_d2K3 (cA cB : Corner 2) (rA rB : Fin 2 → Fin (4 ^ 3)) :
    ⟪cvmCovOperator (cvmIndexMeasure 2)
        (cvmStepBasis (cvmIndexMeasure 2) 3
          ⟨activeGridPoint (4^3) cA rA,
            activeGridPoint_mem_fixedNet 2 (4^3) (by positivity) cA rA⟩),
      cvmStepBasis (cvmIndexMeasure 2) 3
        ⟨activeGridPoint (4^3) cB rB,
          activeGridPoint_mem_fixedNet 2 (4^3) (by positivity) cB rB⟩⟫_ℝ =
      ((2 ^ 2 : ℝ)⁻¹ * (2 ^ 2 : ℝ)⁻¹) *
        (∏ k, cellIntegral_crossFactorPair (cA k) (cB k) (4^3) (rA k) (rB k) -
          (∏ k, cellIntegral_cornerCdf1 (cA k) (4^3) (rA k)) *
            (∏ k, cellIntegral_cornerCdf1 (cB k) (4^3) (rB k))) :=
  cvmCovOperator_stepBasis_inner_eq_active_closed_form (d := 2) (K := 3) (by norm_num) cA cB rA rB

end SteinGate
