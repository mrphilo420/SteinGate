/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# `CvMKLIndex (cvmIndexMeasure d)` is nonempty, via the explicit all-ones odd mode

**Plan-id:** general-*d* origin-invariant CvM dependency ledger. Lifts the explicit
kernel-level tensor eigenfunction theorem (`CvMEigenTensorGeneralD.lean`'s
`cvmEigTensor_eigen_eq`, applied at the all-ones odd multi-index `kOne`) up to a genuine
`Lp`-operator-level eigenvector of `cvmCovOperator (cvmIndexMeasure d)`, closing the one
missing prerequisite (`Nonempty (CvMKLIndex μ)`) for the WP6 Gaussian-KL expansion. Kept as
a `theorem`, not a global `instance`, since it depends on `hd : 1 ≤ d` — the `d = 0`
covariance operator is degenerate (`Fin 0` has no odd mode).

## Route

1. `kOne := fun _ : Fin d => (1 : ℕ+)` — the all-ones odd multi-index.
2. `cvmEigTensorOneBCF` — `cvmEigTensor (fun _ => 1)`, packaged as a bounded continuous
   function on the compact space `CvMIndex d` (finite-product continuity: `Corner d` is
   discrete, each coordinate factor is a continuous `sin`).
3. `cvmEigTensorOneLp` — embedded into `Lp ℝ 2 (cvmIndexMeasure d)` via
   `BoundedContinuousFunction.toLp`.
4. `cvmEigTensorOneLp_ne_zero` — via the normalization identity
   `∫ (cvmEigTensorOne)² dν_d = 1` (`cvmIndexMeasure_integral_prod_eq_prod`, each 1-D factor
   `∫₀¹ 2 sin²(πy) dy = 1` via the double-angle identity and `intervalIntegral.integral_cos`),
   not from a single pointwise nonzero value (`Lp` equality is a.e. equality).
5. `cvmCovOperator_eigTensorOne_eq` — `cvmCovOperator ν_d (cvmEigTensorOneLp d) =
   tensorEigenval d kOne • cvmEigTensorOneLp d`, via the existing `cvmCovOperator_eq_toLp_comp`
   factorization: first the `BCF`-level equality (extensionality + `cvmEigTensor_eigen_eq`),
   then `BoundedContinuousFunction.toLp`'s linearity.
6. `cvmCovOperator_hasEigenvalue_tensorOne` — via `Module.End.hasEigenvalue_of_hasEigenvector`.
7. `cvmKLIndex_nonempty` — the finite-dimensionality of the (nonzero-eigenvalue) eigenspace is
   already established generically (`cvmCovOperator_finiteDimensional_eigenspace`); combined
   with the eigenspace being nontrivial (it contains `cvmEigTensorOneLp d ≠ 0`), `finrank > 0`
   (`Module.finrank_pos`), giving a genuine index `⟨⟨tensorEigenval d kOne, ...⟩, ⟨0, ...⟩⟩ :
   CvMKLIndex (cvmIndexMeasure d)`.
-/
import Mathlib
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMKLEnumeration
import SteinGate.CvM.CvMCovOperatorCompact

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Real SteinGate
open scoped BoundedContinuousFunction

variable {d : ℕ}

/-! ## The all-ones odd multi-index -/

/-- The all-ones multi-index — trivially odd in every coordinate. -/
def kOne (d : ℕ) : Fin d → ℕ+ := fun _ => 1

theorem kOne_odd (d : ℕ) : ∀ i, Odd ((kOne d i : ℕ)) := fun _ => by
  unfold kOne; norm_num

/-! ## The continuous tensor function and its `Lp` embedding -/

theorem continuous_cvmEigTensor (k : Fin d → ℕ) : Continuous (cvmEigTensor (d := d) k) := by
  unfold cvmEigTensor
  apply continuous_finsetProd
  intro i _
  show Continuous (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
    cvmEig1 (l.1 i) (k i) (l.2 i : ℝ))
  rw [continuous_prod_of_discrete_left (α := Corner d)]
  intro c
  have hcont1 : Continuous (fun x : ℝ => cvmEig1 (c i) (k i) x) := by
    unfold cvmEig1
    fun_prop
  exact hcont1.comp (continuous_subtype_val.comp (continuous_apply i))

/-- **`cvmEigTensor (fun _ => 1)`, packaged as a bounded continuous function** on the compact
space `CvMIndex d`. -/
noncomputable def cvmEigTensorOneBCF (d : ℕ) : CvMIndex d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨cvmEigTensor (fun i : Fin d => ((kOne d) i : ℕ)), continuous_cvmEigTensor _⟩

theorem cvmEigTensorOneBCF_apply (l : CvMIndex d) :
    cvmEigTensorOneBCF d l = cvmEigTensor (fun i : Fin d => ((kOne d) i : ℕ)) l := rfl

/-- **The `Lp` embedding.** -/
noncomputable def cvmEigTensorOneLp (d : ℕ) : Lp ℝ (2 : ENNReal) (cvmIndexMeasure d) :=
  BoundedContinuousFunction.toLp (2 : ENNReal) (cvmIndexMeasure d) ℝ (cvmEigTensorOneBCF d)

theorem cvmEigTensorOneLp_coeFn (d : ℕ) :
    (cvmEigTensorOneLp d : CvMIndex d → ℝ) =ᵐ[cvmIndexMeasure d] cvmEigTensorOneBCF d :=
  BoundedContinuousFunction.coeFn_toLp (2 : ENNReal) (cvmIndexMeasure d) ℝ (cvmEigTensorOneBCF d)

/-! ## Normalization: `∫ (cvmEigTensorOne)² dν_d = 1` -/

private theorem integral_sq_cvmEig1 (c : Bool) :
    ∫ y in (0:ℝ)..1, (cvmEig1 c 1 y) ^ 2 = 1 := by
  have heq : ∀ y : ℝ, (cvmEig1 c 1 y) ^ 2 = 1 - Real.cos (2 * π * y) := by
    intro y
    unfold cvmEig1
    have hsq : ((if c then (-1:ℝ) else 1)) ^ 2 = 1 := by rcases c <;> norm_num
    rw [mul_pow, mul_pow, hsq, one_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Nat.cast_one, one_mul, Real.sin_sq_eq_half_sub,
      show (2:ℝ) * (π * y) = 2 * π * y from by ring]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hne : (2 * π : ℝ) ≠ 0 := by positivity
  have hcos_eq : (fun y : ℝ => Real.cos (2 * π * y)) = (fun y => Real.cos ((2 * π) * y)) := rfl
  rw [hcos_eq, intervalIntegral.integral_comp_mul_left (c := 2 * π) Real.cos hne]
  rw [integral_cos, mul_one, mul_zero, Real.sin_zero, Real.sin_two_pi, sub_zero]
  norm_num

theorem cvmEigTensorOneLp_norm_sq (d : ℕ) :
    ∫ l, (cvmEigTensorOneBCF d l) ^ 2 ∂(cvmIndexMeasure d) = 1 := by
  have hpt : ∀ l : CvMIndex d, (cvmEigTensorOneBCF d l) ^ 2
      = ∏ i : Fin d, (cvmEig1 (l.1 i) ((kOne d) i : ℕ) (l.pt i)) ^ 2 := by
    intro l
    rw [cvmEigTensorOneBCF_apply]
    unfold cvmEigTensor
    rw [← Finset.prod_pow]
  simp_rw [hpt]
  rw [cvmIndexMeasure_integral_prod_eq_prod
    (fun i c x => (cvmEig1 c ((kOne d) i : ℕ) x) ^ 2)
    (fun i c => by unfold cvmEig1; fun_prop)]
  apply Finset.prod_eq_one
  intro i _
  have hi : ((kOne d) i : ℕ) = 1 := rfl
  rw [hi, integral_sq_cvmEig1 false, integral_sq_cvmEig1 true]
  norm_num

theorem cvmEigTensorOneLp_ne_zero (hd : 1 ≤ d) : cvmEigTensorOneLp d ≠ 0 := by
  intro hzero
  have hnorm : ‖cvmEigTensorOneLp d‖ ^ 2 = 0 := by rw [hzero]; simp
  have hnormeq : ‖cvmEigTensorOneLp d‖ ^ 2
      = ∫ l, (cvmEigTensorOneBCF d l) ^ 2 ∂(cvmIndexMeasure d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cvmEigTensorOneLp_coeFn d] with l hl
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hl]; ring
  rw [hnormeq, cvmEigTensorOneLp_norm_sq] at hnorm
  norm_num at hnorm

/-! ## The operator eigen-equation -/

theorem cvmCovOperatorBCF_eigTensorOne_eq (d : ℕ) (hd : 1 ≤ d) :
    cvmCovOperatorBCF (cvmIndexMeasure d) (cvmEigTensorOneLp d)
      = tensorEigenval d (kOne d) • cvmEigTensorOneBCF d := by
  ext j
  simp only [cvmCovOperatorBCF_apply, BoundedContinuousFunction.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hfun : (⇑(cvmEigTensorOneLp d) : CvMIndex d → ℝ) =ᵐ[cvmIndexMeasure d]
      (fun l => cvmEigTensor (fun i : Fin d => ((kOne d) i : ℕ)) l) := by
    filter_upwards [cvmEigTensorOneLp_coeFn d] with l hl
    rw [hl, cvmEigTensorOneBCF_apply]
  rw [show cvmIntegralOperator (cvmIndexMeasure d) (⇑(cvmEigTensorOneLp d)) j
      = cvmIntegralOperator (cvmIndexMeasure d)
          (fun l => cvmEigTensor (fun i : Fin d => ((kOne d) i : ℕ)) l) j from by
    unfold cvmIntegralOperator
    exact integral_congr_ae (hfun.mono (fun l hl => by simp only [hl]))]
  rw [cvmEigTensor_eigen_eq hd (kOne d) (kOne_odd d) j, cvmEigTensorOneBCF_apply]

theorem cvmCovOperator_eigTensorOne_eq (hd : 1 ≤ d) :
    cvmCovOperator (cvmIndexMeasure d) (cvmEigTensorOneLp d)
      = tensorEigenval d (kOne d) • cvmEigTensorOneLp d := by
  rw [cvmCovOperator_eq_toLp_comp, cvmCovOperatorBCF_eigTensorOne_eq d hd]
  unfold cvmEigTensorOneLp
  rw [map_smul]

theorem cvmCovOperator_hasEigenvalue_tensorOne (hd : 1 ≤ d) :
    Module.End.HasEigenvalue
      (cvmCovOperator (cvmIndexMeasure d) : Module.End ℝ (Lp ℝ (2 : ENNReal) (cvmIndexMeasure d)))
      (tensorEigenval d (kOne d)) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (cvmCovOperator_eigTensorOne_eq hd),
        cvmEigTensorOneLp_ne_zero hd⟩)

/-! ## The headline result -/

/-- **`CvMKLIndex (cvmIndexMeasure d)` is nonempty**, for `d ≥ 1`. Kept as a `theorem`, not a
global `instance`, since it genuinely depends on `hd`. -/
theorem cvmKLIndex_nonempty (hd : 1 ≤ d) : Nonempty (CvMKLIndex (cvmIndexMeasure d)) := by
  set a := tensorEigenval d (kOne d) with hadef
  have haux : a ≠ 0 ∧ Module.End.HasEigenvalue
      (cvmCovOperator (cvmIndexMeasure d) : Module.End ℝ (Lp ℝ (2 : ENNReal) (cvmIndexMeasure d))) a :=
    ⟨(tensorEigenval_pos d (kOne d)).ne', cvmCovOperator_hasEigenvalue_tensorOne hd⟩
  have hfd := cvmCovOperator_finiteDimensional_eigenspace (cvmIndexMeasure d) a haux.1
  have hmem : cvmEigTensorOneLp d ∈ Module.End.eigenspace
      (cvmCovOperator (cvmIndexMeasure d) : Module.End ℝ (Lp ℝ (2 : ENNReal) (cvmIndexMeasure d))) a :=
    Module.End.mem_eigenspace_iff.mpr (cvmCovOperator_eigTensorOne_eq hd)
  have hntriv : Nontrivial ↥(Module.End.eigenspace
      (cvmCovOperator (cvmIndexMeasure d) :
        Module.End ℝ (Lp ℝ (2 : ENNReal) (cvmIndexMeasure d))) a) :=
    ⟨⟨cvmEigTensorOneLp d, hmem⟩, ⟨0, Submodule.zero_mem _⟩, fun heq =>
      cvmEigTensorOneLp_ne_zero hd (congrArg Subtype.val heq)⟩
  have hpos : 0 < Module.finrank ℝ ↥(Module.End.eigenspace
      (cvmCovOperator (cvmIndexMeasure d) :
        Module.End ℝ (Lp ℝ (2 : ENNReal) (cvmIndexMeasure d))) a) :=
    Module.finrank_pos
  exact ⟨⟨⟨a, haux⟩, ⟨0, hpos⟩⟩⟩

end SteinGate
