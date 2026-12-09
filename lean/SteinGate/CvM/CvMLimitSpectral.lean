/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Spectral Representation and Self-Adjointness of the CvM Covariance Operator

This file defines the integral operator associated with the covariance kernel `CvMCov`
on `CvMIndex d` and proves the symmetry of the kernel, establishing the algebraic
foundation for the self-adjointness of the operator.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-- Discrete measurable space instance for `Corner d`. -/
noncomputable instance (d : ℕ) : MeasurableSpace (Corner d) :=
  MeasurableSpace.pi

/-- Canonical measurable space instance for `CvMIndex d`. -/
noncomputable instance (d : ℕ) : MeasurableSpace (CvMIndex d) :=
  Prod.instMeasurableSpace

/-- The integral operator associated with the covariance kernel `CvMCov` on functions on `CvMIndex d`,
    with respect to a given measure `μ`. -/
noncomputable def cvmIntegralOperator {d : ℕ} (μ : Measure (CvMIndex d)) (f : CvMIndex d → ℝ) (j : CvMIndex d) : ℝ :=
  ∫ l, CvMCov j l * f l ∂μ

/-- Symmetry of `crossFactorPair` under swapping its arguments. -/
lemma crossFactorPair_symm (cA cB : Bool) (pA pB : ℝ) :
    crossFactorPair cA cB pA pB = crossFactorPair cB cA pB pA := by
  unfold crossFactorPair
  rcases Bool.eq_false_or_eq_true cA with hA | hA <;>
    rcases Bool.eq_false_or_eq_true cB with hB | hB <;>
    simp [hA, hB, max_comm, min_comm]

/-- Symmetry of `crossPairProb` under swapping both corner/point pairs. -/
theorem crossPairProb_symm {d : ℕ} (c1 c2 : Corner d) (pt1 pt2 : Fin d → ℝ) :
    crossPairProb c1 c2 pt1 pt2 = crossPairProb c2 c1 pt2 pt1 := by
  unfold crossPairProb
  apply Finset.prod_congr rfl
  intro k _
  exact crossFactorPair_symm (c1 k) (c2 k) (pt1 k) (pt2 k)

/-- Proves that `CvMCov` is symmetric in its arguments. This is the kernel-level symmetric property
    that corresponds to the self-adjointness of the integral operator. -/
theorem cvmCov_symmetric {d : ℕ} (j l : CvMIndex d) : CvMCov j l = CvMCov l j := by
  unfold CvMCov
  rw [crossPairProb_symm j.1 l.1 j.pt l.pt]
  ring

/-- Symmetry (self-adjointness in the L^2 sense) of the integral operator `cvmIntegralOperator`.
    This proves that for any integrable functions `f` and `g`, the inner product of `T_K(f)` with `g`
    equals the inner product of `f` with `T_K(g)`. -/
theorem cvmIntegralOperator_symmetric {d : ℕ} (μ : Measure (CvMIndex d)) [SigmaFinite μ]
    (f g : CvMIndex d → ℝ)
    (h_joint : Integrable (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2 * f p.2 * g p.1) (μ.prod μ)) :
    ∫ j, (cvmIntegralOperator μ f j) * g j ∂μ = ∫ l, f l * (cvmIntegralOperator μ g l) ∂μ := by
  unfold cvmIntegralOperator
  have hLHS : (∫ j, (∫ l, CvMCov j l * f l ∂μ) * g j ∂μ) =
      ∫ j, ∫ l, CvMCov j l * f l * g j ∂μ ∂μ := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun j => ?_)
    dsimp only
    rw [← integral_mul_const]
  have hRHS : (∫ l, f l * (∫ j, CvMCov l j * g j ∂μ) ∂μ) =
      ∫ l, ∫ j, f l * (CvMCov l j * g j) ∂μ ∂μ := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun l => ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hLHS, hRHS]
  rw [integral_integral_swap h_joint]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun l => ?_)
  dsimp only
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun j => ?_)
  dsimp only
  rw [cvmCov_symmetric j l]
  ring

/-- Shorthand for the L^2 space over real numbers with respect to μ. -/
noncomputable abbrev L2 {d : ℕ} (μ : Measure (CvMIndex d)) :=
  Lp ℝ (2 : ENNReal) μ

/-- Predicate characterizing self-adjoint continuous linear operators on the L^2 space. -/
def IsSelfAdjointOperator {d : ℕ} (μ : Measure (CvMIndex d)) [SigmaFinite μ]
    (T : L2 μ →L[ℝ] L2 μ) : Prop :=
  ∀ f g : L2 μ, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ

/-- Non-negativity of eigenvalues for a positive semidefinite self-adjoint operator on L^2. -/
theorem cvmIntegralOperator_nonneg_eigenvalues {d : ℕ} (μ : Measure (CvMIndex d)) [SigmaFinite μ]
    (T : L2 μ →L[ℝ] L2 μ) (_ : IsSelfAdjointOperator μ T)
    (h_pos : ∀ f : L2 μ, 0 ≤ ⟪T f, f⟫_ℝ) (eigVal : ℝ) (f : L2 μ) (hf : f ≠ 0)
    (h_eigen : T f = eigVal • f) : 0 ≤ eigVal := by
  have h1 : 0 ≤ ⟪T f, f⟫_ℝ := h_pos f
  rw [h_eigen] at h1
  rw [real_inner_smul_left] at h1
  have h2 : 0 < ⟪f, f⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    have h_ne : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    exact sq_pos_of_ne_zero h_ne
  nlinarith

end SteinGate
