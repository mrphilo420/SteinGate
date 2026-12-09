/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Joint Gaussianity of a finite tuple of Gaussian KL coordinates

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, joint
Gaussianity of the KL coordinates via Cramér–Wold — the finite-dimensional assembly step.
`CvMLimitApproxProjectionGaussian.lean` already closes the arbitrary-`f` scalar projection
`⟪Ĝ,f⟫ ~ gaussianReal 0 ⟪T_d f,f⟫` for *every* `f : Lp ℝ 2 μ`, with no finite-`K`
approximation, limits, or Fubini bookkeeping left anywhere in that argument. This file is
pure finite-dimensional linear algebra on top of it: fix a finite set `S` of KL indices,
package the coordinates `(cvmLimitHatKLCoord μ p)_{p ∈ S}` as a single
`EuclideanSpace ℝ S`-valued map, and show its law is exactly the diagonal multivariate
Gaussian `N(0, diag(eigVal))`.

## Route

For `t : EuclideanSpace ℝ S`, the directional projection `⟪(Y_p)_{p∈S}, t⟫` is *exactly*
(pointwise, for every `ω`, via bilinearity of the finite-dimensional inner product) equal
to `⟪Ĝ, f_t⟫` for `f_t := ∑_{p∈S} t_p • eigVec μ p`. Feeding this identity into
`cvmLimitHatCoord_map_eq_gaussianReal` gives the exact law of every directional projection;
simplifying its variance `⟪T_d f_t, f_t⟫` via the eigenvalue equation
(`eigVec_eigenvector_eq`) and orthonormality (`eigVec_orthonormal`,
`orthonormal_iff_ite`) collapses the double sum to `∑_p t_p² λ_p = t ⬝ᵥ diag(λ) *ᵥ t`.
`CvMKLJointGaussian.law_eq_multivariateGaussian_of_forall_map_inner` then assembles the
joint law from these one-dimensional projections.

The one wrinkle: `law_eq_multivariateGaussian_of_forall_map_inner` needs a genuinely
`Measurable` (not just `AEStronglyMeasurable`) vector map, while `cvmLimitHatKLCoord`
(built from the a.e.-only `cvmLimitHatLp`) is only `AEStronglyMeasurable`. This is bridged
by working with the `AEStronglyMeasurable.mk` measurable representative and transporting
the final pushforward-measure equality back to the original vector via `Measure.map_congr`
— entirely standard, and needed nowhere else in this file's actual analysis.

## What this closes

* **`cvmLimitHatKLVector`** — the finite KL-vector map `ω ↦ (Y_p(ω))_{p∈S}`.
* **`cvmKLDiagMatrix`**, **`cvmKLDiagMatrix_posSemidef`** — the target diagonal covariance
  matrix and its positive-semidefiniteness.
* **`cvmLimitHatKLVector_inner_eq`** — item 1: the exact (pointwise) directional identity.
* **`cvmLimitHatCoord_inner_eigVec_sum_sq`** — item 2: the variance simplification.
* **`cvmLimitHatKLVector_map_eq_multivariateGaussian`** — **the headline result**: the
  finite KL vector's law is exactly `multivariateGaussian 0 (diag(eigVal))`.

## What remains open

Normalizing to `Z_p = λ_p^{-1/2} Y_p`, establishing mutual independence of the normalized
family, and the kernel-support prerequisite for the weighted-chi-square Parseval identity
are all separate, not-yet-started follow-up files.
-/
import Mathlib
import SteinGate.CvM.CvMLimitApproxProjectionGaussian
import SteinGate.CvM.CvMKLJointGaussian
import SteinGate.CvM.CvMKLCoordCovariance
import SteinGate.CvM.CvMKLSummabilityFull

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace Matrix

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **The finite KL-vector map.** `ω ↦ (⟪Ĝ(ω), e_p⟫)_{p ∈ S}`, packaged as an
`EuclideanSpace ℝ S`-valued function, for a finite index set `S : Finset (CvMKLIndex μ)`
(the `Finset` subtype avoids duplicate indices). -/
noncomputable def cvmLimitHatKLVector (S : Finset (CvMKLIndex μ)) (ω : CvMIndex d → ℝ) :
    EuclideanSpace ℝ S :=
  (EuclideanSpace.equiv S ℝ).symm (fun p : S => cvmLimitHatKLCoord μ (p : CvMKLIndex μ) ω)

theorem cvmLimitHatKLVector_apply (S : Finset (CvMKLIndex μ)) (ω : CvMIndex d → ℝ) (p : S) :
    cvmLimitHatKLVector μ S ω p = cvmLimitHatKLCoord μ (p : CvMKLIndex μ) ω := by
  simp [cvmLimitHatKLVector, EuclideanSpace.equiv]

/-- **The target diagonal covariance matrix.** `Σ_S = diag(eigVal μ p)_{p ∈ S}`. -/
noncomputable def cvmKLDiagMatrix (S : Finset (CvMKLIndex μ)) : Matrix S S ℝ :=
  Matrix.diagonal (fun p : S => eigVal μ (p : CvMKLIndex μ))

theorem cvmKLDiagMatrix_posSemidef (S : Finset (CvMKLIndex μ)) :
    (cvmKLDiagMatrix μ S).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun p => eigVal_nonneg μ (p : CvMKLIndex μ))

/-- **Item 1: the exact directional identity.** `⟪(Y_p)_{p∈S}, t⟫ = ⟪Ĝ, f_t⟫`, for
`f_t := ∑_{p∈S} t_p • e_p` — a pointwise identity for every `ω`, purely finite-dimensional
bilinearity, no measure theory. -/
theorem cvmLimitHatKLVector_inner_eq (S : Finset (CvMKLIndex μ)) (t : EuclideanSpace ℝ S)
    (ω : CvMIndex d → ℝ) :
    ⟪cvmLimitHatKLVector μ S ω, t⟫_ℝ =
      ⟪cvmLimitHatLp μ ω, ∑ p : S, t p • eigVec μ (p : CvMKLIndex μ)⟫_ℝ := by
  have hL : ⟪cvmLimitHatKLVector μ S ω, t⟫_ℝ =
      ∑ p : S, t p * cvmLimitHatKLVector μ S ω p := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hL, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_smul_right, cvmLimitHatKLVector_apply]
  rfl

/-- **Item 2: the variance simplification.** `⟪T_d f_t, f_t⟫ = ∑_{p∈S} t_p² λ_p = t ⬝ᵥ
Σ_S *ᵥ t`, via the eigenvalue equation and orthonormality. -/
theorem cvmLimitHatCoord_inner_eigVec_sum_sq (S : Finset (CvMKLIndex μ)) (t : EuclideanSpace ℝ S) :
    ⟪cvmCovOperator μ (∑ p : S, t p • eigVec μ (p : CvMKLIndex μ)),
        ∑ p : S, t p • eigVec μ (p : CvMKLIndex μ)⟫_ℝ =
      t ⬝ᵥ cvmKLDiagMatrix μ S *ᵥ t := by
  have hTf : cvmCovOperator μ (∑ p : S, t p • eigVec μ (p : CvMKLIndex μ)) =
      ∑ p : S, (t p * eigVal μ (p : CvMKLIndex μ)) • eigVec μ (p : CvMKLIndex μ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, eigVec_eigenvector_eq, smul_smul]
  rw [hTf, sum_inner]
  have hcollapse : ∀ p : S,
      ⟪(t p * eigVal μ (p : CvMKLIndex μ)) • eigVec μ (p : CvMKLIndex μ),
          ∑ q : S, t q • eigVec μ (q : CvMKLIndex μ)⟫_ℝ =
        t p * eigVal μ (p : CvMKLIndex μ) * t p := by
    intro p
    rw [real_inner_smul_left, inner_sum]
    have hstep : ∀ q : S, ⟪eigVec μ (p : CvMKLIndex μ), t q • eigVec μ (q : CvMKLIndex μ)⟫_ℝ =
        if p = q then t p else 0 := by
      intro q
      rw [real_inner_smul_right, orthonormal_iff_ite.mp (eigVec_orthonormal μ)]
      rcases eq_or_ne p q with h | h
      · simp [h]
      · have : (p : CvMKLIndex μ) ≠ (q : CvMKLIndex μ) := fun hc => h (Subtype.ext hc)
        simp [this, h]
    rw [Finset.sum_congr rfl fun q _ => hstep q]
    simp
  rw [Finset.sum_congr rfl fun p _ => hcollapse p]
  have hRHS : t ⬝ᵥ cvmKLDiagMatrix μ S *ᵥ t = ∑ p : S, t p * (eigVal μ (p : CvMKLIndex μ) * t p) := by
    unfold cvmKLDiagMatrix
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [hRHS]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The headline result: the finite KL vector's law is exactly the diagonal
multivariate Gaussian.** Assembled from `cvmLimitHatCoord_map_eq_gaussianReal` (the
already-closed arbitrary-`f` scalar projection), the two finite-dimensional identities
above, and the static Cramér–Wold device
(`CvMKLJointGaussian.law_eq_multivariateGaussian_of_forall_map_inner`). -/
theorem cvmLimitHatKLVector_map_eq_multivariateGaussian {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) :
    (cvmLimitProcess d).map (cvmLimitHatKLVector μ S) =
      multivariateGaussian 0 (cvmKLDiagMatrix μ S) := by
  classical
  have hXae : AEStronglyMeasurable (cvmLimitHatKLVector μ S) (cvmLimitProcess d) := by
    have hAEm : AEMeasurable (fun ω : CvMIndex d → ℝ => fun p : S => cvmLimitHatKLCoord μ (p : CvMKLIndex μ) ω)
        (cvmLimitProcess d) :=
      AEMeasurable.of_eval
        (fun p => (aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd)
          (p : CvMKLIndex μ)).aemeasurable)
    have hcomp : AEMeasurable (cvmLimitHatKLVector μ S) (cvmLimitProcess d) :=
      ((EuclideanSpace.equiv S ℝ).symm.continuous.measurable).comp_aemeasurable hAEm
    exact hcomp.aestronglyMeasurable
  set Xmk := hXae.mk (cvmLimitHatKLVector μ S) with hXmkdef
  have hXmkMeas : Measurable Xmk := hXae.measurable_mk
  have hae : cvmLimitHatKLVector μ S =ᵐ[cvmLimitProcess d] Xmk := hXae.ae_eq_mk
  have hmapeq : (cvmLimitProcess d).map Xmk = multivariateGaussian 0 (cvmKLDiagMatrix μ S) := by
    apply law_eq_multivariateGaussian_of_forall_map_inner (cvmLimitProcess d)
      (cvmKLDiagMatrix_posSemidef μ S) Xmk hXmkMeas
    intro t
    have hcong : (fun ω : CvMIndex d → ℝ => ⟪Xmk ω, t⟫_ℝ) =ᵐ[cvmLimitProcess d]
        (fun ω => ⟪cvmLimitHatKLVector μ S ω, t⟫_ℝ) := by
      filter_upwards [hae] with ω hω
      rw [← hω]
    rw [Measure.map_congr hcong]
    have heq2 : (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatKLVector μ S ω, t⟫_ℝ) =
        fun ω => ⟪cvmLimitHatLp μ ω, ∑ p : S, t p • eigVec μ (p : CvMKLIndex μ)⟫_ℝ :=
      funext (cvmLimitHatKLVector_inner_eq μ S t)
    rw [heq2, cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd)
      (∑ p : S, t p • eigVec μ (p : CvMKLIndex μ))]
    rw [cvmLimitHatCoord_inner_eigVec_sum_sq μ S t]
  exact (Measure.map_congr hae).trans hmapeq

end SteinGate
