/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Normalized Gaussian KL coordinates: a single canonical measurable representative

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
normalization step. `CvMKLJointGaussianFinal.lean`'s vector theorem bridged the
`Measurable`/`AEStronglyMeasurable` mismatch via an `AEStronglyMeasurable.mk` representative
built *fresh for each finite index set `S`* — fine for a single finite vector, but not
coherent across different `S`, which an infinite weighted series (`CvMKLWeightedChiSquare.
lean`) needs. This file instead fixes **one** canonical measurable representative per
coordinate `p : CvMKLIndex μ`, independent of any finite set, and builds everything —
including the finite-vector joint law — on top of it.

## Route

`cvmLimitHatKLCoordMeas p := (aestronglyMeasurable_cvmLimitHatKLCoord μ p).mk
(cvmLimitHatKLCoord μ p)` is genuinely `Measurable` (not just a.e.) and a.e. equal to the
raw coordinate, for *every* `p` simultaneously (each `p`'s representative is chosen once,
not re-derived per finite set). `cvmLimitHatKLStdCoord p := cvmLimitHatKLCoordMeas p /
√λ_p` is therefore itself genuinely `Measurable`, so `cvmLimitHatKLStdVector` built from it
is a genuinely `Measurable` vector map directly (via `measurable_pi_lambda`) — no
`AEStronglyMeasurable.mk` bridge is needed anywhere in this file. The scalar law
(`cvmLimitHatKLStdCoord_map_eq_gaussianReal`) transports through the a.e. identity via
`Measure.map_congr`, then reduces to exactly the same arbitrary-projection computation
`CvMKLJointGaussianFinal.lean` used. The finite-vector joint law
(`cvmLimitHatKLStdVector_map_eq_multivariateGaussian`) combines the (finitely many, hence
still simultaneously a.e.-valid) per-coordinate identities for `p ∈ S` and applies the
static Cramér–Wold device directly to the already-`Measurable` vector.

## What this closes

* **`eigVal_pos`** — every KL eigenvalue is strictly positive.
* **`cvmLimitHatKLCoordMeas`**, **`measurable_cvmLimitHatKLCoordMeas`**,
  **`cvmLimitHatKLCoordMeas_eq_ae`** — the canonical per-coordinate measurable
  representative.
* **`cvmLimitHatKLStdCoord`**, **`measurable_cvmLimitHatKLStdCoord`** — the normalized
  scalar coordinate, genuinely measurable.
* **`cvmLimitHatKLStdCoord_map_eq_gaussianReal`** — each `Z_p ~ N(0,1)`.
* **`cvmLimitHatKLStdVector`**, **`cvmLimitHatKLStdVector_map_eq_multivariateGaussian`** —
  **the headline result**: the finite normalized KL vector's law is exactly
  `multivariateGaussian 0 I`, with a genuinely-measurable vector map throughout.

## What remains open

Independence packaging (`iIndepFun`) for the normalized family is deliberately deferred —
the finite `N(0,I)` vector laws already contain the probabilistic substance the downstream
weighted-chi-square (Parseval) argument needs.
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

/-- **Every KL eigenvalue is strictly positive.** -/
theorem eigVal_pos (p : CvMKLIndex μ) : 0 < eigVal μ p :=
  (eigVal_nonneg μ p).lt_of_ne (Ne.symm (eigVal_ne_zero μ p))

theorem sqrt_eigVal_ne_zero (p : CvMKLIndex μ) : Real.sqrt (eigVal μ p) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (eigVal_pos μ p)

/-- **The canonical measurable representative of the raw KL coordinate.** Chosen once per
`p`, independent of any finite index set — the key design difference from
`CvMKLJointGaussianFinal.lean`'s per-`S` bridge. -/
noncomputable def cvmLimitHatKLCoordMeas {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) : (CvMIndex d → ℝ) → ℝ :=
  (aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd) p).mk (cvmLimitHatKLCoord μ p)

theorem measurable_cvmLimitHatKLCoordMeas {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) : Measurable (cvmLimitHatKLCoordMeas μ (hd := hd) p) :=
  (aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd) p).measurable_mk

theorem cvmLimitHatKLCoordMeas_eq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (p : CvMKLIndex μ) :
    cvmLimitHatKLCoordMeas μ (hd := hd) p =ᵐ[cvmLimitProcess d] cvmLimitHatKLCoord μ p :=
  (aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd) p).ae_eq_mk.symm

/-- **The normalized Gaussian KL coordinate.** `Z_p := Y_p^{meas} / √λ_p`, genuinely
measurable since `cvmLimitHatKLCoordMeas` is. -/
noncomputable def cvmLimitHatKLStdCoord {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) (ω : CvMIndex d → ℝ) : ℝ :=
  cvmLimitHatKLCoordMeas μ (hd := hd) p ω / Real.sqrt (eigVal μ p)

theorem measurable_cvmLimitHatKLStdCoord {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) : Measurable (cvmLimitHatKLStdCoord μ (hd := hd) p) :=
  (measurable_cvmLimitHatKLCoordMeas μ (hd := hd) p).div_const _

/-- **`Z_p` is a.e. equal to the exact-formula rescaling of the raw coordinate.** -/
theorem cvmLimitHatKLStdCoord_eq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (p : CvMKLIndex μ) :
    cvmLimitHatKLStdCoord μ (hd := hd) p =ᵐ[cvmLimitProcess d]
      fun ω => ⟪cvmLimitHatLp μ ω, (Real.sqrt (eigVal μ p))⁻¹ • eigVec μ p⟫_ℝ := by
  filter_upwards [cvmLimitHatKLCoordMeas_eq_ae μ (hd := hd) p] with ω hω
  unfold cvmLimitHatKLStdCoord
  rw [hω, real_inner_smul_right]
  unfold cvmLimitHatKLCoord
  ring

/-- **Each `Z_p` is standard normal.** -/
theorem cvmLimitHatKLStdCoord_map_eq_gaussianReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) :
    (cvmLimitProcess d).map (cvmLimitHatKLStdCoord μ (hd := hd) p) = gaussianReal 0 1 := by
  rw [Measure.map_congr (cvmLimitHatKLStdCoord_eq_ae μ (hd := hd) p),
    cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd) ((Real.sqrt (eigVal μ p))⁻¹ • eigVec μ p)]
  have hval : ⟪cvmCovOperator μ ((Real.sqrt (eigVal μ p))⁻¹ • eigVec μ p),
      (Real.sqrt (eigVal μ p))⁻¹ • eigVec μ p⟫_ℝ = 1 := by
    rw [map_smul, eigVec_eigenvector_eq, smul_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (eigVec_orthonormal μ).1 p]
    have hsq : Real.sqrt (eigVal μ p) ^ 2 = eigVal μ p := Real.sq_sqrt (eigVal_nonneg μ p)
    have hne : Real.sqrt (eigVal μ p) ≠ 0 := sqrt_eigVal_ne_zero μ p
    field_simp
    nlinarith [hsq]
  rw [hval]
  norm_num

/-- **The normalized finite KL-vector map.** `ω ↦ (Z_p(ω))_{p ∈ S}` — genuinely measurable
directly, built from the genuinely-measurable `cvmLimitHatKLStdCoord`. -/
noncomputable def cvmLimitHatKLStdVector {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) (ω : CvMIndex d → ℝ) : EuclideanSpace ℝ S :=
  (EuclideanSpace.equiv S ℝ).symm
    (fun p : S => cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ) ω)

theorem measurable_cvmLimitHatKLStdVector {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) : Measurable (cvmLimitHatKLStdVector μ (hd := hd) S) :=
  ((EuclideanSpace.equiv S ℝ).symm.continuous.measurable).comp
    (Measurable.of_eval (fun p => measurable_cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ)))

theorem cvmLimitHatKLStdVector_apply {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) (ω : CvMIndex d → ℝ) (p : S) :
    cvmLimitHatKLStdVector μ (hd := hd) S ω p =
      cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ) ω := by
  simp [cvmLimitHatKLStdVector, EuclideanSpace.equiv]

/-- **The target identity covariance matrix.** `Σ_std = diag(1,…,1)`. -/
noncomputable def cvmKLStdMatrix (S : Finset (CvMKLIndex μ)) : Matrix S S ℝ :=
  Matrix.diagonal (fun _ : S => (1 : ℝ))

theorem cvmKLStdMatrix_posSemidef (S : Finset (CvMKLIndex μ)) :
    (cvmKLStdMatrix μ S).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun _ => zero_le_one)

/-- **The finite `S`-indexed simultaneous a.e. identity.** For every `t`, the exact
directional identity `⟪(Z_p)_{p∈S}, t⟫ = ⟪Ĝ, f_t⟫` holds a.e. — the finite union (over
`S`) of the per-coordinate a.e. identities `cvmLimitHatKLStdCoord_eq_ae`. -/
theorem cvmLimitHatKLStdVector_inner_eq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) (t : EuclideanSpace ℝ S) :
    (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatKLStdVector μ (hd := hd) S ω, t⟫_ℝ) =ᵐ[cvmLimitProcess d]
      fun ω => ⟪cvmLimitHatLp μ ω,
        ∑ p : S, (t p * (Real.sqrt (eigVal μ (p : CvMKLIndex μ)))⁻¹) •
          eigVec μ (p : CvMKLIndex μ)⟫_ℝ := by
  have hall : ∀ᵐ ω ∂(cvmLimitProcess d), ∀ p ∈ S,
      cvmLimitHatKLStdCoord μ (hd := hd) p ω =
        ⟪cvmLimitHatLp μ ω, (Real.sqrt (eigVal μ p))⁻¹ • eigVec μ p⟫_ℝ :=
    (ae_ball_iff S.countable_toSet).mpr (fun p _ => cvmLimitHatKLStdCoord_eq_ae μ (hd := hd) p)
  filter_upwards [hall] with ω hω
  have hL : ⟪cvmLimitHatKLStdVector μ (hd := hd) S ω, t⟫_ℝ =
      ∑ p : S, t p * cvmLimitHatKLStdVector μ (hd := hd) S ω p := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hL, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_smul_right, cvmLimitHatKLStdVector_apply, hω (p : CvMKLIndex μ) p.2,
    real_inner_smul_right]
  ring

/-- **The variance collapse.** `⟪T_d f_t, f_t⟫ = ∑_{p∈S} t_p² = t ⬝ᵥ Σ_std *ᵥ t`. -/
theorem cvmLimitHatCoord_inner_eigVec_sum_sq_std (S : Finset (CvMKLIndex μ))
    (t : EuclideanSpace ℝ S) :
    ⟪cvmCovOperator μ (∑ p : S, (t p * (Real.sqrt (eigVal μ (p : CvMKLIndex μ)))⁻¹) •
        eigVec μ (p : CvMKLIndex μ)),
        ∑ p : S, (t p * (Real.sqrt (eigVal μ (p : CvMKLIndex μ)))⁻¹) •
          eigVec μ (p : CvMKLIndex μ)⟫_ℝ =
      t ⬝ᵥ cvmKLStdMatrix μ S *ᵥ t := by
  set c : S → ℝ := fun p => t p * (Real.sqrt (eigVal μ (p : CvMKLIndex μ)))⁻¹ with hcdef
  have hTf : cvmCovOperator μ (∑ p : S, c p • eigVec μ (p : CvMKLIndex μ)) =
      ∑ p : S, (c p * eigVal μ (p : CvMKLIndex μ)) • eigVec μ (p : CvMKLIndex μ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, eigVec_eigenvector_eq, smul_smul]
  rw [hTf, sum_inner]
  have hcollapse : ∀ p : S,
      ⟪(c p * eigVal μ (p : CvMKLIndex μ)) • eigVec μ (p : CvMKLIndex μ),
          ∑ q : S, c q • eigVec μ (q : CvMKLIndex μ)⟫_ℝ =
        c p * eigVal μ (p : CvMKLIndex μ) * c p := by
    intro p
    rw [real_inner_smul_left, inner_sum]
    have hstep : ∀ q : S, ⟪eigVec μ (p : CvMKLIndex μ), c q • eigVec μ (q : CvMKLIndex μ)⟫_ℝ =
        if p = q then c p else 0 := by
      intro q
      rw [real_inner_smul_right, orthonormal_iff_ite.mp (eigVec_orthonormal μ)]
      rcases eq_or_ne p q with h | h
      · simp [h]
      · have : (p : CvMKLIndex μ) ≠ (q : CvMKLIndex μ) := fun hc => h (Subtype.ext hc)
        simp [this, h]
    rw [Finset.sum_congr rfl fun q _ => hstep q]
    simp
  rw [Finset.sum_congr rfl fun p _ => hcollapse p]
  have hRHS : t ⬝ᵥ cvmKLStdMatrix μ S *ᵥ t = ∑ p : S, t p * ((1 : ℝ) * t p) := by
    unfold cvmKLStdMatrix
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [hRHS]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsq : Real.sqrt (eigVal μ (p : CvMKLIndex μ)) ^ 2 = eigVal μ (p : CvMKLIndex μ) :=
    Real.sq_sqrt (eigVal_nonneg μ (p : CvMKLIndex μ))
  have hne : Real.sqrt (eigVal μ (p : CvMKLIndex μ)) ≠ 0 := sqrt_eigVal_ne_zero μ (p : CvMKLIndex μ)
  simp only [hcdef]
  field_simp
  nlinarith [hsq]

/-- **The headline result: the finite normalized KL vector's law is exactly the standard
multivariate Gaussian.** Unlike `CvMKLJointGaussianFinal.lean`'s vector theorem, no
`AEStronglyMeasurable.mk` bridge is needed here — `cvmLimitHatKLStdVector` is already
genuinely `Measurable`. -/
theorem cvmLimitHatKLStdVector_map_eq_multivariateGaussian {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) :
    (cvmLimitProcess d).map (cvmLimitHatKLStdVector μ (hd := hd) S) =
      multivariateGaussian 0 (cvmKLStdMatrix μ S) := by
  classical
  apply law_eq_multivariateGaussian_of_forall_map_inner (cvmLimitProcess d)
    (cvmKLStdMatrix_posSemidef μ S) (cvmLimitHatKLStdVector μ (hd := hd) S)
    (measurable_cvmLimitHatKLStdVector μ (hd := hd) S)
  intro t
  rw [Measure.map_congr (cvmLimitHatKLStdVector_inner_eq_ae μ (hd := hd) S t),
    cvmLimitHatCoord_map_eq_gaussianReal μ (hd := hd)
      (∑ p : S, (t p * (Real.sqrt (eigVal μ (p : CvMKLIndex μ)))⁻¹) • eigVec μ (p : CvMKLIndex μ)),
    cvmLimitHatCoord_inner_eigVec_sum_sq_std μ S t]

end SteinGate
