/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Independence of the normalized Gaussian KL coordinates

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the final
probability-packaging layer. `CvMKLNormalizedCoordinates.lean` already gives, for every
finite `S : Finset (CvMKLIndex μ)`, the joint law `(Z_p)_{p∈S} ~ multivariateGaussian 0
(diag(1,…,1))`. This file bridges that diagonal-covariance fact to genuine mutual
independence (`iIndepFun`) of the *entire* (possibly infinite, countable) family `(Z_p)_
{p : CvMKLIndex μ}` — the standard "diagonal Gaussian ⟺ independent Gaussian marginals"
fact, which mathlib does not package directly.

## Route

Deliberately avoids ever constructing or reasoning about a law on the full countable
function space `CvMKLIndex μ → ℝ`:

1. **`multivariateGaussian_identity_eq_pi_gaussianReal`** identifies
   `multivariateGaussian 0 (1 : Matrix I I ℝ)` with the pushforward of the finite product
   measure `Measure.pi (fun _ ↦ gaussianReal 0 1)` along the canonical
   `(I → ℝ) ≃ EuclideanSpace ℝ I` identification — immediate from mathlib's own
   `multivariateGaussian_zero_one` and `map_pi_eq_stdGaussian`.
2. **`cvmLimitHatKLStdCoord_iIndepFun_restrict`** combines this with
   `cvmLimitHatKLStdVector_map_eq_multivariateGaussian`, transports the resulting equality
   of `EuclideanSpace`-valued laws down to an equality of `(S → ℝ)`-valued laws via the
   injectivity of the identification (`MeasurableEquiv.injective`), and concludes finite
   independence via `iIndepFun_iff_map_fun_eq_pi_map`.
3. **`cvmLimitHatKLStdCoord_iIndepFun`** lifts this to the full (possibly infinite) family
   directly from `iIndepFun`'s own finite-subset definition (`iIndepFun_iff`): given an
   arbitrary finite `s : Finset (CvMKLIndex μ)`, the restricted theorem on `s` supplies
   exactly the needed finite factorization, after converting between the `Finset`-indexed
   intersection/product and the equivalent `↥s`-indexed one
   (`Set.iInter_subtype`/`Finset.prod_coe_sort`).

## What this closes

* **`cvmKLStdMatrix_eq_one`** — `Σ_std = diag(1,…,1)` is literally the identity matrix.
* **`multivariateGaussian_identity_eq_pi_gaussianReal`** — the generic finite
  diagonal-Gaussian/product-law bridge.
* **`cvmLimitHatKLStdCoord_iIndepFun_restrict`** — finite independence, for every `S`.
* **`cvmLimitHatKLStdCoord_iIndepFun`** — **the headline result**: the *entire* normalized
  KL coordinate family `(Z_p)_{p : CvMKLIndex μ}` is mutually independent.

## What remains open

Nothing further in Work Package 6's Gaussian-KL-coordinates chain: joint Gaussianity,
kernel support, Parseval, the weighted chi-square identity, and now independence are all
closed. The exact finite-statistic quadratic identity and the degenerate-anchor audit for
raw outer weak convergence (`CvMQuadraticLimit.lean`) are separate, not-yet-started files.
-/
import Mathlib
import SteinGate.CvM.CvMKLNormalizedCoordinates

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace Matrix

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **`Σ_std` is literally the identity matrix.** -/
theorem cvmKLStdMatrix_eq_one (S : Finset (CvMKLIndex μ)) : cvmKLStdMatrix μ S = 1 := by
  unfold cvmKLStdMatrix
  exact Matrix.diagonal_one

/-- **The generic finite diagonal-Gaussian/product-law bridge.** Immediate from mathlib's
own `multivariateGaussian_zero_one` and `map_pi_eq_stdGaussian`. -/
theorem multivariateGaussian_identity_eq_pi_gaussianReal {I : Type*} [Fintype I] [DecidableEq I] :
    multivariateGaussian (0 : EuclideanSpace ℝ I) (1 : Matrix I I ℝ) =
      (Measure.pi (fun _ : I => gaussianReal 0 1)).map (MeasurableEquiv.toLp 2 (I → ℝ)) :=
  multivariateGaussian_zero_one.trans map_pi_eq_stdGaussian.symm

/-- **The canonical `(S → ℝ) → EuclideanSpace ℝ S` identification agrees with
`MeasurableEquiv.toLp`.** -/
theorem cvmLimitHatKLStdVector_eq_toLp_comp {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) :
    cvmLimitHatKLStdVector μ (hd := hd) S =
      (MeasurableEquiv.toLp 2 (S → ℝ)) ∘ (fun ω p => cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ) ω) :=
  rfl

/-- **Finite independence: for every `S`, `(Z_p)_{p∈S}` are mutually independent.** -/
theorem cvmLimitHatKLStdCoord_iIndepFun_restrict {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (S : Finset (CvMKLIndex μ)) :
    iIndepFun (fun p : S => cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ)) (cvmLimitProcess d) := by
  classical
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun p : S => (measurable_cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ)).aemeasurable)]
  have hlaw : (cvmLimitProcess d).map (cvmLimitHatKLStdVector μ (hd := hd) S) =
      (Measure.pi (fun _ : S => gaussianReal 0 1)).map (MeasurableEquiv.toLp 2 (S → ℝ)) := by
    rw [cvmLimitHatKLStdVector_map_eq_multivariateGaussian μ (hd := hd) S, cvmKLStdMatrix_eq_one,
      multivariateGaussian_identity_eq_pi_gaussianReal]
  rw [cvmLimitHatKLStdVector_eq_toLp_comp μ (hd := hd) S, ← Measure.map_map
    (MeasurableEquiv.toLp 2 (S → ℝ)).measurable
    (Measurable.of_eval (fun p => measurable_cvmLimitHatKLStdCoord μ (hd := hd) (p : CvMKLIndex μ)))]
    at hlaw
  have hinj : Function.Injective
      (Measure.map (⇑(MeasurableEquiv.toLp 2 (S → ℝ)))) := fun ν₁ ν₂ h => by
    have heq := congrArg (Measure.map ⇑(MeasurableEquiv.toLp 2 (S → ℝ)).symm) h
    rw [Measure.map_map (MeasurableEquiv.toLp 2 (S → ℝ)).symm.measurable
        (MeasurableEquiv.toLp 2 (S → ℝ)).measurable,
      Measure.map_map (MeasurableEquiv.toLp 2 (S → ℝ)).symm.measurable
        (MeasurableEquiv.toLp 2 (S → ℝ)).measurable] at heq
    simpa using heq
  have hraw := hinj hlaw
  rw [hraw]
  congr 1
  funext p
  exact (cvmLimitHatKLStdCoord_map_eq_gaussianReal μ (hd := hd) (p : CvMKLIndex μ)).symm

/-- **The headline result: the entire normalized KL coordinate family is mutually
independent.** Lifted from the finite-`S` case directly via `iIndepFun`'s own finite-subset
definition — no infinite product law on `CvMKLIndex μ → ℝ` is ever constructed. -/
theorem cvmLimitHatKLStdCoord_iIndepFun {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    iIndepFun (fun p : CvMKLIndex μ => cvmLimitHatKLStdCoord μ (hd := hd) p) (cvmLimitProcess d) := by
  classical
  rw [iIndepFun_iff _ _ (cvmLimitProcess d)]
  intro s f' hf'
  have hrestrict := (cvmLimitHatKLStdCoord_iIndepFun_restrict μ (hd := hd) s).meas_iInter
    (s := fun p : s => f' (p : CvMKLIndex μ))
    (fun p => hf' (p : CvMKLIndex μ) p.2)
  have hsete : (⋂ p : s, f' (p : CvMKLIndex μ)) = ⋂ i ∈ s, f' i := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_coe]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h p => h p p.2⟩
  have hprode : (∏ p : s, (cvmLimitProcess d) (f' (p : CvMKLIndex μ))) =
      ∏ i ∈ s, (cvmLimitProcess d) (f' i) :=
    Finset.prod_coe_sort s (fun i => (cvmLimitProcess d) (f' i))
  rwa [hsete, hprode] at hrestrict

end SteinGate
