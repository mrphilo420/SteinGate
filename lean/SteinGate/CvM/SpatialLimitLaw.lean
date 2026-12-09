/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The spatial CvM null limit law of `∫D²` (Gap C)

**Plan-id:** spatial CvM independence scope, Gap C
(`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`). Gap C is closed here as a **modelling decision**,
not as a derivation: the spectrum of the spatial covariance operator is *not* computed. What
is proved is the honest conditional statement, in four layers.

1. **Abstract law** (`weightedChiSquare_law_of_spectralRepresentation`). For a probability
   space `(Ω, μ)`, a statistic `Q`, nonnegative summable weights `c`, and a family `Z` of iid
   standard Gaussians with `Q =ᵐ Σ_p c_p Z_p²`, the law of `Q` is the law of `Σ_p c_p z_p²`
   under the countable product of `N(0,1)`. The covariance operator's eigenvectors never
   appear explicitly: the squared `L²` norm depends on the eigenpairs only through
   orthonormality (Parseval), and that step is supplied as the hypothesis
   `Q =ᵐ Σ_p c_p Z_p²`. The hypotheses are bundled in `HasSpectralRepresentation`.
2. **CvM instance** (`cvmLimitHatLp_norm_sq_law`, `cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw`,
   `cvmNullLaw_eq_weighted_gaussPi_map`). The law of `‖Ĝ‖² = ∫D²` for the general-`d` CvM
   limit process is the weighted chi-square law with weights `eigVal (cvmIndexMeasure d)`,
   reusing `CvMKLNormLaw.cvmLimitHatKLStdCoord_map_fun_eq_infinitePi` (the iid/product law of
   the normalized coordinates) and
   `CvMKLWeightedChiSquare.cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae` (the a.s. Parseval
   identity), and matching the existing `cvmNullLaw`.
3. **Spatial identification and model**. `SpatialIndexIsometry` records the index-space half
   of the geometry (the threshold index measure is measurably isomorphic to
   `cvmIndexMeasure d`); `SpatialNullLawIdentification` is the named Gap C modelling
   hypothesis: the spatial squared limit functional `∫D²` has the same law as `‖Ĝ‖²` of the
   CvM limit process. `spatial_null_law_of_identification` is the implication.
   The explicit model spectrum `modelEigenvalue j = 1/(j+1)²` is defined, shown summable
   (total mass `π²/6`), and the law is specialized to it
   (`model_null_law_of_spectralRepresentation`). **This is a model, not a derived spectrum.**
   The `1/j` "optimal-normal weight" sequence of `Bootstrap/Eigenvalues.lean` is *not*
   summable (`not_summable_lam`), so it cannot be the spectrum of a trace-class covariance
   operator; `harmonicModel_lintegral_eq_top` records the resulting infinite total mass.
4. **Size** (`spatial_rejection_probability_eq`, `spatial_rejection_probability_tendsto`).
   Under the identification hypothesis, rejecting for `cvmCriticalValue d hd α < Q` has null
   probability exactly `α`; for a sequence of finite-sample statistics it has asymptotic size
   `α`, conditional on the named finite-dimensional-convergence-plus-tightness input
   `HasSpatialProcessLimitInput`.

## What is proved vs. what is modelled

* **Proved:** the abstract weighted-chi-square law, its CvM instance, the model-sequence law,
  the harmonic-model no-go, and both size statements *conditional on their named inputs*.
* **Modelled (not proved):** `SpatialNullLawIdentification` (the spatial process's covariance
  spectrum is the CvM spectrum) and `HasSpatialProcessLimitInput` (Gaps A and B:
  finite-dimensional convergence and tightness of the normalized spatial process). Neither is
  derivable from the material formalized here; see the scope note's Gap A/B/C sections.

## Roadmap

- ✔ `weightedSqENNReal`, `lintegral_weightedSqENNReal`, `weightedSq_eq_toReal_of_lt_top`,
  `weightedSq_ae_eq_toReal`, `measurable_weightedSq_tsum`, `integral_weightedSq_eq_tsum`
- ✔ `HasSpectralRepresentation`, `weightedChiSquare_law_of_spectralRepresentation`
- ✔ `cvmLimitHatLp_norm_sq_law`, `cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw`,
  `cvmNullLaw_eq_weighted_gaussPi_map`
- ✔ `SpatialIndexIsometry`, `spatialIndexIsometry_self`, `SpatialNullLawIdentification`,
  `spatial_null_law_of_identification`, `spatial_null_law_eq_cvmNullLaw`
- ✔ `modelEigenvalue`, `modelEigenvalue_summable`, `modelEigenvalue_tsum`, `modelNullLaw`,
  `model_null_law_of_spectralRepresentation`, `modelNullLaw_integral_id`
- ✔ `harmonicModel_not_summable`, `harmonicModel_no_spectralRepresentation`,
  `harmonicModel_lintegral_eq_top`
- ✔ `criticalValue_gaussPi_tail`, `spatial_rejection_probability_eq`,
  `HasSpatialProcessLimitInput`, `spatial_rejection_probability_tendsto`
- ✗ no derivation of the spatial spectrum from the covariance kernel (Gap C modelling decision)
- ✗ no finite-dimensional convergence or tightness proof (Gaps A and B)
- ✗ no a.s. divergence statement for the harmonic model (only the infinite envelope mass)
-/
import Mathlib
import SteinGate.CvM.CvMKLWeightedChiSquare
import SteinGate.CvM.CvMKLNormLaw
import SteinGate.CvM.CvMCriticalValue
import SteinGate.CvM.CvMOuterTailConvergence
import SteinGate.Bootstrap.Eigenvalues
import SteinGate.Bootstrap.GaussianMoments

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-! ## 1. The abstract weighted chi-square law

Nothing in this section mentions the CvM construction. The input is an abstract
eigen-decomposition: nonnegative summable weights `c` (the eigenvalues of a compact
self-adjoint positive covariance operator, hence trace class) and iid standard Gaussian
coordinates `Z` in which the squared `L²` norm of the limit process is the diagonal form
`Σ_p c_p Z_p²` (Parseval in an orthonormal eigenbasis). The eigenvectors themselves drop
out because the norm is basis independent. -/

section Abstract

variable {ι : Type*} [Countable ι]

/-- The `ℝ≥0∞`-valued envelope of the weighted square series `Σ_p c_p z_p²`. It is
unconditionally well defined and measurable for every weight family `c`, with no summability
hypothesis. -/
noncomputable def weightedSqENNReal (c : ι → ℝ) (z : ι → ℝ) : ℝ≥0∞ :=
  ∑' p, ENNReal.ofReal (c p * (z p) ^ 2)

theorem measurable_weightedSqENNReal (c : ι → ℝ) :
    Measurable (weightedSqENNReal (ι := ι) c) := by
  unfold weightedSqENNReal
  exact Measurable.tsum (fun p =>
    (show Measurable (fun z : ι → ℝ => c p * (z p) ^ 2) from
      measurable_const.mul ((measurable_pi_apply p).pow_const 2)).ennreal_ofReal)

omit [Countable ι] in
/-- **The per-coordinate Tonelli integral.** Under the countable product of standard
Gaussians, `z p` is a standard Gaussian, so `∫⁻ z, ofReal (c_p · z_p²) = ofReal c_p` for
`c_p ≥ 0`. -/
theorem lintegral_mul_sq_eval (c : ι → ℝ) (p : ι) (hc : 0 ≤ c p) :
    ∫⁻ z : ι → ℝ, ENNReal.ofReal (c p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
      = ENNReal.ofReal (c p) := by
  have hmap : (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map
      (fun z : ι → ℝ => z p) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : ι => gaussianReal 0 1) p
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (c p * x ^ 2)) :=
    ((measurable_id.pow_const 2).const_mul (c p)).ennreal_ofReal
  have hsq_meas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) :=
    (measurable_id.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ z : ι → ℝ, ENNReal.ofReal (c p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
      = ∫⁻ x, ENNReal.ofReal (c p * x ^ 2)
        ∂((Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map
          (fun z : ι → ℝ => z p)) :=
    (lintegral_map hf (measurable_pi_apply p)).symm
  rw [hmap] at h1
  rw [h1]
  have h2 : ∫⁻ x, ENNReal.ofReal (c p * x ^ 2) ∂(gaussianReal 0 1)
      = ∫⁻ x, ENNReal.ofReal (c p) * ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) :=
    lintegral_congr (fun x => ENNReal.ofReal_mul hc)
  rw [h2, lintegral_const_mul _ hsq_meas]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => sq_nonneg x))]
  rw [integral_sq_gaussianReal, ENNReal.ofReal_one, mul_one]

/-- **Tonelli for the weighted square envelope**, with no summability hypothesis. -/
theorem lintegral_weightedSqENNReal (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p) :
    ∫⁻ z, weightedSqENNReal c z ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
      = ∑' p, ENNReal.ofReal (c p) := by
  unfold weightedSqENNReal
  rw [lintegral_tsum (fun p =>
    ((((measurable_pi_apply p).pow_const 2).const_mul (c p)).ennreal_ofReal).aemeasurable)]
  exact tsum_congr (fun p => lintegral_mul_sq_eval c p (hc p))

omit [Countable ι] in
/-- **On the finite-envelope event the real series is the `toReal` of the envelope.** -/
theorem weightedSq_eq_toReal_of_lt_top (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p) {z : ι → ℝ}
    (hz : weightedSqENNReal c z < ⊤) :
    ∑' p, c p * (z p) ^ 2 = (weightedSqENNReal c z).toReal := by
  have hsum : Summable (fun p => c p * (z p) ^ 2) := by
    have h1 := ENNReal.summable_toReal hz.ne
    exact h1.congr (fun p => ENNReal.toReal_ofReal (mul_nonneg (hc p) (sq_nonneg _)))
  rw [show weightedSqENNReal c z = ∑' p, ENNReal.ofReal (c p * (z p) ^ 2) from rfl,
    ← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (hc p) (sq_nonneg _)) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg (fun p => mul_nonneg (hc p) (sq_nonneg _)))]

omit [Countable ι] in
/-- **The real weighted square series is a.e. the `toReal` of its envelope.** -/
theorem weightedSq_ae_eq_toReal (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p)
    (hae : ∀ᵐ z : ι → ℝ ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1)),
      weightedSqENNReal c z < ⊤) :
    (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2)
      =ᵐ[Measure.infinitePi (fun _ : ι => gaussianReal 0 1)]
      fun z => (weightedSqENNReal c z).toReal := by
  filter_upwards [hae] with z hz
  exact weightedSq_eq_toReal_of_lt_top c hc hz

/-- **Global measurability of the real weighted square series** for nonnegative weights,
with no summability hypothesis. Off the finite-envelope event the Lean `tsum` is `0`; on it
the series is the `toReal` of the measurable envelope. -/
theorem measurable_weightedSq_tsum (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p) :
    Measurable (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2) := by
  have hE : Measurable (weightedSqENNReal (ι := ι) c) := measurable_weightedSqENNReal c
  have hset : MeasurableSet {z : ι → ℝ | weightedSqENNReal c z < ⊤} :=
    measurableSet_lt hE measurable_const
  have hEq : (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2)
      = fun z => if weightedSqENNReal c z < ⊤ then (weightedSqENNReal c z).toReal else 0 := by
    funext z
    by_cases hz : weightedSqENNReal c z < ⊤
    · rw [ite_eq_left hz]
      exact weightedSq_eq_toReal_of_lt_top c hc hz
    · rw [ite_eq_right hz]
      refine tsum_eq_zero_of_not_summable (fun hsum => hz ?_)
      rw [show weightedSqENNReal c z = ∑' p, ENNReal.ofReal (c p * (z p) ^ 2) from rfl,
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun p => mul_nonneg (hc p) (sq_nonneg _)) hsum]
      exact ENNReal.ofReal_lt_top
  rw [hEq]
  exact Measurable.ite hset hE.ennreal_toReal measurable_const

/-- **The mean of the weighted square series.** Under the product of standard Gaussians,
`∫ z, Σ_p c_p z_p² = Σ_p c_p` for nonnegative summable `c`. -/
theorem integral_weightedSq_eq_tsum (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p) (hsum : Summable c) :
    ∫ z : ι → ℝ, (∑' p, c p * (z p) ^ 2)
        ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
      = ∑' p, c p := by
  have hE : Measurable (weightedSqENNReal (ι := ι) c) := measurable_weightedSqENNReal c
  have hInt : ∫⁻ z, weightedSqENNReal c z
      ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1))
      = ENNReal.ofReal (∑' p, c p) := by
    rw [lintegral_weightedSqENNReal c hc,
      ← ENNReal.ofReal_tsum_of_nonneg hc hsum]
  have hfin : ∫⁻ z, weightedSqENNReal c z
      ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1)) ≠ ⊤ := by
    rw [hInt]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ z : ι → ℝ ∂(Measure.infinitePi (fun _ : ι => gaussianReal 0 1)),
      weightedSqENNReal c z < ⊤ :=
    ae_lt_top hE hfin
  have hae' := weightedSq_ae_eq_toReal c hc hae
  rw [integral_congr_ae hae', integral_toReal hE.aemeasurable hae, hInt,
    ENNReal.toReal_ofReal (tsum_nonneg hc)]

/-- **Abstract spectral representation of a squared-`L²` Gaussian functional.**
`Q` is the squared `L²` norm of a Gaussian limit process whose covariance operator has
eigenvalues `c p ≥ 0` (summable, i.e. trace class), written in an orthonormal eigenbasis:
`Q = Σ_p c_p Z_p²` with `Z_p` iid standard Gaussians. The eigenvectors are omitted because
the squared norm depends on them only through orthonormality, which is exactly the
`representation` field (Parseval). -/
structure HasSpectralRepresentation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Q : Ω → ℝ) (c : ι → ℝ) (Z : Ω → ι → ℝ) : Prop where
  /-- The eigenvalues are nonnegative. -/
  nonneg : ∀ p, 0 ≤ c p
  /-- The eigenvalues are summable: the covariance operator is trace class. -/
  summable : Summable c
  /-- The coordinate family is jointly measurable. -/
  measurable_coord : Measurable (fun ω => fun p => Z ω p)
  /-- The coordinates are mutually independent. -/
  indep : iIndepFun (fun p ω => Z ω p) μ
  /-- Every coordinate is a standard Gaussian. -/
  marginal : ∀ p, μ.map (fun ω => Z ω p) = gaussianReal 0 1
  /-- The squared `L²` norm is the diagonal form in the eigenbasis (Parseval). -/
  representation : Q =ᵐ[μ] fun ω => ∑' p, c p * (Z ω p) ^ 2

/-- **The abstract weighted chi-square law.** Under an abstract spectral representation
with weights `c` and iid standard Gaussian coordinates, the law of the squared `L²` norm `Q`
is the law of `Σ_p c_p z_p²` under the countable product of `N(0,1)`. -/
theorem weightedChiSquare_law_of_spectralRepresentation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} {c : ι → ℝ} {Z : Ω → ι → ℝ}
    (h : HasSpectralRepresentation (ι := ι) μ Q c Z) :
    μ.map Q = (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map
      (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2) := by
  classical
  have hFmeas : Measurable (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2) :=
    measurable_weightedSq_tsum c h.nonneg
  have hZlaw : μ.map (fun ω => fun p => Z ω p)
      = Measure.infinitePi (fun _ : ι => gaussianReal 0 1) := by
    have h' := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (P := μ) (X := fun p ω => Z ω p)
      (fun p => (measurable_pi_apply p).comp h.measurable_coord)).mp h.indep
    simpa only [h.marginal] using h'
  calc μ.map Q
      = μ.map (fun ω => ∑' p, c p * (Z ω p) ^ 2) := Measure.map_congr h.representation
    _ = (μ.map (fun ω => fun p => Z ω p)).map
          (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2) :=
        (Measure.map_map hFmeas h.measurable_coord).symm
    _ = (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map
          (fun z : ι → ℝ => ∑' p, c p * (z p) ^ 2) := by rw [hZlaw]

end Abstract

/-! ## 2. The CvM instance: the law of `‖Ĝ‖² = ∫D²`

The general-`d` CvM limit process `cvmLimitProcess d` carries an orthonormal eigenfamily
`eigVec` with trace-class eigenvalues `eigVal` (`CvMKLEnumeration` / `CvMKLSummabilityFull`),
and the `L²` element `cvmLimitHatLp (cvmIndexMeasure d)` is its square-integrable
representative. The two existing inputs are the product law of the normalized coordinates
(`CvMKLNormLaw`) and the a.s. Parseval identity (`CvMKLWeightedChiSquare`). -/

section CvM

variable {d : ℕ}

/-- **The CvM spectral representation.** The squared `L²` norm `‖Ĝ‖² = ∫D²` of the CvM limit
process is the diagonal form `Σ_p λ_p Z_p²` in the orthonormal eigenbasis `eigVec`, with
`λ_p = eigVal (cvmIndexMeasure d) p ≥ 0` summable and `Z_p` the iid standard Gaussian
normalized coordinates. -/
theorem cvmLimit_hasSpectralRepresentation (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    HasSpectralRepresentation (cvmLimitProcess d)
      (fun G : CvMIndex d → ℝ => ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2)
      (eigVal (cvmIndexMeasure d))
      (fun G p => cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G) where
  nonneg := eigVal_nonneg (cvmIndexMeasure d)
  summable := eigVal_summable (cvmIndexMeasure d)
  measurable_coord := Measurable.of_eval
    (fun p => measurable_cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p)
  indep := cvmLimitHatKLStdCoord_iIndepFun (cvmIndexMeasure d) (hd := hd)
  marginal := cvmLimitHatKLStdCoord_map_eq_gaussianReal (cvmIndexMeasure d) (hd := hd)
  representation := cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae (cvmIndexMeasure d) (hd := hd)

/-- **The law of `∫D²` for the general-`d` CvM limit process.** It is the law of the
weighted chi-square series `Σ_p λ_p z_p²` under the countable product of standard
Gaussians, with `λ_p = eigVal (cvmIndexMeasure d) p`. -/
theorem cvmLimitHatLp_norm_sq_law (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    (cvmLimitProcess d).map
        (fun G : CvMIndex d → ℝ => ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2)
      = (Measure.infinitePi
          (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
            ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2) :=
  weightedChiSquare_law_of_spectralRepresentation (cvmLimit_hasSpectralRepresentation hd)

/-- **The law of `∫D²` is the existing `cvmNullLaw`.** The P12 package names the law of the
weighted chi-square series `cvmNullLaw`; the squared `L²` norm has exactly that law. -/
theorem cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    (cvmLimitProcess d).map
        (fun G : CvMIndex d → ℝ => ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2)
      = cvmNullLaw d hd := by
  unfold cvmNullLaw cvmWeightedChiSquare
  exact Measure.map_congr
    (cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae (cvmIndexMeasure d) (hd := hd))

/-- **The weighted chi-square form of the CvM null law.** `cvmNullLaw` is the law of
`Σ_p λ_p z_p²` under iid standard Gaussians. -/
theorem cvmNullLaw_eq_weighted_gaussPi_map (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    cvmNullLaw d hd
      = (Measure.infinitePi
          (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
          (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
            ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2) := by
  rw [← cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw hd, cvmLimitHatLp_norm_sq_law hd]

end CvM

/-! ## 3. The spatial identification hypothesis and the model spectrum

The spatial process is not literally the `CvMIndex d` process: its index is a threshold
square and its reference measure is the spatial threshold measure. The identification needed
for the null law is therefore stated as a named hypothesis. Structurally it is what an
isometry between the spatial threshold index space and `(CvMIndex d, cvmIndexMeasure d)`,
together with equality of the two covariance operators, would deliver; the formal statement
is the law-level equality, which is the exact input used below. It is a **modelling
decision** (Gap C), not a theorem. -/

section Identification

/-- **The index-isometry half of the Gap C identification.** The spatial threshold index space
`S` with reference measure `ν` is measurably isomorphic to the CvM index space with
`cvmIndexMeasure d`. This is the "same reference measure" part of the modelling decision; it
does **not** by itself identify the two processes — the law-level
`SpatialNullLawIdentification` is the substantive half. -/
def SpatialIndexIsometry (S : Type*) [MeasurableSpace S] (ν : Measure S) (d : ℕ) : Prop :=
  ∃ e : S ≃ᵐ CvMIndex d, Measure.map e ν = cvmIndexMeasure d

/-- The CvM index space is isometric to itself, so the index-isometry hypothesis is
consistent. -/
theorem spatialIndexIsometry_self (d : ℕ) :
    SpatialIndexIsometry (CvMIndex d) (cvmIndexMeasure d) d :=
  ⟨MeasurableEquiv.refl (CvMIndex d), by
    change Measure.map id (cvmIndexMeasure d) = cvmIndexMeasure d
    exact Measure.map_id⟩

/-- **Gap C identification hypothesis (modelling decision, not a theorem).** The spatial
squared limit functional `∫D²`, a random variable `Q` on `(Ω, μ)`, has the same law as the
squared `L²` norm `‖Ĝ‖²` of the CvM limit process. Equivalently — via the eigensystem
(`eigVal`, `eigVec`) — the spatial covariance operator has the CvM eigenpairs. The
measurability of `Q` is recorded because `Q` is a statistic. The structural form of this
decision is `SpatialIndexIsometry` together with equality of the two covariance operators. -/
def SpatialNullLawIdentification (d : ℕ) [Nonempty (CvMIndex d)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Ω → ℝ) : Prop :=
  Measurable Q ∧
    μ.map Q = (cvmLimitProcess d).map
      (fun G : CvMIndex d → ℝ => ‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2)

/-- **The spatial null limit law, conditional on the identification hypothesis.** The law of
the spatial `∫D²` is the weighted chi-square law `Σ_p λ_p Z_p²`. -/
theorem spatial_null_law_of_identification {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → ℝ}
    (h : SpatialNullLawIdentification d μ Q) :
    μ.map Q = (Measure.infinitePi
        (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
        (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
          ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2) := by
  rw [h.2, cvmLimitHatLp_norm_sq_law hd]

/-- **The spatial null law equals `cvmNullLaw`**, conditional on the identification
hypothesis. This is the form consumed by the critical-value theory. -/
theorem spatial_null_law_eq_cvmNullLaw {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → ℝ}
    (h : SpatialNullLawIdentification d μ Q) :
    μ.map Q = cvmNullLaw d hd := by
  rw [h.2, cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw hd]

end Identification

section Model

/-- **The model spectrum.** `λ_j = 1/j²` in one-based indexing, written `1/(j+1)²` for
`j : ℕ`. This is the *classical* CvM spectral shape (`Bootstrap/ClassicalSpectrum.lean`: the
Brownian-bridge covariance kernel has eigenvalues `1/(π²j²)`), used here without the `π²`
normalization. It is a **model sequence, not a derived spectrum**: no theorem in this module
identifies it with the covariance spectrum of the spatial CvM process (Gap C). -/
noncomputable def modelEigenvalue (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ 2

theorem modelEigenvalue_nonneg (j : ℕ) : 0 ≤ modelEigenvalue j := by
  unfold modelEigenvalue
  positivity

/-- `modelEigenvalue` is the square of `Bootstrap/Eigenvalues.lean`'s model weight
`lam j = 1/(j+1)`. -/
theorem modelEigenvalue_eq_lam_sq (j : ℕ) : modelEigenvalue j = lam j ^ 2 := by
  unfold modelEigenvalue lam
  rw [div_pow, one_pow]

/-- **The model spectrum is trace class**: `Σ_j 1/j² < ∞`. -/
theorem modelEigenvalue_summable : Summable modelEigenvalue := by
  rw [show modelEigenvalue = fun j : ℕ => lam j ^ 2 from funext modelEigenvalue_eq_lam_sq]
  exact hasSum_lam_sq.summable

/-- **The model's total mass**: `Σ_j 1/j² = π²/6` (Basel). -/
theorem modelEigenvalue_tsum : (∑' j : ℕ, modelEigenvalue j) = Real.pi ^ 2 / 6 := by
  have h : HasSum modelEigenvalue (Real.pi ^ 2 / 6) := by
    convert hasSum_lam_sq using 1
    funext j
    exact modelEigenvalue_eq_lam_sq j
  exact h.tsum_eq

/-- **The model null law**: the law of `Σ_j λ_j z_j²` with `λ_j = 1/j²` under iid
standard Gaussians. -/
noncomputable def modelNullLaw : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).map
    (fun z : ℕ → ℝ => ∑' j, modelEigenvalue j * (z j) ^ 2)

instance modelNullLaw_isProbabilityMeasure : IsProbabilityMeasure modelNullLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_weightedSq_tsum modelEigenvalue modelEigenvalue_nonneg).aemeasurable).mpr
    inferInstance

/-- **The model-sequence law.** If a statistic has the model spectral representation, its
law is `modelNullLaw`. This is the model specialization of the abstract law; the spectrum is
assumed, not derived. -/
theorem model_null_law_of_spectralRepresentation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} {Z : Ω → ℕ → ℝ}
    (h : HasSpectralRepresentation (ι := ℕ) μ Q modelEigenvalue Z) :
    μ.map Q = modelNullLaw :=
  weightedChiSquare_law_of_spectralRepresentation h

/-- **The model law has mean `π²/6`**, the trace of the model covariance operator. -/
theorem modelNullLaw_integral_id : ∫ x : ℝ, x ∂modelNullLaw = Real.pi ^ 2 / 6 := by
  have hmap : ∫ x : ℝ, x ∂modelNullLaw
      = ∫ z : ℕ → ℝ, (∑' j, modelEigenvalue j * (z j) ^ 2)
          ∂(Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) := by
    unfold modelNullLaw
    exact integral_map
      (measurable_weightedSq_tsum modelEigenvalue modelEigenvalue_nonneg).aemeasurable
      measurable_id.aestronglyMeasurable
  rw [hmap, integral_weightedSq_eq_tsum modelEigenvalue modelEigenvalue_nonneg
    modelEigenvalue_summable]
  exact modelEigenvalue_tsum

/-- **The `1/j` "optimal-normal weight" sequence is not a trace-class spectrum.**
`Bootstrap/Eigenvalues.lean`'s model weight `lam j = 1/(j+1)` is not summable
(`not_summable_lam`), so it cannot be the eigenvalue family of a compact self-adjoint
positive covariance operator; the trace-class hypothesis of
`weightedChiSquare_law_of_spectralRepresentation` fails. -/
theorem harmonicModel_not_summable : ¬ Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) :=
  not_summable_lam

/-- **No spectral representation with harmonic weights.** Since the harmonic sequence is not
summable, no statistic satisfies `HasSpectralRepresentation` with `c_j = 1/j`: the abstract
law theorem cannot be instantiated at the `1/j` "optimal-normal weight" model at all. -/
theorem harmonicModel_no_spectralRepresentation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ) :
    ¬ ∃ Z : Ω → ℕ → ℝ,
      HasSpectralRepresentation (ι := ℕ) μ Q (fun j : ℕ => 1 / ((j : ℝ) + 1)) Z := by
  rintro ⟨Z, hZ⟩
  exact harmonicModel_not_summable hZ.summable

/-- **The harmonic model has infinite envelope mass.** For `c_j = 1/j`,
`∫⁻ z, Σ_j ofReal (c_j · z_j²) = ⊤` under the product of standard Gaussians. This is the
quantitative form of the failure above: the weighted chi-square "law" with harmonic weights
has infinite total mass, so it is not the law of a real-valued square-integrable functional. -/
theorem harmonicModel_lintegral_eq_top :
    ∫⁻ z : ℕ → ℝ, weightedSqENNReal (fun j : ℕ => 1 / ((j : ℝ) + 1)) z
        ∂(Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) = ⊤ := by
  rw [lintegral_weightedSqENNReal _ (fun j => by positivity)]
  by_contra hne
  have hsumm : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    have h1 := ENNReal.summable_toReal hne
    exact h1.congr (fun j => ENNReal.toReal_ofReal (by positivity))
  exact harmonicModel_not_summable hsumm

end Model

/-! ## 4. The size of the spatial test

Two statements. `spatial_rejection_probability_eq` is the exact null probability at the
critical value, conditional on the Gap C identification. `spatial_rejection_probability_tendsto`
is the asymptotic size for a sequence of finite-sample statistics, conditional on the named
finite-dimensional-convergence-plus-tightness input `HasSpatialProcessLimitInput` (Gaps A
and B). -/

section Size

/-- **The critical value has weighted-chi-square tail `α`.** This is the form
`P(Σ_p λ_p Z_p² > c_α) = α` of the task statement, expressed against the product Gaussian
law rather than against `cvmNullLaw`. -/
theorem criticalValue_gaussPi_tail {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ((Measure.infinitePi
        (fun _ : CvMKLIndex (cvmIndexMeasure d) => gaussianReal 0 1)).map
        (fun z : CvMKLIndex (cvmIndexMeasure d) → ℝ =>
          ∑' p, eigVal (cvmIndexMeasure d) p * (z p) ^ 2)).real
      (Set.Ioi (cvmCriticalValue d hd α)) = α := by
  rw [← cvmNullLaw_eq_weighted_gaussPi_map hd]
  exact cvmNullLaw_Ioi_criticalValue hd hα0 hα1

/-- **Exact null rejection probability at the critical value**, conditional on the Gap C
identification: if the spatial `∫D²` has the CvM limit law, then rejecting for
`Q > c_α` has probability exactly `α` under the null. -/
theorem spatial_rejection_probability_eq {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → ℝ}
    (h : SpatialNullLawIdentification d μ Q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real {ω | cvmCriticalValue d hd α < Q ω} = α := by
  have hlaw : μ.map Q = cvmNullLaw d hd := spatial_null_law_eq_cvmNullLaw hd h
  have hset : {ω | cvmCriticalValue d hd α < Q ω}
      = Q ⁻¹' Set.Ioi (cvmCriticalValue d hd α) := rfl
  rw [hset, ← map_measureReal_apply h.1 measurableSet_Ioi, hlaw]
  exact cvmNullLaw_Ioi_criticalValue hd hα0 hα1

/-- **The named finite-dimensional-convergence-plus-tightness input (Gaps A and B).** For
every bounded uniformly continuous `g`, the null outer expectation of `g(Tₙ)` converges to
the integral against `cvmNullLaw`. In the spatial test this is exactly the conclusion of
finite-dimensional convergence of the normalized CvM process (Gap A) plus tightness (Gap B)
plus the continuous-mapping step `D ↦ ∫D²`, packaged as `cvmNullLaw` via the law
identification of §2. It is assumed here, not proved. -/
def HasSpatialProcessLimitInput {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Tn : ∀ n, Ωn n → ℝ) (d : ℕ) (hd : 1 ≤ d) [Nonempty (CvMIndex d)] : Prop :=
  ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |g x| ≤ C) →
    (∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |g x - g y| ≤ ε) →
    Tendsto (fun n => outerExpectationReal (μn n) (fun ω => g (Tn n ω)) C) atTop
      (𝓝 (∫ x, g x ∂(cvmNullLaw d hd)))

/-- **The asymptotic size of the spatial CvM test.** Conditional on
`HasSpatialProcessLimitInput`, the null rejection probability `P{c_α < Tₙ}` converges to
`α`, where `c_α` is the critical value with weighted-chi-square tail `α`. -/
theorem spatial_rejection_probability_tendsto {Ωn : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωn n)] (μn : ∀ n, Measure (Ωn n))
    [∀ n, IsProbabilityMeasure (μn n)] (Tn : ∀ n, Ωn n → ℝ) {d : ℕ} (hd : 1 ≤ d)
    [Nonempty (CvMIndex d)] {α : ℝ}
    (hinput : HasSpatialProcessLimitInput μn Tn d hd) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (μn n).real {ω | cvmCriticalValue d hd α < Tn n ω}) atTop (𝓝 α) := by
  have hq0 : (cvmNullLaw d hd) {cvmCriticalValue d hd α} = 0 := by
    haveI := cvmNullLaw_nullSingletonClass hd
    exact measure_singleton _
  have htend := outerProbability_Ioi_tendsto_of_buc (μn := μn) (Tn := Tn)
    (ν := cvmNullLaw d hd) (q := cvmCriticalValue d hd α) hinput hq0
  rwa [cvmNullLaw_Ioi_criticalValue hd hα0 hα1] at htend

end Size

end SteinGate
