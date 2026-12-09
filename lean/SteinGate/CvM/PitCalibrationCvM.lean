/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-PIT: Cramér–von Mises test on probability-integral-transform values

**Purpose.** This file formalizes the first, purely *statistical* slice of a
model-calibration CvM test in one dimension. Given a sample `X : Fin n → Fin 1 → ℝ`
and a candidate distribution function `F : ℝ → ℝ`, the probability integral
transform (PIT) maps each observation to `F (X i 0)`; if `F` is the true law of
the sample then those PIT values are Uniform([0,1]), so a CvM statistic computed
on the PIT sample tests the calibration of `F`. Concretely this file defines
`pitSample`, the PIT image of the sample as a `Fin n → Fin 1 → ℝ` array, and
`pitCvm`, the existing origin-invariant general-`d` statistic `omegaBarSqD`
applied to that PIT array.

**Positioning.** It consumes `CvM/GeneralDCvM.lean` (`omegaBarSqD`, `cvmAtCorner`,
`edf`, `unitCube`, `zimmermanAvg`) and nothing else. It is *the one-sample CvM
statistic applied to PIT values*, no more: `pitCvm F X` is a named objective for
a simulation study and a target for a future limit theory, exactly as
`docs/cvm_test_family_scope.md` classifies the "irregular windows / estimated
parameters" family (deferred, not claimed). It is neither Track A (CSR on a
point pattern) nor Track B (independence of two fields); the null it is *meant*
to serve — `F` is the law of `X` — is proved only in the continuous,
invertible-CDF model below, not for an arbitrary non-atomic law.

Two definitional facts are proved: the PIT array is the sample itself when `F`
is the identity (`pitSample_id`, hence `pitCvm_id`), and PIT commutes with
composition (`pitSample_comp`: `F` followed by `g` is the PIT of `g` applied to
the PIT array of `F`). The general nonnegativity of `omegaBarSqD`, absent from
`GeneralDCvM.lean`, is closed here as `omegaBarSqD_nonneg`, which yields
`pitCvm_nonneg`.

**Sources.** The general continuous-CDF proof is Angus, *The Probability Integral
Transform and Related Results*, SIAM Review 36 (1994), DOI `10.1137/1036146`,
reproduced with the flat-region argument in the deep-mind note (2020). The
inverse-based proof in the Book of Statistical Proofs P220/P221 assumes an
invertible CDF and is only the strictly increasing special case; generalized
inverses are covered by Embrechts and Hofert, *A note on generalized inverses*,
Math. Methods Oper. Res. 77 (2013), DOI `10.1007/s00186-013-0436-7`. See
`docs/pit_sources.md` for the comparison and the remaining Lean route.

**What this file does NOT claim.**

* **No general PIT null law here.** The measurable-equivalence model law
  (`map_cdf_eq_uniform_of_measurableEquiv`, `map_cdf_eq_uniform_of_cdf`) and the
  uniform-CDF case are formalized. The general continuous-CDF law is in the
  companion module `CvM/PitQuantile.lean` (`map_cdf_eq_uniform_of_continuous`,
  `map_cdf_comp_eq_uniform`), so this file does not duplicate it. The sample-level
  and statistic-level transport, and the calibrated CvM null limit, are in
  `CvM/PitNullLaw.lean` and `CvM/PitNullLimit.lean`.
* **No estimated-parameter theory.** When `F = F_θ̂` is fitted, the PIT values
  are not an iid uniform sample and the classical null law does not apply; the
  estimated-parameter CvM limit (Durbin–Knott / Babu–Rao style) is open.
* **No calibration.** No critical value, no asymptotic size, no bootstrap, no
  consistency or power statement for `pitCvm`.
* **No regularity of `F`.** `F` is an arbitrary `ℝ → ℝ`; monotonicity, right
  continuity, `F (ℝ) ⊆ [0,1]` and strictness are all unused assumptions here.

## Roadmap

- ✔ `pitSample` — the PIT image of a one-dimensional sample
- ✔ `pitSample_apply` — its pointwise unfolding
- ✔ `pitCvm` — `omegaBarSqD` of the PIT sample
- ✔ `pitCvm_eq_zimmermanAvg` — the definitional corner average
- ✔ `omegaBarSqD_nonneg` — the general-`d` statistic is nonnegative
- ✔ `pitCvm_nonneg` — the PIT statistic is nonnegative
- ✔ `pitSampleCdf` / `pitCvmCdf` — PIT through a measure's `ProbabilityTheory.cdf`
- ✔ `edf_pitSample_eq_of_strictMono` — a strictly monotone PIT preserves the
  corner-oriented empirical CDF at transformed thresholds
- ✔ `cdf_uniformOnUnitInterval_eq` — the uniform CDF is the identity on `[0,1]`
- ✔ `pitSampleCdf_uniform_eq` / `pitCvmCdf_uniform_eq` — PIT through the
  uniform CDF recovers the raw sample and `omegaBarSqD` on `[0,1]`
- ✔ `map_cdf_eq_uniform_of_measurableEquiv` — PIT law for a measurable
  equivalence CDF model
- ✔ `map_cdf_eq_uniform_of_cdf` — the same law when the model's CDF is the
  supplied measurable equivalence
- ✔ `pitSample_id` — the identity map leaves the sample unchanged
- ✔ `pitSample_comp` — PIT is compositional
- ✔ `pitSample_congr` — PIT sees `F` only through its values on the sample
- ✔ `pitCvm_id` — the identity PIT recovers `omegaBarSqD` exactly
- ✔ `pitCvm_congr` — the PIT statistic inherits that congr lemma
- ⏳ general non-atomic PIT law (quantile construction), estimated-parameter
  null law, calibration
- ✔ calibrated null limit for a continuous-CDF law — `CvM/PitNullLimit.lean`
  (`pitCvm_normStat_tendsto_limitQuadratic`)
- ✔ asymptotic null size and fixed-alternative power — `CvM/PitSize.lean`
  (`rejectPitCvM_asymptotic_size`) and `CvM/PitPower.lean`
  (`rejectPitCvM_tendsto_one`, and its unconditional `Measure.infinitePi` form
  `rejectPitCvM_tendsto_one_infinitePi`)
- ✗ estimated-parameter null law; PIT-specific critical-value tables

Status markers: `✔` formalized and building clean, `✗` deliberately not
formalized, `⏳` pending (a downstream file owns it).
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.OrderStatistics.OrderStatistics

open MeasureTheory
open scoped ENNReal

namespace SteinGate

/-! ### The general statistic is nonnegative

`GeneralDCvM.lean` defines `omegaBarSqD` as a corner average of squared `L²`
distances but does not record that the average is nonnegative. It is: each
corner functional is an integral of a square, and `zimmermanAvg` divides by
`2 ^ d > 0`. -/

/-- **Nonnegativity of the general-`d` origin-invariant CvM statistic.** Each
    corner functional `cvmAtCorner c X` is the integral of the square
    `(edf c X x - cornerCdf c x) ^ 2` over the unit cube, hence nonnegative by
    `MeasureTheory.integral_nonneg`; a finite sum of nonnegative terms divided
    by `2 ^ d > 0` is nonnegative. -/
theorem omegaBarSqD_nonneg {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    0 ≤ omegaBarSqD X := by
  unfold omegaBarSqD zimmermanAvg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    unfold cvmAtCorner
    exact MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  · positivity

/-! ### The PIT sample and the PIT CvM statistic -/

/-- **Probability integral transform of a one-dimensional sample.** For a
    candidate distribution function `F` and a sample `X : Fin n → Fin 1 → ℝ`,
    `pitSample F X` is the array whose `i`-th entry is `F (X i 0)`. If `F` is the
    true law of the sample this array is (in distribution) a Uniform([0,1])
    sample; that law statement is not formalized here. -/
noncomputable def pitSample {n : ℕ} (F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    Fin n → Fin 1 → ℝ :=
  fun i _ => F (X i 0)

@[simp] theorem pitSample_apply {n : ℕ} (F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ)
    (i : Fin n) (j : Fin 1) : pitSample F X i j = F (X i 0) := rfl

/-- **The PIT-based Cramér–von Mises statistic.** The origin-invariant
    general-`d` statistic `omegaBarSqD` evaluated on the PIT sample, in
    dimension one. This is the one-sample CvM statistic applied to PIT values:
    a large value means the PIT sample is far from Uniform([0,1]) in the
    corner-averaged `L²` sense. -/
noncomputable def pitCvm {n : ℕ} (F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) : ℝ :=
  omegaBarSqD (pitSample F X)

/-- The PIT statistic unfolded as the `2 ^ 1 = 2`-corner average of the
    per-corner CvM functionals of the PIT sample. Definitional. -/
theorem pitCvm_eq_zimmermanAvg {n : ℕ} (F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    pitCvm F X = zimmermanAvg (fun c : Corner 1 => cvmAtCorner c (pitSample F X)) :=
  rfl

/-- The PIT CvM statistic is nonnegative, being `omegaBarSqD` of the PIT
    sample. -/
theorem pitCvm_nonneg {n : ℕ} (F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    0 ≤ pitCvm F X :=
  omegaBarSqD_nonneg (pitSample F X)

/-! ### PIT through a distribution function -/

/-- The PIT sample using the CDF of a measure on `ℝ`. -/
noncomputable def pitSampleCdf {n : ℕ} (ν : Measure ℝ) (X : Fin n → Fin 1 → ℝ) :
    Fin n → Fin 1 → ℝ :=
  pitSample (fun t => ProbabilityTheory.cdf ν t) X

/-- The PIT CvM statistic using the CDF of a measure on `ℝ`. -/
noncomputable def pitCvmCdf {n : ℕ} (ν : Measure ℝ) (X : Fin n → Fin 1 → ℝ) : ℝ :=
  pitCvm (fun t => ProbabilityTheory.cdf ν t) X

@[simp] theorem pitSampleCdf_apply {n : ℕ} (ν : Measure ℝ) (X : Fin n → Fin 1 → ℝ)
    (i : Fin n) (j : Fin 1) : pitSampleCdf ν X i j = ProbabilityTheory.cdf ν (X i 0) := rfl

/-- The CDF-PIT statistic is nonnegative. -/
theorem pitCvmCdf_nonneg {n : ℕ} (ν : Measure ℝ) (X : Fin n → Fin 1 → ℝ) :
    0 ≤ pitCvmCdf ν X :=
  pitCvm_nonneg (fun t => ProbabilityTheory.cdf ν t) X

/-! ### Strictly monotone PIT preserves the empirical CDF -/

/-- **Order invariance of the PIT.** For a strictly monotone `F` and a
    one-dimensional sample, the corner-oriented empirical CDF of the PIT sample
    at the transformed threshold `F x` equals the corner-oriented empirical CDF
    of the original sample at `x`. This is the finite-sample property behind the
    PIT calibration test: the order of the observations is unchanged by a
    strictly monotone transform. -/
theorem edf_pitSample_eq_of_strictMono {n : ℕ} (c : Corner 1)
    (F : ℝ → ℝ) (hF : StrictMono F) (X : Fin n → Fin 1 → ℝ) (x : Fin 1 → ℝ) :
    edf c (pitSample F X) (fun _ => F (x 0)) = edf c X x := by
  have hfilter :
      (Finset.univ.filter (fun i => cornerLe c (pitSample F X i) (fun _ => F (x 0)))) =
        (Finset.univ.filter (fun i => cornerLe c (X i) x)) := by
    apply Finset.filter_congr
    intro i _
    simp only [cornerLe, pitSample_apply, Fin.forall_fin_one]
    by_cases hc : c 0 <;> simp [hc, hF.le_iff_le]
  unfold edf
  rw [hfilter]

/-! ### The uniform CDF and the existing one-sample null -/

/-- The CDF of `uniformOnUnitInterval` is the identity on `[0,1]`. This is the
    bridge from the PIT construction to the already-proved uniform one-sample
    CvM null law. -/
theorem cdf_uniformOnUnitInterval_eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf uniformOnUnitInterval x = x := by
  have hprob : IsProbabilityMeasure uniformOnUnitInterval := by
    constructor
    rw [uniformOnUnitInterval, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hcdf : ProbabilityTheory.cdf uniformOnUnitInterval x =
      uniformOnUnitInterval.real (Set.Iic x) :=
    @ProbabilityTheory.cdf_eq_real uniformOnUnitInterval hprob x
  rw [hcdf, uniformOnUnitInterval, Measure.real_def, Measure.restrict_apply measurableSet_Iic]
  have hset : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) x := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.2.1, hy.1⟩
    · intro hy
      exact ⟨hy.2, ⟨hy.1, le_trans hy.2 hx.2⟩⟩
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal]
  · ring
  · linarith [hx.1]

/-- PIT through the uniform CDF leaves a sample in `[0,1]` unchanged. -/
theorem pitSampleCdf_uniform_eq {n : ℕ} (X : Fin n → Fin 1 → ℝ)
    (hX : ∀ i, X i 0 ∈ Set.Icc (0 : ℝ) 1) :
    pitSampleCdf uniformOnUnitInterval X = X := by
  unfold pitSampleCdf pitSample
  funext i j
  fin_cases j
  simp [cdf_uniformOnUnitInterval_eq (X i 0) (hX i)]

/-- On a sample in `[0,1]`, the CDF-PIT CvM statistic is exactly the existing
    uniform one-sample statistic. The known null law of `omegaBarSqD` therefore
    applies without a new limit theorem. -/
theorem pitCvmCdf_uniform_eq {n : ℕ} (X : Fin n → Fin 1 → ℝ)
    (hX : ∀ i, X i 0 ∈ Set.Icc (0 : ℝ) 1) :
    pitCvmCdf uniformOnUnitInterval X = omegaBarSqD X := by
  unfold pitCvmCdf pitCvm
  have h : pitSample (fun t => ProbabilityTheory.cdf uniformOnUnitInterval t) X = X := by
    simpa [pitSampleCdf] using pitSampleCdf_uniform_eq X hX
  rw [h]

/-! ### PIT law for a continuous, invertible CDF model -/

/-- Uniform measure on the open unit interval, used as the model law for the
    inverse-CDF construction. Endpoints have measure zero, so this agrees with
    `uniformOnUnitInterval` for the PIT law. -/
noncomputable def uniformOnOpenUnitInterval : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The open-interval and closed-interval uniform measures agree: the two
    endpoints have Lebesgue measure zero. -/
theorem uniformOnOpenUnitInterval_eq_uniformOnUnitInterval :
    uniformOnOpenUnitInterval = uniformOnUnitInterval := by
  unfold uniformOnOpenUnitInterval uniformOnUnitInterval
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- The uniform measure on the open interval, regarded as a measure on the
    subtype `Set.Ioo 0 1` via `comap Subtype.val`. -/
noncomputable def uniformOnOpenUnitIntervalSubtype : Measure (Set.Ioo (0 : ℝ) 1) :=
  Measure.comap Subtype.val uniformOnOpenUnitInterval

/-- **PIT law for a measurable-equivalence CDF model.** If the law is the
    pushforward of the uniform law by the inverse CDF `F.symm`, then pushing it
    forward by `F` returns the uniform law. This is the continuous,
    strictly-invertible case of the probability integral transform. -/
theorem map_cdf_eq_uniform_of_measurableEquiv
    (F : ℝ ≃ᵐ Set.Ioo (0 : ℝ) 1) :
    Measure.map (fun x => (F x : ℝ))
      (Measure.map F.symm uniformOnOpenUnitIntervalSubtype) =
        uniformOnOpenUnitInterval := by
  rw [Measure.map_map]
  · have hcomp : ((fun x => (F x : ℝ)) ∘ F.symm) =
        (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := by
      funext y
      simp
    rw [hcomp]
    unfold uniformOnOpenUnitIntervalSubtype
    rw [map_comap_subtype_coe measurableSet_Ioo]
    unfold uniformOnOpenUnitInterval
    rw [Measure.restrict_restrict measurableSet_Ioo]
    simp
  · exact measurable_subtype_coe.comp F.measurable
  · exact F.symm.measurable

/-- **PIT law when the CDF is a measurable equivalence.** If `ν` is the
    inverse-CDF pushforward of the uniform law and its CDF is `F`, then the PIT
    map `cdf ν` pushes `ν` to the uniform law. The general non-atomic case —
    constructing such an `F` from an arbitrary continuous CDF — remains open. -/
theorem map_cdf_eq_uniform_of_cdf (F : ℝ ≃ᵐ Set.Ioo (0 : ℝ) 1) (ν : Measure ℝ)
    (hν : ν = Measure.map F.symm uniformOnOpenUnitIntervalSubtype)
    (hF : ∀ x, ProbabilityTheory.cdf ν x = (F x : ℝ)) :
    Measure.map (fun x => ProbabilityTheory.cdf ν x) ν = uniformOnOpenUnitInterval := by
  have hcdf : (fun x => ProbabilityTheory.cdf ν x) = (fun x => (F x : ℝ)) := funext hF
  rw [hcdf, hν]
  exact map_cdf_eq_uniform_of_measurableEquiv F

/-! ### PIT is the identity on the identity map -/

/-- The PIT of the identity map is the sample itself. -/
theorem pitSample_id {n : ℕ} (X : Fin n → Fin 1 → ℝ) : pitSample id X = X := by
  funext i j
  fin_cases j
  rfl

/-- Consequently `pitCvm` at `F = id` is exactly the general-`d` statistic on
    the raw sample: the PIT construction is a strict generalization, not a
    different statistic. -/
theorem pitCvm_id {n : ℕ} (X : Fin n → Fin 1 → ℝ) :
    pitCvm id X = omegaBarSqD X := by
  unfold pitCvm
  rw [pitSample_id]

/-! ### Compositionality of the PIT -/

/-- **PIT is compositional.** Applying the PIT for `g ∘ F` is the same as
    applying the PIT for `F` and then the PIT for `g`. This is the array-level
    statement behind "PIT of a PIT": if `F` is a candidate law and `g` a
    further transform, the doubly transformed sample is the PIT of the already
    transformed one. -/
theorem pitSample_comp {n : ℕ} (g F : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    pitSample (g ∘ F) X = pitSample g (pitSample F X) := by
  funext i j
  fin_cases j
  rfl

/-! ### The statistic only sees `F` on the sample -/

/-- If two candidate transforms agree at every sample value, they give the same
    PIT sample. -/
theorem pitSample_congr {n : ℕ} {F G : ℝ → ℝ} (X : Fin n → Fin 1 → ℝ)
    (h : ∀ i, F (X i 0) = G (X i 0)) : pitSample F X = pitSample G X := by
  funext i j
  fin_cases j
  simp [h i]

/-- If two candidate transforms agree at every sample value, they give the same
    PIT CvM statistic. In particular `pitCvm` does not depend on how `F` behaves
    off the observed sample. -/
theorem pitCvm_congr {n : ℕ} {F G : ℝ → ℝ} (X : Fin n → Fin 1 → ℝ)
    (h : ∀ i, F (X i 0) = G (X i 0)) : pitCvm F X = pitCvm G X := by
  unfold pitCvm
  rw [pitSample_congr X h]

end SteinGate
