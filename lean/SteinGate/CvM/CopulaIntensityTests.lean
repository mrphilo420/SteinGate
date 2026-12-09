/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Copula independence and point-process intensity CvM tests

**Purpose.** Two asymptotic test theorems built on the general-`d` corner-oriented CvM
statistic `omegaBarSqD` and its calibrated rejection rule `rejectCvM`.

* **Copula independence goodness-of-fit.** The honest corner-oriented copula statistic
  applies the inclusion–exclusion corner transform `copulaCornerTransform c C` of the
  candidate copula `C` at every corner. At the independence copula
  `C = cornerCdf (lowerCorner d)` — uniform margins, `C x = ∏ₖ xₖ` — the transform is
  harmless because `cornerCdf (lowerCorner d) (reflectPoint c x) = cornerCdf c x`, so the
  oriented statistic coincides pointwise with `omegaBarSqD`. Hence the rule
  `rejectCopulaIndependenceCvM` is exactly `rejectCvM`, and its null rejection probability
  tends to `α`: an **unconditional** asymptotic-size statement for the independence-copula
  null.
* **Point-process intensity.** With a cumulative intensity `Λ`, the PIT statistic
  `omegaBarSqDIntensity Λ X = omegaBarSqD (pitPointSample Λ X)` is tested against the same
  critical values. The transfer theorem identifies its rejection probability under
  `ν^{⊗n}` with the uniform-sample rejection probability **conditionally on the
  correctly-specified intensity model**, i.e. on the pushforward identity
  `hPIT : (ν^{⊗n}).map (pitPointSample Λ) = cvmSampleMeasure 1 n` — the time-change /
  probability-integral-transform assumption under which the test is calibrated. Asymptotic
  size `α` follows from `rejectCvM_asymptotic_size`.

**Scope and claim boundaries.**

* The copula theorem is the **independence-copula** null (uniform margins, `C x = ∏ xₖ`),
  not a general parametric copula: no estimated margins, no rank-transform empirical-copula
  process, no bootstrap calibration. `copulaOrientedCvmAtCorner` is defined for an arbitrary
  candidate `C`, but only the independence-copula identity is proved.
* The intensity theorem is conditional on the PIT law `hPIT`. The general point-process
  theorem — "the compensator transform of a Poisson process with cumulative intensity `Λ`
  yields iid `Uniform(0,1)` points" — is a statement about random configurations and is not
  proved here, and neither is the estimated-`Λ` case. What is proved is that *given* the
  correctly specified PIT law, the rule has exact asymptotic size `α`.

## Roadmap

- ✔ `copulaOrientedCvmAtCorner`, `omegaBarSqDCopulaOriented`
- ✔ `cornerCdf_lowerCorner_reflectPoint` — `cornerCdf (lowerCorner d) ∘ reflectPoint c = cornerCdf c`
- ✔ `copulaOrientedCvmAtCorner_independence` — at the independence copula it is `cvmAtCorner c`
- ✔ `omegaBarSqDCopulaOriented_independence` — `= omegaBarSqD` (unconditional, pointwise)
- ✔ `measurable_omegaBarSqDCopulaOriented`, `omegaBarSqDCopulaOriented_nonneg`
- ✔ `rejectCopulaIndependenceCvM`, `rejectCopulaIndependenceCvM_iff_oriented`
- ✔ `rejectCopulaIndependence_asymptotic_size` — unconditional, independence-copula null
- ✔ `rejectIntensityCvM`, `rejectIntensityCvM_iff_pit`
- ✔ `intensityCvM_rejection_probability_eq` — conditional on `hPIT`
- ✔ `rejectIntensityCvM_asymptotic_size` — conditional on `hPIT` for every `n`
- ✔ `rejectIntensityCvM_id_iff`, `rejectIntensityCvM_id_asymptotic_size` — `Λ = id` recovers CSR
- ✗ general parametric copula / estimated margins / rank-transform process
- ✗ point-process PIT theorem for random configurations; estimated intensity; power
-/
import Mathlib
import SteinGate.CvM.CopulaGoodnessOfFitCvM
import SteinGate.CvM.SpatialCvMFamilyClosedForms
import SteinGate.CvM.PitSize

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SteinGate

variable {d n : ℕ}

/-! ## Part 1: the corner-oriented copula statistic and the independence null -/

/-- **The corner-oriented copula CvM functional.** At corner `c` the candidate copula `C` is
replaced by its corner transform `copulaCornerTransform c C = C ∘ reflectPoint c`, so that
the empirical CDF and the theoretical CDF are compared on the same side of the cube. This is
the genuine corner-oriented object that `omegaBarSqDCopula` deliberately avoided. -/
noncomputable def copulaOrientedCvmAtCorner {d n : ℕ} (c : Corner d)
    (C : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  copulaCvmAtCorner c (copulaCornerTransform c C) X

/-- **The orbit-averaged corner-oriented copula statistic**: `zimmermanAvg` of the
corner-oriented functionals. At `C = cornerCdf (lowerCorner d)` this is the general-`d`
origin-invariant statistic `omegaBarSqD`. -/
noncomputable def omegaBarSqDCopulaOriented {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => copulaOrientedCvmAtCorner c C X)

/-- **The reflection identity for the independence copula.** Reflecting a point through an
arbitrary corner `c` and then evaluating the uniform-product CDF at the lower corner gives
the corner-`c` CDF: both sides are `∏ₖ (if c k then 1 - x k else x k)`. -/
theorem cornerCdf_lowerCorner_reflectPoint {d : ℕ} (c : Corner d) (x : Fin d → ℝ) :
    cornerCdf (lowerCorner d) (reflectPoint c x) = cornerCdf c x := by
  simp [cornerCdf, reflectPoint, lowerCorner]

/-- Consequently the corner transform of the independence copula at corner `c` is the
corner-`c` uniform-product CDF itself. -/
theorem copulaCornerTransform_cornerCdf_lowerCorner {d : ℕ} (c : Corner d) :
    copulaCornerTransform c (cornerCdf (lowerCorner d)) = cornerCdf c := by
  funext x
  exact cornerCdf_lowerCorner_reflectPoint c x

/-- **The oriented statistic at the independence copula is the standard corner functional.**
Unconditionally, for every sample `X`. -/
theorem copulaOrientedCvmAtCorner_independence {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) :
    copulaOrientedCvmAtCorner c (cornerCdf (lowerCorner d)) X = cvmAtCorner c X := by
  unfold copulaOrientedCvmAtCorner
  rw [copulaCornerTransform_cornerCdf_lowerCorner]
  exact copulaCvmAtCorner_cornerCdf c X

/-- **Independence-copula identity.** At the independence copula the corner-oriented
orbit average `omegaBarSqDCopulaOriented` is exactly the general-`d` origin-invariant
statistic `omegaBarSqD` — for every sample, with no distributional hypothesis. -/
theorem omegaBarSqDCopulaOriented_independence {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    omegaBarSqDCopulaOriented (cornerCdf (lowerCorner d)) X = omegaBarSqD X := by
  unfold omegaBarSqDCopulaOriented omegaBarSqD
  exact congrArg zimmermanAvg (funext fun c => copulaOrientedCvmAtCorner_independence c X)

/-- **Nonnegativity** of the corner-oriented orbit average: a finite average of squared
`L²` discrepancies. -/
theorem omegaBarSqDCopulaOriented_nonneg {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) :
    0 ≤ omegaBarSqDCopulaOriented C X := by
  unfold omegaBarSqDCopulaOriented zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => by
      unfold copulaOrientedCvmAtCorner
      exact copulaCvmAtCorner_nonneg c (copulaCornerTransform c C) X)
  · positivity

/-- **Measurability of the corner reflection** `x ↦ reflectPoint c x`: coordinatewise it is
either `x k` or `1 - x k`. -/
theorem measurable_reflectPoint {d : ℕ} (c : Corner d) : Measurable (reflectPoint c) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : c k
  · simp only [reflectPoint, hk, ite_true]
    exact measurable_const.sub (measurable_pi_apply k)
  · simp only [reflectPoint, hk]
    exact measurable_pi_apply k

/-- **Measurability of the copula functional in the sample**, for a measurable candidate
copula `C`. Same route as `measurable_cvmAtCorner`: joint measurability of the integrand
`(edf c X x - C x)²`, restriction to the unit cube by an indicator, and the measurability half
of Fubini (`StronglyMeasurable.integral_prod_right'`), which needs no integrability
hypothesis. -/
theorem measurable_copulaCvmAtCorner {d n : ℕ} (c : Corner d) {C : (Fin d → ℝ) → ℝ}
    (hC : Measurable C) :
    Measurable (fun X : Fin n → Fin d → ℝ => copulaCvmAtCorner c C X) := by
  have hjoint : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (edf c q.1 q.2 - C q.2) ^ 2) :=
    ((measurable_edf_prod c).sub (hC.comp measurable_snd)).pow_const 2
  have hunitCubeMeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have hunitCube : MeasurableSet
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d} :=
    hunitCubeMeas.preimage measurable_snd
  have hind : StronglyMeasurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - C q.2) ^ 2) q) :=
    (hjoint.indicator hunitCube).stronglyMeasurable
  have hmeas := hind.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))
  have heq : (fun X : Fin n → Fin d → ℝ =>
      ∫ x, {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - C q.2) ^ 2) (X, x))
      = fun X => copulaCvmAtCorner c C X := by
    funext X
    unfold copulaCvmAtCorner
    rw [← integral_indicator hunitCubeMeas]
    congr 1
  rw [heq] at hmeas
  exact hmeas.measurable

/-- **Measurability of the corner-oriented orbit average** in the sample, for a measurable
candidate copula `C`. -/
theorem measurable_omegaBarSqDCopulaOriented {d n : ℕ} {C : (Fin d → ℝ) → ℝ}
    (hC : Measurable C) :
    Measurable (fun X : Fin n → Fin d → ℝ => omegaBarSqDCopulaOriented C X) := by
  unfold omegaBarSqDCopulaOriented zimmermanAvg
  refine (Finset.univ.measurable_sum (fun c _ => ?_)).div_const _
  exact measurable_copulaCvmAtCorner c (hC.comp (measurable_reflectPoint c))

/-- **The independence-copula rejection rule.** This is the calibrated rule
`rejectCvM` for the independence copula (uniform margins on `[0,1]^d`); by
`rejectCopulaIndependenceCvM_iff_oriented` it is the same event as the rule based on the
corner-oriented statistic at `C = cornerCdf (lowerCorner d)`. -/
noncomputable def rejectCopulaIndependenceCvM (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (α : ℝ) (X : Fin n → Fin d → ℝ) : Prop :=
  rejectCvM hd α X

/-- **The rule is the corner-oriented statistic rule at the independence copula.** This is
the bridge that makes the identity `omegaBarSqDCopulaOriented_independence` a statement about
the test, not merely about the statistic. -/
theorem rejectCopulaIndependenceCvM_iff_oriented (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (α : ℝ) (X : Fin n → Fin d → ℝ) :
    rejectCopulaIndependenceCvM hd α X ↔
      cvmCriticalValue d hd α <
        (n : ℝ) * omegaBarSqDCopulaOriented (cornerCdf (lowerCorner d)) X := by
  simp only [rejectCopulaIndependenceCvM, rejectCvM,
    omegaBarSqDCopulaOriented_independence]

/-- **Unconditional asymptotic size of the independence-copula test.** Under the null law
`cvmSampleMeasure d n` (an iid uniform sample on `[0,1]^d`) the rejection probability tends
to `α`. No parametric-copula assumption, no estimated margins, no PIT hypothesis: this is the
independence-copula null only. -/
theorem rejectCopulaIndependence_asymptotic_size (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (cvmSampleMeasure d n).real
      {X : Fin n → Fin d → ℝ | rejectCopulaIndependenceCvM hd α X}) atTop (𝓝 α) :=
  rejectCvM_asymptotic_size hd hα0 hα1

/-! ## Part 2: the point-process intensity test, conditional on the correctly specified
PIT law -/

/-- **The point-process intensity rejection rule.** Reject the correctly specified intensity
model when the normalized PIT statistic `n · omegaBarSqDIntensity Λ X` exceeds the level-`α`
uniform/CSR critical value. -/
noncomputable def rejectIntensityCvM (Λ : ℝ → ℝ) (α : ℝ)
    (X : Fin n → Fin 1 → ℝ) : Prop :=
  cvmCriticalValue 1 (by norm_num : 1 ≤ 1) α < (n : ℝ) * omegaBarSqDIntensity Λ X

/-- **The intensity rule is the CSR rule applied to the PIT sample.** Purely definitional
(`omegaBarSqDIntensity Λ X = omegaBarSqD (pitPointSample Λ X)` is `rfl`), and the key step
that lets the PIT pushforward act on the rejection event. -/
theorem rejectIntensityCvM_iff_pit (Λ : ℝ → ℝ) (α : ℝ)
    (X : Fin n → Fin 1 → ℝ) :
    rejectIntensityCvM Λ α X ↔
      rejectCvM (d := 1) (n := n) (by norm_num : 1 ≤ 1) α (pitPointSample Λ X) := by
  simp only [rejectIntensityCvM, rejectCvM, omegaBarSqDIntensity_eq_omegaBarSqD]

/-- **Rejection-probability transfer under the correctly specified PIT model.** Let `ν` be a
probability law on `ℝ` and `Λ` a measurable cumulative intensity. If the PIT pushforward of
the iid sample law is the uniform CSR sample law,
`hPIT : (ν^{⊗n}).map (pitPointSample Λ) = cvmSampleMeasure 1 n`, then the rejection
probability of `rejectIntensityCvM Λ α` under `ν^{⊗n}` equals the rejection probability of
the uniform rule under `cvmSampleMeasure 1 n`. `hPIT` is the null hypothesis of the
procedure — the time-change assumption that the model is correctly specified — not a gap in
the argument. -/
theorem intensityCvM_rejection_probability_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Λ : ℝ → ℝ) (hΛ : Measurable Λ)
    (hPIT : (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).map
        (fun X : Fin n → Fin 1 → ℝ => pitPointSample Λ X)
      = cvmSampleMeasure 1 n)
    (α : ℝ) :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
        {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM Λ α X}
      = (cvmSampleMeasure 1 n).real
          {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num : 1 ≤ 1) α U} := by
  have hset : {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM Λ α X}
      = (fun X : Fin n → Fin 1 → ℝ => pitPointSample Λ X) ⁻¹'
          {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num : 1 ≤ 1) α U} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact rejectIntensityCvM_iff_pit Λ α X
  have hmeas : Measurable (fun X : Fin n → Fin 1 → ℝ => pitPointSample Λ X) := by
    unfold pitPointSample
    fun_prop
  rw [hset, Measure.real, Measure.real,
    ← Measure.map_apply hmeas (rejectCvM_measurableSet (d := 1) (by norm_num) α), hPIT]

/-- **Asymptotic size of the point-process intensity test under the correctly specified PIT
model.** The PIT pushforward identity is assumed for every sample size `n` (a single
correctly-specified intensity model, consistent across `n`); then the null rejection
probability under `ν^{⊗n}` tends to `α` by transfer to `rejectCvM_asymptotic_size`. -/
theorem rejectIntensityCvM_asymptotic_size (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Λ : ℝ → ℝ) (hΛ : Measurable Λ)
    (hPIT : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).map
        (fun X : Fin n → Fin 1 → ℝ => pitPointSample Λ X)
      = cvmSampleMeasure 1 n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
        {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM Λ α X}) atTop (𝓝 α) := by
  have hEq : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
          {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM (n := n) Λ α X}
        = (cvmSampleMeasure 1 n).real
            {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num : 1 ≤ 1) α U} :=
    fun n => intensityCvM_rejection_probability_eq (n := n) ν Λ hΛ (hPIT n) α
  simp_rw [hEq]
  exact rejectCvM_asymptotic_size (d := 1) (by norm_num) hα0 hα1

/-- **The identity-intensity case recovers the CSR rule.** With `Λ = id` the PIT does nothing
(`omegaBarSqDIntensity_id`), so the intensity rule is literally the uniform rule. -/
theorem rejectIntensityCvM_id_iff (α : ℝ) (X : Fin n → Fin 1 → ℝ) :
    rejectIntensityCvM id α X ↔
      rejectCvM (d := 1) (n := n) (by norm_num : 1 ≤ 1) α X := by
  simp only [rejectIntensityCvM, rejectCvM, omegaBarSqDIntensity_id]

/-- **Unconditional size in the identity-intensity case.** Taking `Λ = id` and the uniform
sampling law, the intensity rule is the CSR rule, so its null rejection probability tends to
`α` with no PIT hypothesis at all. This exhibits a nontrivial instance of the model assumption
and confirms that the transfer theorem is not vacuous. -/
theorem rejectIntensityCvM_id_asymptotic_size {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (cvmSampleMeasure 1 n).real
      {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM (n := n) id α X}) atTop (𝓝 α) := by
  have hset : ∀ n : ℕ,
      {X : Fin n → Fin 1 → ℝ | rejectIntensityCvM (n := n) id α X}
        = {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num : 1 ≤ 1) α U} := by
    intro n
    ext X
    exact rejectIntensityCvM_id_iff (n := n) α X
  simp_rw [hset]
  exact rejectCvM_asymptotic_size (d := 1) (by norm_num) hα0 hα1

end SteinGate
