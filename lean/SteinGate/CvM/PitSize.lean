/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# PIT calibration: asymptotic size of the calibrated rejection rule

`CvM/PitNullLimit.lean` transports the *outer expectations* of bounded uniformly
continuous test functions. This module transports the *rejection event* itself:
for a probability law `ν` with continuous CDF, the calibrated rule

`rejectPitCvM ν α X  ⟺  cvmCriticalValue 1 α < n · pitCvmCdf ν X`

has asymptotic null size `α`, because the PIT law identifies its rejection
probability with the uniform-sample rejection probability
`(cvmSampleMeasure 1 n).real {U | rejectCvM α U}` (whose limit is `α` by
`rejectCvM_asymptotic_size`).

**Scope.** Null size only. Power/consistency for the calibrated rule needs the
population PIT discrepancy under an alternative and is not claimed here; the
estimated-parameter case is also out of scope.

## Roadmap

- ✔ `rejectPitCvM`
- ✔ `pitCvm_rejection_probability_eq`
- ✔ `rejectPitCvM_asymptotic_size`
- ✗ power/consistency, estimated-parameter theory
-/
import SteinGate.CvM.PitNullLimit
import SteinGate.CvM.GeneralDCvMTest

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SteinGate

/-- The one-dimensional CvM index is nonempty (all-false corner, origin point). -/
instance cvmIndex_one_nonempty : Nonempty (CvMIndex 1) :=
  ⟨(fun _ => false, fun _ => ⟨0, by norm_num⟩)⟩

variable {n : ℕ}

/-- **The calibrated rejection rule.** Reject when the PIT CvM statistic exceeds
the uniform critical value at level `α`. -/
noncomputable def rejectPitCvM (ν : Measure ℝ) (α : ℝ)
    (X : Fin n → Fin 1 → ℝ) : Prop :=
  cvmCriticalValue 1 (by norm_num : 1 ≤ 1) α < (n : ℝ) * pitCvmCdf ν X

/-- **Rejection probabilities agree.** The calibrated rule under `ν^{⊗n}` has the
same rejection probability as the uniform rule under `cvmSampleMeasure 1 n`. -/
theorem pitCvm_rejection_probability_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) (α : ℝ) :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
        {X : Fin n → Fin 1 → ℝ | rejectPitCvM ν α X}
      = (cvmSampleMeasure 1 n).real
          {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num) α U} := by
  set s : Set ℝ := {q : ℝ | cvmCriticalValue 1 (by norm_num : 1 ≤ 1) α < (n : ℝ) * q}
    with hsdef
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hleft : {X : Fin n → Fin 1 → ℝ | rejectPitCvM ν α X}
      = (fun X => pitCvmCdf ν X) ⁻¹' s := rfl
  have hright : {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num) α U}
      = (fun U => omegaBarSqD U) ⁻¹' s := rfl
  rw [hleft, hright]
  have hmap1 : (Measure.map (fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X)
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))).real s
      = (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
          ((fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X) ⁻¹' s) := by
    simp only [Measure.real, Measure.map_apply (measurable_pitCvmCdf ν hcont) hs]
  have hmap2 : (Measure.map (fun U : Fin n → Fin 1 → ℝ => omegaBarSqD U)
        (cvmSampleMeasure 1 n)).real s
      = (cvmSampleMeasure 1 n).real
          ((fun U : Fin n → Fin 1 → ℝ => omegaBarSqD U) ⁻¹' s) := by
    simp only [Measure.real, Measure.map_apply measurable_omegaBarSqD hs]
  rw [← hmap1, ← hmap2, map_pitCvmCdf_eq ν hcont]

/-- **Asymptotic null size of the calibrated rule.** For every probability law
with continuous CDF, `rejectPitCvM ν α` rejects with probability tending to `α`
under the null `ν^{⊗n}`. -/
theorem rejectPitCvM_asymptotic_size (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
        {X : Fin n → Fin 1 → ℝ | rejectPitCvM ν α X}) atTop (𝓝 α) := by
  have hEq : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))).real
          {X : Fin n → Fin 1 → ℝ | rejectPitCvM ν α X}
        = (cvmSampleMeasure 1 n).real
            {U : Fin n → Fin 1 → ℝ | rejectCvM (d := 1) (by norm_num) α U} :=
    fun n => pitCvm_rejection_probability_eq ν hcont α
  simp_rw [hEq]
  exact rejectCvM_asymptotic_size (d := 1) (by norm_num) hα0 hα1

end SteinGate
