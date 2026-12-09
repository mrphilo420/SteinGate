/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# PIT calibration: the classical null limit for the PIT CvM statistic

`CvM/PitNullLaw.lean` proves that, for an i.i.d. sample from a probability measure
`ν` with continuous CDF, the law of the PIT statistic `pitCvmCdf ν` is the law of
`omegaBarSqD` under the uniform sample measure `cvmSampleMeasure 1 n`. This module
composes that transport with the existing general-`d` null limit
(`cvm_normStat_tendsto_limitQuadratic`, at `d = 1`) to obtain the classical
Cramér–von Mises null limit for the calibrated statistic:

`n · pitCvmCdf ν X  ⇒  cvmLimitQ(ν_1, Ĝ)`  in the repository's outer-expectation
language, for every bounded uniformly continuous test function `g`.

**Scope.** The law `ν` is the true continuous-CDF law; the estimated-parameter
(`F_θ̂`) case is not covered. The statement is the outer-expectation limit, not a
tight Borel weak-convergence statement.

## Roadmap

- ✔ `measurable_pitCvmCdf`
- ✔ `pitCvm_outerExpectation_eq_uniform` — per-`n` outer-expectation transport
- ✔ `pitCvm_normStat_tendsto_limitQuadratic` — the calibrated null limit
- ✗ estimated-parameter null law
-/
import SteinGate.CvM.PitNullLaw
import SteinGate.CvM.CvMQuadraticLimit

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SteinGate

variable {n : ℕ}

/-- Measurability of `pitCvmCdf ν`. -/
theorem measurable_pitCvmCdf (ν : Measure ℝ)
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measurable (fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X) := by
  unfold pitCvmCdf
  exact measurable_omegaBarSqD.comp (measurable_pitSampleCdf ν hcont)

/-- **Per-`n` transport of the outer expectation.** Under `ν^{⊗n}`, the PIT
statistic has the same bounded-test-function expectation as `omegaBarSqD` under
the uniform sample law. -/
theorem pitCvm_outerExpectation_eq_uniform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_meas : Measurable g) :
    outerExpectationReal
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
        (fun X => g ((n : ℝ) * pitCvmCdf ν X)) C
      = outerExpectationReal (cvmSampleMeasure 1 n)
          (fun U => g ((n : ℝ) * omegaBarSqD U)) C := by
  have hmeas1 : Measurable (fun X : Fin n → Fin 1 → ℝ =>
      g ((n : ℝ) * pitCvmCdf ν X)) :=
    hg_meas.comp (measurable_const.mul (measurable_pitCvmCdf ν hcont))
  have hmeas2 : Measurable (fun U : Fin n → Fin 1 → ℝ =>
      g ((n : ℝ) * omegaBarSqD U)) :=
    hg_meas.comp (measurable_const.mul measurable_omegaBarSqD)
  have hb1 : ∀ X : Fin n → Fin 1 → ℝ, |g ((n : ℝ) * pitCvmCdf ν X)| ≤ C :=
    fun X => hg_bdd _
  have hb2 : ∀ U : Fin n → Fin 1 → ℝ, |g ((n : ℝ) * omegaBarSqD U)| ≤ C :=
    fun U => hg_bdd _
  rw [outerExpectationReal_eq_integral_of_measurable _ hmeas1 hC hb1,
    outerExpectationReal_eq_integral_of_measurable _ hmeas2 hC hb2]
  -- rewrite the uniform integral as the pushforward integral
  rw [← integral_map (μ := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
    (φ := fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X)
    (f := fun q : ℝ => g ((n : ℝ) * q))
    (measurable_pitCvmCdf ν hcont).aemeasurable
    (hg_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable]
  rw [map_pitCvmCdf_eq ν hcont]
  rw [integral_map (μ := cvmSampleMeasure 1 n)
    (φ := fun U : Fin n → Fin 1 → ℝ => omegaBarSqD U)
    (f := fun q : ℝ => g ((n : ℝ) * q))
    measurable_omegaBarSqD.aemeasurable
    (hg_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable]

/-- **The calibrated null limit.** For an i.i.d. sample from any probability
measure with continuous CDF, `n · pitCvmCdf ν` has the same outer-expectation
limit as the classical uniform Cramér–von Mises statistic. -/
theorem pitCvm_normStat_tendsto_limitQuadratic (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x))
    (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
        (fun X => g ((n : ℝ) * pitCvmCdf ν X)) C)
      atTop (𝓝 (∫ G, g (cvmLimitQ (cvmIndexMeasure 1) G) ∂(cvmLimitProcess 1))) := by
  have hg_meas : Measurable g := by
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro x ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hg_uc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h : |g y - g x| ≤ ε / 2 := by
        have h1 := hδ' x y (by simpa [Real.dist_eq, abs_sub_comm] using hy.le)
        simpa [abs_sub_comm] using h1
      rw [Real.dist_eq]
      linarith
    exact hg_cont.measurable
  have hEq : ∀ n : ℕ, outerExpectationReal
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
      (fun X => g ((n : ℝ) * pitCvmCdf ν X)) C
      = outerExpectationReal (cvmSampleMeasure 1 n)
          (fun U => g ((n : ℝ) * omegaBarSqD U)) C :=
    fun n => pitCvm_outerExpectation_eq_uniform ν hcont g C hC hg_bdd hg_meas
  simp_rw [hEq]
  exact @cvm_normStat_tendsto_limitQuadratic 1 (by norm_num)
    ⟨(fun _ => false, fun _ => ⟨0, by norm_num⟩)⟩ g C hC hg_bdd hg_uc

end SteinGate
