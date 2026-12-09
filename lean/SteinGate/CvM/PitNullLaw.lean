/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# PIT null law: the product pushforward and the statistic transfer

`CvM/PitQuantile.lean` proves the one-sample probability integral transform:
for a probability measure `ν` with continuous CDF, `cdf ν` pushes `ν` forward to
the uniform law on `(0,1)`. This module propagates that to an i.i.d. sample and to
the CvM statistic.

* `map_pitSampleCdf_pi` — the coordinatewise PIT map sends the `n`-fold product
  `ν^{⊗n}` to the uniform sample measure `cvmSampleMeasure 1 n`. The proof is two
  applications of `Measure.pi_map_pi` (once over the sample index, once over the
  one-dimensional coordinate) plus `uniformOnOpenUnitInterval = uniformOnUnitInterval`
  and `cvmP_eq_pi`.
* `map_pitCvmCdf_eq` — consequently the law of `pitCvmCdf ν X` under `ν^{⊗n}` is
  the law of `omegaBarSqD U` under the uniform sample measure. This is the
  distributional bridge from the PIT calibration statistic to the existing
  general-`d` null law (`cvm_normStat_tendsto_limitQuadratic`).

**Scope.** This is the null-law transport, not an estimated-parameter theory: `ν`
is the true law and its CDF is continuous. The fitted-`F_θ̂` case remains open, as
does the final rewriting of the outer-expectation limit in terms of `pitCvmCdf`.

## Roadmap

- ✔ `measurable_pitSampleCdf`
- ✔ `map_pitSampleCdf_pi` — product PIT law
- ✔ `map_pitCvmCdf_eq` — statistic-level law transfer
- ⏳ the outer-expectation limit for `pitCvmCdf` (rewrite of the existing null law)
- ✗ estimated-parameter PIT theory
-/
import SteinGate.CvM.PitQuantile
import SteinGate.CvM.CvMOmegaBarMeasurable
import SteinGate.CvM.CvMIndexLipschitz
import SteinGate.CvM.CvMBernsteinIncrement

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

variable {n : ℕ}

/-- **Measurability of the PIT sample map.** Each coordinate is `cdf ν ∘ X i 0`. -/
theorem measurable_pitSampleCdf (ν : Measure ℝ)
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measurable (fun X : Fin n → Fin 1 → ℝ => pitSampleCdf ν X) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun _ => ?_
  simp only [pitSampleCdf]
  exact hcont.measurable.comp
    ((measurable_pi_apply (a := (0 : Fin 1))).comp (measurable_pi_apply (a := i)))

/-- **The product PIT law.** If `ν` has continuous CDF, the coordinatewise PIT map
sends the `n`-fold product law `ν^{⊗n}` to the uniform sample measure
`cvmSampleMeasure 1 n`. -/
theorem map_pitSampleCdf_pi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measure.map (fun X : Fin n → Fin 1 → ℝ => pitSampleCdf ν X)
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
      = cvmSampleMeasure 1 n := by
  -- the one-sample map `x ↦ fun j => cdf ν (x 0)`
  set f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ => ProbabilityTheory.cdf ν (x 0) with hf
  have hf_meas : Measurable f := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact hcont.measurable.comp (measurable_pi_apply (a := (0 : Fin 1)))
  -- one sample: `f` pushes `ν` to the uniform law
  have hsingle : Measure.map f (Measure.pi (fun _ : Fin 1 => ν))
      = Measure.pi (fun _ : Fin 1 => uniformOnOpenUnitInterval) := by
    have hmap : Measure.map (fun x : Fin 1 → ℝ => fun _ => ProbabilityTheory.cdf ν (x 0))
        (Measure.pi (fun _ : Fin 1 => ν)) =
        Measure.pi (fun _ : Fin 1 => Measure.map (fun x : ℝ => ProbabilityTheory.cdf ν x) ν) := by
      have h := Measure.pi_map_pi (μ := fun _ : Fin 1 => ν)
        (f := fun _ (x : ℝ) => ProbabilityTheory.cdf ν x)
        (fun _ => hcont.measurable.aemeasurable)
      have hfun : (fun x : Fin 1 → ℝ => fun _ : Fin 1 => ProbabilityTheory.cdf ν (x 0))
          = (fun x : Fin 1 → ℝ => fun j : Fin 1 => ProbabilityTheory.cdf ν (x j)) := by
        funext x j
        rw [Subsingleton.elim j 0]
      rw [hfun]
      exact h
    rw [hmap]
    rw [map_cdf_eq_uniform_of_continuous ν hcont]
  -- the full sample: `f` applied coordinatewise
  calc Measure.map (fun X : Fin n → Fin 1 → ℝ => pitSampleCdf ν X)
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
      = Measure.map (fun X : Fin n → Fin 1 → ℝ => fun i => f (X i))
          (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))) := by
        rfl
    _ = Measure.pi (fun _ : Fin n => Measure.map f (Measure.pi (fun _ : Fin 1 => ν))) := by
        exact Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν))
          (f := fun _ => f) (fun _ => hf_meas.aemeasurable)
    _ = Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => uniformOnOpenUnitInterval)) := by
        rw [hsingle]
    _ = cvmSampleMeasure 1 n := by
        rw [cvmSampleMeasure]
        have hinner : (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => uniformOnOpenUnitInterval))
            = fun _ : Fin n => cvmP 1 := by
          funext i
          rw [uniformOnOpenUnitInterval_eq_uniformOnUnitInterval]
          change Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = cvmP 1
          rw [cvmP_eq_pi 1]
        rw [hinner]

/-- **The statistic-level PIT law.** Under the i.i.d. law `ν^{⊗n}`, the PIT CvM
statistic `pitCvmCdf ν` has the same law as `omegaBarSqD` under the uniform
sample measure `cvmSampleMeasure 1 n`. -/
theorem map_pitCvmCdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x => ProbabilityTheory.cdf ν x)) :
    Measure.map (fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X)
        (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 1 => ν)))
      = Measure.map (fun U : Fin n → Fin 1 → ℝ => omegaBarSqD U)
          (cvmSampleMeasure 1 n) := by
  have hcomp : (fun X : Fin n → Fin 1 → ℝ => pitCvmCdf ν X)
      = (fun U : Fin n → Fin 1 → ℝ => omegaBarSqD U) ∘
          (fun X : Fin n → Fin 1 → ℝ => pitSampleCdf ν X) := rfl
  rw [hcomp, ← Measure.map_map measurable_omegaBarSqD
    (measurable_pitSampleCdf ν hcont)]
  rw [map_pitSampleCdf_pi ν hcont]

end SteinGate
