/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Rademacher-conditional sub-Gaussian instance for `cvmIncrement`

`OPEN_OBLIGATIONS.md` Obligation #11's continuum-lifting obstruction traced through five
research passes to symmetrization: the *raw* `cvmIncrement` process is not sub-Gaussian in the
sharp (distance-scaled) sense (a concrete MGF counterexample rules this out), but the
**Rademacher-symmetrized** process — replacing each sample's contribution by an independent,
fair random *sign* times its (fixed, data-determined) magnitude — genuinely is, unconditionally,
via the elementary inequality `cosh x ≤ exp(x²/2)` (no counterexample applies, since only the
*sign* is random here, not *whether* a term activates — the Bernoulli-type randomness that broke
the sharp bound for the raw process is gone).

This file builds that Rademacher sub-Gaussian instance for fixed (real-valued) weights, then
specializes it to `cvmIncrement`. Combined with `lean/SteinGate/GineNickl/Symmetrization.lean::
symmetrization_chebyshev_outer` (already proved, uncountable-index, outer-probability — Ossiander's
actual Lemma 3.1), this is the first piece of a genuinely sound (not just plausible) path to
closing the residual's continuum-sup obstruction.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.GineNickl.GineNicklOssianderConcreteInstance

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-! ## The fair-coin (Rademacher sign) measure on `Bool` -/

/-- **The fair-coin measure on `Bool`**: `radMeasure {true} = radMeasure {false} = 1/2`. -/
noncomputable def radMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure radMeasure := by
  constructor
  simp only [radMeasure, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- **The Rademacher sign**: `+1` on `true`, `-1` on `false`. -/
noncomputable def radSign (b : Bool) : ℝ := if b then 1 else -1

theorem radSign_meas : Measurable radSign := by fun_prop

theorem radSign_bounded (b : Bool) : radSign b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> simp [radSign]

/-- **`radMeasure`'s mass on each singleton is `1/2`.** -/
theorem radMeasure_real_singleton (b : Bool) : radMeasure.real {b} = 1 / 2 := by
  cases b <;>
    simp [radMeasure, measureReal_def, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply']

/-- **`radMeasure` integrates any function on `Bool` as the fair average.** -/
theorem integral_radMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂radMeasure = (f true + f false) / 2 := by
  have hf_int : Integrable f radMeasure := by
    apply Integrable.of_mem_Icc (min (f true) (f false)) (max (f true) (f false))
      (Measurable.aemeasurable (by fun_prop))
    filter_upwards with b
    cases b <;> simp
  rw [integral_fintype hf_int, Fintype.sum_bool]
  rw [radMeasure_real_singleton, radMeasure_real_singleton]
  ring

/-! ## The Rademacher-weighted sub-Gaussian instance, fixed real weight -/

/-- **`radMeasure` is invariant under Boolean negation.** -/
theorem radMeasure_map_not : radMeasure.map (fun b => !b) = radMeasure := by
  have hnot_meas : Measurable (fun b : Bool => !b) := by fun_prop
  unfold radMeasure
  rw [Measure.map_add _ _ hnot_meas, Measure.map_smul _ hnot_meas.aemeasurable,
    Measure.map_smul _ hnot_meas.aemeasurable,
    Measure.map_dirac' hnot_meas true, Measure.map_dirac' hnot_meas false]
  simp only [Bool.not_true, Bool.not_false]
  rw [add_comm]

/-- **`a * radSign` is symmetric under `radMeasure`**, for any fixed real `a`. -/
theorem radMeasure_map_weighted_symm (a : ℝ) :
    radMeasure.map (fun b => a * radSign b) = radMeasure.map (fun b => -(a * radSign b)) := by
  have hkey : (fun b => -(a * radSign b)) = (fun b => a * radSign b) ∘ (fun b => !b) := by
    funext b
    cases b <;> simp [radSign]
  rw [hkey, ← Measure.map_map (by fun_prop) (by fun_prop), radMeasure_map_not]

/-- **The Rademacher-weighted term `a * radSign` is sub-Gaussian with the *sharp* parameter
`a²`.** This is the key mechanism: for a *fixed* real `a`, `a * radSign` is bounded exactly by
`|a|` and symmetric, so `hasSubgaussianMGF_of_bounded_symmetric` gives sub-Gaussianity with
parameter `|a|² = a²` — the sharp bound, valid for *all* `t` (no restriction), unlike any bound
available for the raw (unsymmetrized) `cvmIncrement`. -/
theorem hasSubgaussianMGF_radWeighted (a : ℝ) :
    HasSubgaussianMGF (fun b => a * radSign b) (‖a‖₊ ^ 2) radMeasure := by
  have hbdd : ∀ᵐ b ∂radMeasure, a * radSign b ∈ Set.Icc (-|a|) (|a|) := by
    filter_upwards with b
    have hb := radSign_bounded b
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha]; constructor <;> nlinarith [hb.1, hb.2]
    · rw [ha]; constructor <;> nlinarith [hb.1, hb.2]
  have hsym : radMeasure.map (fun b => a * radSign b)
      = radMeasure.map (fun b => -(a * radSign b)) := radMeasure_map_weighted_symm a
  have hbase := hasSubgaussianMGF_of_bounded_symmetric (μ := radMeasure)
    (X := fun b => a * radSign b) (by fun_prop) (abs_nonneg a) hbdd hsym
  have hnorm_eq : (‖|a|‖₊ : ℝ≥0) = ‖a‖₊ := by
    apply NNReal.coe_injective
    simp [Real.norm_eq_abs]
  rwa [hnorm_eq] at hbase

/-! ## The `n`-fold product Rademacher sample, and the weighted-sum sub-Gaussian instance -/

/-- **The `n`-fold product Rademacher measure**: `n` independent fair coins. -/
noncomputable def radSampleMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n => radMeasure)

instance radSampleMeasure_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (radSampleMeasure n) := by
  unfold radSampleMeasure; infer_instance

/-- **The `i`-th Rademacher-weighted coordinate is sub-Gaussian on the product space**, lifted
from `hasSubgaussianMGF_radWeighted` via the coordinate projection being measure-preserving. -/
theorem hasSubgaussianMGF_radWeighted_coord {n : ℕ} (i : Fin n) (a : ℝ) :
    HasSubgaussianMGF (fun ε : Fin n → Bool => a * radSign (ε i)) (‖a‖₊ ^ 2)
      (radSampleMeasure n) := by
  have hmp : MeasurePreserving (fun ε : Fin n → Bool => ε i) (radSampleMeasure n) radMeasure := by
    unfold radSampleMeasure
    exact MeasureTheory.measurePreserving_eval _ i
  have hbase := hasSubgaussianMGF_radWeighted a
  have heq : HasSubgaussianMGF (fun b => a * radSign b) (‖a‖₊ ^ 2)
      ((radSampleMeasure n).map (fun ε => ε i)) := by
    rwa [hmp.map_eq]
  simpa [Function.comp_def] using HasSubgaussianMGF.of_map hmp.measurable.aemeasurable heq

/-- **The Rademacher-weighted sum, for fixed real weights `a : Fin n → ℝ`, is sub-Gaussian with
the sharp parameter `∑ᵢ aᵢ²`.** This is the key composition: `n` independent, individually sharp
sub-Gaussian coordinates sum to a sub-Gaussian process with the *summed* (still sharp) parameter
— via Mathlib's `HasSubgaussianMGF.sum_of_iIndepFun`. -/
theorem hasSubgaussianMGF_radWeighted_sum {n : ℕ} (a : Fin n → ℝ) :
    HasSubgaussianMGF (fun ε : Fin n → Bool => ∑ i, a i * radSign (ε i))
      (∑ i, ‖a i‖₊ ^ 2) (radSampleMeasure n) := by
  have hindep_coord : iIndepFun (fun i (ε : Fin n → Bool) => ε i) (radSampleMeasure n) := by
    unfold radSampleMeasure
    exact iIndepFun_pi (μ := fun _ : Fin n => radMeasure)
      (X := fun _ : Fin n => (id : Bool → Bool)) (fun _ => measurable_id.aemeasurable)
  have hindep : iIndepFun (fun i (ε : Fin n → Bool) => a i * radSign (ε i)) (radSampleMeasure n) :=
    hindep_coord.comp (fun i b => a i * radSign b) (fun i => by fun_prop)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (μ := radSampleMeasure n)
    (X := fun i (ε : Fin n → Bool) => a i * radSign (ε i)) hindep
    (c := fun i => ‖a i‖₊ ^ 2) (s := Finset.univ)
    (fun i _ => hasSubgaussianMGF_radWeighted_coord i (a i))
  simpa using hsum

/-! ## The conditional Rademacher sub-Gaussian instance for `cvmIncrement` -/

/-- **The Rademacher-symmetrized `cvmProcessRel`, conditional on a fixed sample `ω`.** -/
noncomputable def radCvmProcessRel {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (ε : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹.sqrt * ∑ i, cvmIncrement j l0 (ω i) * radSign (ε i)

/-- **The Rademacher-symmetrized `cvmProcessRel`, conditional on a fixed sample `ω`, is
genuinely (unrestricted-`t`) sub-Gaussian with the *sharp*, empirical parameter
`(1/n)·∑ᵢ cvmIncrement(j,l0)(ωᵢ)²`.** This is the resolution: the raw (unsymmetrized)
`cvmProcessRel` only has the crude, non-shrinking Hoeffding bound
(`cvmIncrement_local_cgf_bound`, `|t| ≤ 1/2`); this symmetrized version is sub-Gaussian for
*every* `t`, with the actual (data-dependent, shrinking-with-distance-in-expectation) empirical
second moment as its variance proxy — no counterexample applies, since the randomness here is
purely in the *sign*, not in *whether* a term activates. -/
theorem hasSubgaussianMGF_radCvmProcessRel {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) :
    HasSubgaussianMGF (radCvmProcessRel l0 j ω)
      (((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal) (radSampleMeasure n) := by
  unfold radCvmProcessRel
  have hbase := hasSubgaussianMGF_radWeighted_sum (fun i => cvmIncrement j l0 (ω i))
  have hscaled := hbase.const_mul ((n : ℝ)⁻¹.sqrt)
  have hc : NNReal.mk (((n : ℝ)⁻¹.sqrt) ^ 2) (sq_nonneg _) * (∑ i, ‖cvmIncrement j l0 (ω i)‖₊ ^ 2)
      = ((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm]
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    have hsum : (∑ i, ‖cvmIncrement j l0 (ω i)‖ ^ 2) = ∑ i, cvmIncrement j l0 (ω i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsum]; ring
  exact hc ▸ hscaled

end SteinGate
