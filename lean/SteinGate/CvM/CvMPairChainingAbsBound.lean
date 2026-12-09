/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The absolute-value multi-base chaining-link bound

Abs-value analog of `CvMPairChainingBound.lean`, built directly from `expected_max_abs_subGaussian`
(`AbsMaxSubGaussian.lean`) instead of `expected_max_subGaussian` — sidestepping the zero-witness
obstruction diagnosed in `OPEN_OBLIGATIONS.md` Obligation #11 entirely, since
`expected_max_abs_subGaussian` needs no zero-achieving index. This is the foundational atom the
rest of the chaining pipeline (level step, multi-level induction, telescoping, anchoring) will be
rebuilt on natively with absolute values, instead of trying to combine two signed bounds
after the fact.
-/
import SteinGate.CvM.CvMPairChainingBound
import SteinGate.Chaining.AbsMaxSubGaussian

open Finset SteinGate ProbabilityTheory MeasureTheory Real
open scoped NNReal

namespace SteinGate

/-- **The multi-base pair-indexed absolute-value maximal inequality**: abs-value analog of
`radCvmProcessRel_pair_finiteSup_expectation_le`, built directly from `expected_max_abs_
subGaussian` — no zero-witness needed. -/
theorem radCvmProcessRel_pair_finiteSup_abs_expectation_le {d : ℕ} {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT2 : 2 ≤ T.card) (σ : ℝ) (hσ : 0 < σ)
    (hvar : ∀ i ∈ T, (∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n ≤ σ ^ 2) :
    ∫ r, T.sup' (Finset.card_pos.mp (by omega))
        (fun i => |radCvmProcessRel (base i) (target i) ω r|) ∂(radSampleMeasure n)
      ≤ σ * Real.sqrt (2 * Real.log (2 * T.card)) := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsg : ∀ i ∈ T, HasSubgaussianMGF (radCvmProcessRel (base i) (target i) ω)
      (((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal) (radSampleMeasure n) :=
    fun i _ => hasSubgaussianMGF_radCvmProcessRel (base i) (target i) ω
  refine expected_max_abs_subGaussian (σ := σ) hσ hTne hT2 ?_ ?_ ?_ ?_
  · intro i _; exact radCvmProcessRel_meas_snd (base i) (target i) ω
  · intro i hi; exact (hsg i hi).integrable
  · intro i hi
    have hcgf := (hsg i hi).cgf_le
    have hle : ((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal
        ≤ (σ ^ 2).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      exact hvar i hi
    intro t
    calc cgf (radCvmProcessRel (base i) (target i) ω) (radSampleMeasure n) t
        ≤ ↑(((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal) * t ^ 2 / 2 :=
          hcgf t
      _ ≤ (σ ^ 2) * t ^ 2 / 2 := by
          gcongr
          rw [show σ ^ 2 = ((σ ^ 2).toNNReal : ℝ) from (Real.coe_toNNReal _ (by positivity)).symm]
          exact_mod_cast hle
      _ = t ^ 2 * σ ^ 2 / 2 := by ring
  · intro i hi; exact fun t => (hsg i hi).integrable_exp_mul t

/-- **The absolute-value multi-base chaining-link atom**: abs-value analog of
`radCvmProcessRel_pair_link_bound`, specializing `radCvmProcessRel_pair_finiteSup_abs_
expectation_le` with `cvmIncrement_diff_sq_mean_le`'s variance bound. -/
theorem radCvmProcessRel_pair_link_abs_bound {d : ℕ} {n : ℕ} (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n) {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT2 : 2 ≤ T.card) (ε : ℝ) (hε : 0 < ε)
    (hcorner : ∀ i ∈ T, (target i).1 = (base i).1)
    (hdis : ∀ i ∈ T, ((univ.filter (fun k => cornerLe (target i).1 (ω k) (target i).pt ≠
      cornerLe (target i).1 (ω k) (base i).pt)).card : ℝ) / n ≤ ε)
    (hcdf : ∀ i ∈ T, |cornerCdf (target i).1 (target i).pt - cornerCdf (base i).1 (base i).pt|
      ≤ ε) :
    ∫ r, T.sup' (Finset.card_pos.mp (by omega))
        (fun i => |radCvmProcessRel (base i) (target i) ω r|) ∂(radSampleMeasure n)
      ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log (2 * T.card)) := by
  have hσsq : (0 : ℝ) < ε + 3 * ε ^ 2 := by positivity
  have hσ : (0 : ℝ) < Real.sqrt (ε + 3 * ε ^ 2) := Real.sqrt_pos.mpr hσsq
  refine radCvmProcessRel_pair_finiteSup_abs_expectation_le ω base target hT2 _ hσ ?_
  intro i hi
  rw [Real.sq_sqrt hσsq.le]
  have hbound := cvmIncrement_diff_sq_mean_le (base i) (target i) (base i) (hcorner i hi)
    ω hn ε hε.le (hdis i hi) (hcdf i hi)
  have heq : ∀ k, cvmIncrement (target i) (base i) (ω k) - cvmIncrement (base i) (base i) (ω k)
      = cvmIncrement (target i) (base i) (ω k) := by
    intro k
    rw [cvmIncrement_self_eq_zero]; ring
  calc (∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n
      = (∑ k, (cvmIncrement (target i) (base i) (ω k)
          - cvmIncrement (base i) (base i) (ω k)) ^ 2) / n := by
        congr 1; apply Finset.sum_congr rfl; intro k _; rw [heq k]
    _ ≤ ε + 3 * ε ^ 2 := hbound

end SteinGate
