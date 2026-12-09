/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The absolute-value sub-Gaussian maximal inequality

`expected_max_subGaussian` (`SltMeasureInfrastructure.lean`) bounds `E[max_{i∈s} X_i] ≤ σ√(2
log|s|)` for a sub-Gaussian family. Obligation #11's chaining assembly needs an *absolute-value*
version, `E[max_{i∈s} |X_i|]`, and the natural route via `expected_sup_abs_le_two_mul` (combining
the positive- and negative-direction bounds) turned out to need an exact zero-achieving index in
`s` — unavailable for the specific families this chaining construction produces (see
`OPEN_OBLIGATIONS.md` Obligation #11 for the full diagnosis).

This file sidesteps that entirely by proving the absolute-value bound *directly*, via the same
soft-max/Jensen argument `expected_max_subGaussian` itself uses, just doubling the union to cover
both `X_i` and `-X_i`. No zero-witness is needed because the argument never separates `sup X` and
`sup(-X)` into two pieces to recombine — it bounds `exp(t · sup|X_i|)` by the doubled sum
directly, pointwise, before integrating. The sub-Gaussian hypothesis `cgf(X_i, t) ≤ t²σ²/2`,
already quantified over *all* `t` in `expected_max_subGaussian`'s own signature, automatically
covers `-X_i` too (since `cgf(-X_i, t) = cgf(X_i, -t)`), so no extra hypothesis is needed beyond
what that theorem already assumes — only the conclusion's constant changes, from `σ√(2 log n)` to
`σ√(2 log(2n))`.
-/
import SteinGate.Chaining.SltMeasureInfrastructure

open Finset Real ProbabilityTheory MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Pointwise soft-max bound for the absolute value**: `exp(t·sup|f_i|) ≤ Σexp(t f_i) +
Σexp(-t f_i)`, via a case split on the sign of the maximizing term. -/
theorem exp_mul_sup'_abs_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (t : ℝ) :
    exp (t * s.sup' hs (fun i => |f i|)) ≤ ∑ i ∈ s, exp (t * f i) + ∑ i ∈ s, exp (-t * f i) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i => |f i|)
  rw [hmax]
  rcases abs_cases (f j) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]
    have h1 : exp (t * f j) ≤ ∑ i ∈ s, exp (t * f i) := by
      apply Finset.single_le_sum (f := fun i => exp (t * f i)) (fun i _ => (exp_pos _).le) hj
    have h2 : (0:ℝ) ≤ ∑ i ∈ s, exp (-t * f i) := Finset.sum_nonneg (fun i _ => (exp_pos _).le)
    linarith
  · rw [heq, show t * -f j = -t * f j from by ring]
    have h1 : exp (-t * f j) ≤ ∑ i ∈ s, exp (-t * f i) := by
      apply Finset.single_le_sum (f := fun i => exp (-t * f i)) (fun i _ => (exp_pos _).le) hj
    have h2 : (0:ℝ) ≤ ∑ i ∈ s, exp (t * f i) := Finset.sum_nonneg (fun i _ => (exp_pos _).le)
    linarith

/-- **The absolute-value sub-Gaussian maximal inequality**: `E[max_{i∈s} |X_i|] ≤ σ√(2 log(2n))`
(where `n = |s|`), under the *same* hypotheses as `expected_max_subGaussian` (the sub-Gaussian
bound `cgf(X_i, t) ≤ t²σ²/2` is quantified over *all* `t`, so it automatically covers `-X_i` too
— no extra hypothesis needed). Proved by the same soft-max/Jensen argument, doubling the union to
cover both `X_i` and `-X_i`, avoiding any need for a zero-achieving index. -/
theorem expected_max_abs_subGaussian {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_sgb : ∀ i ∈ s, ∀ t, ProbabilityTheory.cgf (X i) μ t ≤ t ^ 2 * σ ^ 2 / 2)
    (hX_int_exp : ∀ i ∈ s, ∀ t, Integrable (fun ω => exp (t * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => |X i ω|) ∂μ ≤ σ * sqrt (2 * log (2 * s.card)) := by
  set n := s.card with hn_def
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hs_card
  have hn_ge2 : 2 ≤ n := hs_card
  have h2n_pos : 0 < (2 * n : ℝ) := by positivity
  have hlog2n_pos : 0 < log (2 * n) := by
    apply log_pos
    have : (1:ℝ) < 2 * n := by
      have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn_ge2
      linarith
    exact this
  set t_opt := sqrt (2 * log (2 * n)) / σ with ht_def
  have ht_pos : 0 < t_opt := div_pos (sqrt_pos.mpr (by positivity)) hσ
  have h_algebra : (1 / t_opt) * (log (2 * n) + t_opt ^ 2 * σ ^ 2 / 2) = σ * sqrt (2 * log (2 * n)) := by
    rw [ht_def]
    have h1 : (sqrt (2 * log (2 * n)) / σ) ^ 2 = (2 * log (2 * n)) / σ ^ 2 := by
      rw [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2 * log (2 * n))]
    calc (1 / (sqrt (2 * log (2 * n)) / σ)) * (log (2 * n) + (sqrt (2 * log (2 * n)) / σ) ^ 2 * σ ^ 2 / 2)
        = (σ / sqrt (2 * log (2 * n))) * (log (2 * n) + (2 * log (2 * n)) / σ ^ 2 * σ ^ 2 / 2) := by
          rw [one_div, inv_div, h1]
      _ = (σ / sqrt (2 * log (2 * n))) * (log (2 * n) + log (2 * n)) := by
          congr 1; field_simp
      _ = (σ / sqrt (2 * log (2 * n))) * (2 * log (2 * n)) := by ring
      _ = σ * (2 * log (2 * n) / sqrt (2 * log (2 * n))) := by ring
      _ = σ * sqrt (2 * log (2 * n)) := by
          congr 1
          rw [div_eq_iff (sqrt_ne_zero'.mpr (by positivity : (0:ℝ) < 2 * log (2 * n)))]
          exact (mul_self_sqrt (by positivity : (0:ℝ) ≤ 2 * log (2 * n))).symm
  have hXabs_meas : ∀ i ∈ s, Measurable (fun ω => |X i ω|) := fun i hi => by
    have := (hX_meas i hi).norm
    simpa [Real.norm_eq_abs] using this
  have hsup_int : Integrable (fun ω => s.sup' hs (fun i => |X i ω|)) μ := by
    refine Integrable.mono (integrable_finsetSum s (fun i hi => (hX_int_basic i hi).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs
        hXabs_meas).aestronglyMeasurable using 1
      funext ω; simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h0 : (0:ℝ) ≤ s.sup' hs (fun i => |X i ω|) := by
        obtain ⟨j, hj⟩ := hs
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |X i ω|) hj)
      have hsum0 : (0:ℝ) ≤ ∑ i ∈ s, |X i ω| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      rw [abs_of_nonneg h0, abs_of_nonneg hsum0]
      apply Finset.sup'_le
      intro i hi
      apply Finset.single_le_sum (f := fun k => |X k ω|) (fun k _ => abs_nonneg (X k ω)) hi
  have hMGF_bound : ∀ i ∈ s, (∫ ω, exp (t_opt * X i ω) ∂μ ≤ exp (t_opt ^ 2 * σ ^ 2 / 2))
      ∧ (∫ ω, exp (-t_opt * X i ω) ∂μ ≤ exp (t_opt ^ 2 * σ ^ 2 / 2)) := by
    intro i hi
    constructor
    · have hcgf := hX_sgb i hi t_opt
      unfold ProbabilityTheory.cgf ProbabilityTheory.mgf at hcgf
      calc ∫ ω, exp (t_opt * X i ω) ∂μ
          = exp (log (∫ ω, exp (t_opt * X i ω) ∂μ)) :=
            (exp_log (integral_exp_pos (hX_int_exp i hi t_opt))).symm
        _ ≤ exp (t_opt ^ 2 * σ ^ 2 / 2) := exp_le_exp.mpr hcgf
    · have hcgf := hX_sgb i hi (-t_opt)
      unfold ProbabilityTheory.cgf ProbabilityTheory.mgf at hcgf
      have heq : (-t_opt) ^ 2 * σ ^ 2 / 2 = t_opt ^ 2 * σ ^ 2 / 2 := by ring
      rw [heq] at hcgf
      calc ∫ ω, exp (-t_opt * X i ω) ∂μ
          = exp (log (∫ ω, exp (-t_opt * X i ω) ∂μ)) :=
            (exp_log (integral_exp_pos (hX_int_exp i hi (-t_opt)))).symm
        _ ≤ exp (t_opt ^ 2 * σ ^ 2 / 2) := exp_le_exp.mpr hcgf
  have hsum_int_pos : Integrable (fun ω => ∑ i ∈ s, exp (t_opt * X i ω)) μ :=
    integrable_finsetSum s (fun i hi => hX_int_exp i hi t_opt)
  have hsum_int_neg : Integrable (fun ω => ∑ i ∈ s, exp (-t_opt * X i ω)) μ :=
    integrable_finsetSum s (fun i hi => hX_int_exp i hi (-t_opt))
  have hsup_exp_bound : ∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ ≤
      2 * n * exp (t_opt ^ 2 * σ ^ 2 / 2) := by
    calc ∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ
        ≤ ∫ ω, (∑ i ∈ s, exp (t_opt * X i ω) + ∑ i ∈ s, exp (-t_opt * X i ω)) ∂μ := by
          apply integral_mono_of_nonneg
          · exact ae_of_all μ (fun ω => (exp_pos _).le)
          · exact hsum_int_pos.add hsum_int_neg
          · exact ae_of_all μ (fun ω => exp_mul_sup'_abs_le_sum hs (fun i => X i ω) t_opt)
      _ = ∑ i ∈ s, ∫ ω, exp (t_opt * X i ω) ∂μ + ∑ i ∈ s, ∫ ω, exp (-t_opt * X i ω) ∂μ := by
          rw [integral_add hsum_int_pos hsum_int_neg,
            integral_finsetSum s (fun i hi => hX_int_exp i hi t_opt),
            integral_finsetSum s (fun i hi => hX_int_exp i hi (-t_opt))]
      _ ≤ ∑ i ∈ s, exp (t_opt ^ 2 * σ ^ 2 / 2) + ∑ i ∈ s, exp (t_opt ^ 2 * σ ^ 2 / 2) :=
          add_le_add (Finset.sum_le_sum (fun i hi => (hMGF_bound i hi).1))
            (Finset.sum_le_sum (fun i hi => (hMGF_bound i hi).2))
      _ = 2 * n * exp (t_opt ^ 2 * σ ^ 2 / 2) := by
          simp [Finset.sum_const, hn_def]; ring
  have hsup_exp_int : Integrable (fun ω => exp (t_opt * s.sup' hs (fun i => |X i ω|))) μ := by
    apply Integrable.mono' (hsum_int_pos.add hsum_int_neg)
    · apply Measurable.aestronglyMeasurable
      apply Measurable.exp
      apply Measurable.const_mul
      convert Finset.measurable_sup' hs hXabs_meas using 1
      funext ω; simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (exp_pos _)]
      exact exp_mul_sup'_abs_le_sum hs (fun i => X i ω) t_opt
  have hsup_exp_pos : 0 < ∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ :=
    integral_exp_pos hsup_exp_int
  have h_MGF_chain := mean_le_log_mgf hsup_int ht_pos hsup_exp_int
  have hlog_bound : log (∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ) ≤
      log (2 * n) + t_opt ^ 2 * σ ^ 2 / 2 := by
    calc log (∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ)
        ≤ log (2 * n * exp (t_opt ^ 2 * σ ^ 2 / 2)) := log_le_log hsup_exp_pos hsup_exp_bound
      _ = log (2 * n) + log (exp (t_opt ^ 2 * σ ^ 2 / 2)) := by
          rw [log_mul (by positivity) (exp_pos _).ne']
      _ = log (2 * n) + t_opt ^ 2 * σ ^ 2 / 2 := by rw [log_exp]
  calc ∫ ω, s.sup' hs (fun i => |X i ω|) ∂μ
      ≤ (1 / t_opt) * log (∫ ω, exp (t_opt * s.sup' hs (fun i => |X i ω|)) ∂μ) := h_MGF_chain
    _ ≤ (1 / t_opt) * (log (2 * n) + t_opt ^ 2 * σ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hlog_bound (le_of_lt (one_div_pos.mpr ht_pos))
    _ = σ * sqrt (2 * log (2 * n)) := h_algebra
