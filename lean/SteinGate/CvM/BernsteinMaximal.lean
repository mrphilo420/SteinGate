/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A Bernstein-type maximal inequality (new, not ported)

`lean/SteinGate/SltMeasureInfrastructure.lean`'s `expected_max_subGaussian` bounds
`E[sup_i X_i]` for a finite family with a GLOBAL (all-`t`) sub-Gaussian cgf bound
`cgf (X i) μ t ≤ t²σ²/2`. Paper #11's tightness attempt (evidence_map.md, "confirmed
OBSTRUCTED") found that the corner-indexed CvM empirical-process increments do NOT admit
such a global bound (verified by hand, twice, with concrete numerical counterexamples) —
only a LOCAL one, valid for `|t|` below a threshold set by the increment's bound `b`, via a
Bennett-type Taylor argument. `lean/SteinGate/SltSubGaussian.lean`'s `bernstein_two_sided_of_cgf_bound`
already converts such a local bound into a genuine (two-regime) Bernstein TAIL bound, but
that is a per-pair statement, not a maximal inequality over a finite index set — the piece
still missing for chaining.

This file supplies that missing piece: `expected_max_bernstein`, a maximal inequality for
families with only a LOCAL quadratic cgf bound
`∀ l, |l| ≤ (2Cb)⁻¹ → cgf (X i) μ l ≤ C l² v`, proved via the same Chernoff/Jensen
machinery as `expected_max_subGaussian` but with the optimizing `λ` CLAMPED to the valid
range `(0, (2Cb)⁻¹]` and a case split on whether the unconstrained optimum falls inside or
outside that range (the two classical Bernstein regimes: sub-Gaussian for small deviations,
sub-exponential for large ones).

**Reference.** The mixed sub-Gaussian/sub-exponential maximal-inequality technique is
classical (see e.g. Boucheron–Lugosi–Massart 2013, *Concentration Inequalities*, or
Vershynin 2018, *High-Dimensional Probability*, Ch. 2); Talagrand's generic-chaining
framework (`Talagrand_2014_Upper_and_Lower_Bounds_for_Stochastic_Processes.pdf`, in the
project's reference corpus) is the standard treatment of chaining beyond pure sub-Gaussian
processes.
-/
import Mathlib
import SteinGate.Chaining.SltMeasureInfrastructure

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Core Chernoff step, generic in the choice of `λ`.** For ANY `t_opt` in the valid
    local range `(0, (2Cb)⁻¹]`, the same MGF/Jensen argument `expected_max_subGaussian`
    uses gives `E[sup_i X_i] ≤ (1/t_opt)·(log n + Cv·t_opt²)`. Optimizing `t_opt` (subject
    to the range constraint) is deferred to `expected_max_bernstein`. -/
private lemma bernstein_max_bound_core {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {C v b : ℝ} (hC : 0 < C) (hv : 0 < v) (hb : 0 < b)
    {s : Finset ι} (hs : s.Nonempty)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_cgf : ∀ i ∈ s, ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ → cgf (X i) μ l ≤ C * l ^ 2 * v)
    (hX_int_exp : ∀ i ∈ s, ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * X i ω)) μ)
    {t_opt : ℝ} (ht_pos : 0 < t_opt) (ht_le : t_opt ≤ (2 * C * b)⁻¹) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ (1 / t_opt) * (log s.card + C * v * t_opt ^ 2) := by
  have ht_abs : |t_opt| ≤ (2 * C * b)⁻¹ := by rwa [abs_of_pos ht_pos]
  have hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ := by
    refine Integrable.mono (integrable_finsetSum s (fun i hi => (hX_int_basic i hi).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs (fun i hi => hX_meas i hi)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ i ∈ s, |X i ω| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hs (fun i => X i ω) using 2
  have hMGF_bound : ∀ i ∈ s, ∫ ω, exp (t_opt * X i ω) ∂μ ≤ exp (C * t_opt ^ 2 * v) := by
    intro i hi
    have hcgf := hX_cgf i hi t_opt ht_abs
    unfold cgf at hcgf
    have h_exp_bound := exp_le_exp.mpr hcgf
    unfold mgf at h_exp_bound
    simp only [exp_log (integral_exp_pos (hX_int_exp i hi t_opt ht_abs))] at h_exp_bound
    exact h_exp_bound
  have hsum_int : Integrable (fun ω => ∑ i ∈ s, exp (t_opt * X i ω)) μ :=
    integrable_finsetSum s (fun i hi => hX_int_exp i hi t_opt ht_abs)
  have hsup_exp_bound : ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ ≤
      (s.card : ℝ) * exp (C * t_opt ^ 2 * v) := by
    calc ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ
      _ ≤ ∫ ω, ∑ i ∈ s, exp (t_opt * X i ω) ∂μ := by
          apply integral_mono_of_nonneg
          · exact ae_of_all μ (fun ω => (exp_pos _).le)
          · exact hsum_int
          · exact ae_of_all μ (fun ω => exp_mul_sup'_le_sum hs (fun i => X i ω) t_opt)
      _ = ∑ i ∈ s, ∫ ω, exp (t_opt * X i ω) ∂μ :=
          integral_finsetSum s (fun i hi => hX_int_exp i hi t_opt ht_abs)
      _ ≤ ∑ i ∈ s, exp (C * t_opt ^ 2 * v) := Finset.sum_le_sum (fun i hi => hMGF_bound i hi)
      _ = (s.card : ℝ) * exp (C * t_opt ^ 2 * v) := by simp [Finset.sum_const]
  have hsup_exp_int : Integrable (fun ω => exp (t_opt * s.sup' hs (fun i => X i ω))) μ := by
    apply Integrable.mono' hsum_int
    · apply Measurable.aestronglyMeasurable
      apply Measurable.exp
      apply Measurable.const_mul
      convert Finset.measurable_sup' hs (fun i hi => hX_meas i hi) using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (exp_pos _)]
      exact exp_mul_sup'_le_sum hs (fun i => X i ω) t_opt
  have hsup_exp_pos : 0 < ∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ :=
    integral_exp_pos hsup_exp_int
  have h_MGF_chain := mean_le_log_mgf hsup_int ht_pos hsup_exp_int
  have hn_pos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hlog_bound : log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ) ≤
      log s.card + C * t_opt ^ 2 * v := by
    calc log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ)
      _ ≤ log ((s.card : ℝ) * exp (C * t_opt ^ 2 * v)) := log_le_log hsup_exp_pos hsup_exp_bound
      _ = log s.card + log (exp (C * t_opt ^ 2 * v)) := by
          rw [log_mul hn_pos.ne' (exp_pos _).ne']
      _ = log s.card + C * t_opt ^ 2 * v := by rw [log_exp]
  calc ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
    _ ≤ (1 / t_opt) * log (∫ ω, exp (t_opt * s.sup' hs (fun i => X i ω)) ∂μ) := h_MGF_chain
    _ ≤ (1 / t_opt) * (log s.card + C * t_opt ^ 2 * v) := by
        apply mul_le_mul_of_nonneg_left hlog_bound
        exact le_of_lt (one_div_pos.mpr ht_pos)
    _ = (1 / t_opt) * (log s.card + C * v * t_opt ^ 2) := by ring

/-- **Bernstein maximal inequality.** For a finite family `{X i}_{i∈s}` (`|s|=n≥2`) with
    only a LOCAL quadratic cgf bound `cgf (X i) μ l ≤ C l² v` for `|l| ≤ (2Cb)⁻¹` (rather
    than `expected_max_subGaussian`'s global-in-`l` bound), the expected max is controlled
    by the classical two-regime Bernstein rate: a sub-Gaussian `√(Cv log n)` term plus a
    sub-exponential `Cb log n` term. Proved by clamping the Chernoff-optimal `λ` to the
    valid local range `(0,(2Cb)⁻¹]` and case-splitting on whether the unconstrained
    optimum `√(log n /(Cv))` falls inside it. -/
theorem expected_max_bernstein {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {C v b : ℝ} (hC : 0 < C) (hv : 0 < v) (hb : 0 < b)
    {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_cgf : ∀ i ∈ s, ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ → cgf (X i) μ l ≤ C * l ^ 2 * v)
    (hX_int_exp : ∀ i ∈ s, ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤
      2 * sqrt (C * v * log s.card) + 4 * C * b * log s.card := by
  have hlogn_pos : 0 < log s.card := log_pos (by exact_mod_cast hs_card)
  have hCv_pos : 0 < C * v := mul_pos hC hv
  set t1 : ℝ := sqrt (log s.card / (C * v)) with ht1_def
  have ht1_pos : 0 < t1 := sqrt_pos.mpr (div_pos hlogn_pos hCv_pos)
  have ht1sq : t1 ^ 2 = log s.card / (C * v) := sq_sqrt (le_of_lt (div_pos hlogn_pos hCv_pos))
  set t_opt : ℝ := min t1 (2 * C * b)⁻¹ with htopt_def
  have htopt_pos : 0 < t_opt := lt_min ht1_pos (by positivity)
  have htopt_le : t_opt ≤ (2 * C * b)⁻¹ := min_le_right _ _
  have hcore := bernstein_max_bound_core hC hv hb hs hX_meas hX_int_basic hX_cgf hX_int_exp
    htopt_pos htopt_le
  -- Multiplicative identity avoiding division: `t1 * √(Cv·log n) = log n`.
  have hmul_identity : t1 * sqrt (C * v * log s.card) = log s.card := by
    rw [ht1_def, ← sqrt_mul (le_of_lt (div_pos hlogn_pos hCv_pos))]
    rw [show (log (s.card : ℝ) / (C * v)) * (C * v * log s.card) = (log (s.card : ℝ)) ^ 2 from by
      field_simp]
    exact sqrt_sq (le_of_lt hlogn_pos)
  by_cases hcase : t1 ≤ (2 * C * b)⁻¹
  · have ht_eq : t_opt = t1 := min_eq_left hcase
    rw [ht_eq] at hcore
    have h1 : C * v * t1 ^ 2 = log s.card := by rw [ht1sq]; field_simp
    have hval : (1 / t1) * (log s.card + C * v * t1 ^ 2) = 2 * sqrt (C * v * log s.card) := by
      rw [h1, show (1 / t1) * (log (s.card : ℝ) + log (s.card : ℝ))
            = (log (s.card : ℝ) + log (s.card : ℝ)) / t1 from by ring,
        div_eq_iff ht1_pos.ne']
      linear_combination -2 * hmul_identity
    calc ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
      _ ≤ (1 / t1) * (log s.card + C * v * t1 ^ 2) := hcore
      _ = 2 * sqrt (C * v * log s.card) := hval
      _ ≤ 2 * sqrt (C * v * log s.card) + 4 * C * b * log s.card := by
          have : 0 ≤ 4 * C * b * log s.card := by positivity
          linarith
  · have hcase' : (2 * C * b)⁻¹ < t1 := not_le.mp hcase
    have ht_eq : t_opt = (2 * C * b)⁻¹ := min_eq_right (le_of_lt hcase')
    rw [ht_eq] at hcore
    have hCb_pos : 0 < 2 * C * b := by positivity
    have hval2 : (1 / (2 * C * b)⁻¹) * (log s.card + C * v * ((2 * C * b)⁻¹) ^ 2)
        = 2 * C * b * log s.card + v / (2 * b) := by
      field_simp
    have hinv_pos : (0 : ℝ) < (2 * C * b)⁻¹ := by positivity
    have hprod_lt : (2 * C * b)⁻¹ * (2 * C * b)⁻¹ < t1 * t1 :=
      mul_lt_mul'' hcase' hcase' hinv_pos.le hinv_pos.le
    have ht1sq' : t1 * t1 = log s.card / (C * v) := by rw [← sq, ht1sq]
    rw [ht1sq'] at hprod_lt
    rw [lt_div_iff₀ hCv_pos] at hprod_lt
    have hprod_lt' : C * v < log s.card * ((2 * C * b) * (2 * C * b)) := by
      have heq : (2 * C * b)⁻¹ * (2 * C * b)⁻¹ * (C * v)
          = (C * v) / ((2 * C * b) * (2 * C * b)) := by field_simp
      rw [heq] at hprod_lt
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * C * b) * (2 * C * b))] at hprod_lt
    have h2 : C * v < C * (4 * C * b ^ 2 * log s.card) := by nlinarith [hprod_lt']
    have h3 : v < 4 * C * b ^ 2 * log s.card := lt_of_mul_lt_mul_left h2 hC.le
    have hkey : v / (2 * b) ≤ 2 * C * b * log s.card := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)]
      nlinarith [h3]
    calc ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
      _ ≤ (1 / (2 * C * b)⁻¹) * (log s.card + C * v * ((2 * C * b)⁻¹) ^ 2) := hcore
      _ = 2 * C * b * log s.card + v / (2 * b) := hval2
      _ ≤ 2 * C * b * log s.card + 2 * C * b * log s.card := by linarith [hkey]
      _ = 4 * C * b * log s.card := by ring
      _ ≤ 2 * sqrt (C * v * log s.card) + 4 * C * b * log s.card := by
          have : 0 ≤ 2 * sqrt (C * v * log s.card) := by positivity
          linarith

end SteinGate
