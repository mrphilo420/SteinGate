/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Product formula, `d = 1` corner regression, uniform helpers, and Chiu–Liu symmetric discrepancy

Factorizes the `2^d`-corner averages in `omegaBarSqD_computing_formula`
(`GeneralDCvMOmegaBarComputingFormula.lean`) over coordinates into an `O(n² d)` product
formula free of corner sums, establishes the exact `d = 1` equivalence with the single-corner
and classical Cramér–von Mises statistics (`D1RegressionTheorem.lean`), provides reusable
one-dimensional uniform and product-measure integral helpers over `uniformOnUnitInterval` /
`cvmUnitNu` / `dataMeasure` (`GeneralNHAtomlessWiring.lean`), and identifies `n · ω̄²_d` with
the Chiu–Liu (2009) / Hickernell (1998) squared symmetric `L²` discrepancy `SD₂²` and its
reproducing-kernel quadratic form `‖μ_n − ν‖²_K`.

## Roadmap

- ✔ `c1D1`, `sum_corner_prod_eq`, `one_sub_max_add_refl` — corner product factorization primitives
- ✔ `pairFactorAvg_eq_prod`, `crossFactorAvg_eq_prod`, `omegaBarSqD_product_formula` — `O(n² d)` product formula
- ✔ `omegaBarSqD_d1_eq_cvmAtCorner_c0`, `cvmAtCorner_d1_c1_eq_c0`, `omegaBarSqD_d1_eq_classical` — `d = 1` collapse
- ✔ `cvmUnitNu`, `cvmUnitNu_eq_cvmP`, `cvmUnif_integral_eq`, `cvmCross_integral_1d`,
  `cvmAbs_inner_integral`, `cvmPair_integral_1d`, `cvmIntegral_eval_dataMeasure`,
  `cvmIntegral_pair_dataMeasure`, `cvmIntegral_prod_pair_eq_pow`,
  `cvmIntegrable_of_inCube_bound` — 1D and `dataMeasure` integration helpers
- ✔ `sdSq`, `omegaBarSqD_eq_sdSq_div`, `statistic_eq_scaled_sdSq`,
  `statistic_eq_scaled_sdSq_ae` — Chiu–Liu symmetric discrepancy identification
- ✔ `sdKernel`, `sdKernel_factor_integral`, `sdKernel_integral`, `sdKernel_double_integral`,
  `kernelForm`, `cvmEmpMeasure`, `integral_cvmEmpMeasure`, `kernelForm_emp_emp`,
  `kernelForm_emp_nu`, `kernelForm_nu_emp`, `kernelForm_nu_nu`,
  `sdSq_eq_kernel_quadratic_form`, `statistic_eq_scaled_kernel_quadratic_form` — RKHS quadratic form
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.CvM.D1RegressionTheorem
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily
import SteinGate.CvM.CvMCoreMeasure

open MeasureTheory ProbabilityTheory Filter Finset SteinGate
open scoped ENNReal NNReal

namespace SteinGate

/-! ### Product form of the computing formula -/

/-- The high corner in dimension `1`: every coordinate is `true`. -/
def c1D1 : Corner 1 := fun _ => true

/-- Sum over all `2^d` corners of a product over coordinates equals the product over
coordinates of the coordinatewise `false + true` sums. -/
theorem sum_corner_prod_eq {d : ℕ} (f : Fin d → Bool → ℝ) :
    ∑ c : Corner d, ∏ k, f k (c k) = ∏ k, (f k false + f k true) := by
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  simp only [Fintype.sum_bool] at h
  have hcomm : ∀ k : Fin d, f k true + f k false = f k false + f k true :=
    fun k => add_comm (f k true) (f k false)
  rw [Finset.prod_congr rfl (fun k _ => hcomm k)] at h
  exact h.symm

/-- Reflecting both coordinates around `1/2` adds `1 - max (1 - a) (1 - b)` and `1 - max a b`
to `1 - |a - b|`. -/
theorem one_sub_max_add_refl (a b : ℝ) :
    (1 - max (1 - a) (1 - b)) + (1 - max a b) = 1 - |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_left (by linarith), max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- The corner-orbit average of `pairFactorGen` factors as `2⁻ᵈ ∏ₖ (1 - |aₖ - bₖ|)`. -/
theorem pairFactorAvg_eq_prod {d : ℕ} (a b : Fin d → ℝ) :
    pairFactorAvg a b = (1 / 2 ^ d) * ∏ k : Fin d, (1 - |a k - b k|) := by
  unfold pairFactorAvg pairFactorGen reflectCoord
  have h := sum_corner_prod_eq (d := d)
    (fun k β => 1 - max (if β then 1 - a k else a k) (if β then 1 - b k else b k))
  beta_reduce at h
  rw [h]
  have hcoord : ∀ k : Fin d,
      ((1 - max (if false = true then 1 - a k else a k) (if false = true then 1 - b k else b k))
        + (1 - max (if true = true then 1 - a k else a k) (if true = true then 1 - b k else b k)))
        = 1 - |a k - b k| := fun k => by
    simpa [add_comm] using one_sub_max_add_refl (a k) (b k)
  rw [Finset.prod_congr rfl (fun k _ => hcoord k)]
  ring

/-- The corner-orbit average of `crossFactorGen` factors as `∏ₖ (1 + 2aₖ - 2aₖ²) / 4`. -/
theorem crossFactorAvg_eq_prod {d : ℕ} (a : Fin d → ℝ) :
    crossFactorAvg a = ∏ k : Fin d, ((1 + 2 * a k - 2 * (a k) ^ 2) / 4) := by
  unfold crossFactorAvg crossFactorGen reflectCoord
  have h := sum_corner_prod_eq (d := d)
    (fun k β => (1 - (if β then 1 - a k else a k) ^ 2) / 2)
  beta_reduce at h
  rw [h]
  have hcoord : ∀ k : Fin d,
      (((1 - (if false = true then 1 - a k else a k) ^ 2) / 2)
        + ((1 - (if true = true then 1 - a k else a k) ^ 2) / 2))
        = 2 * ((1 + 2 * a k - 2 * (a k) ^ 2) / 4) := fun k => by simp; ring
  rw [Finset.prod_congr rfl (fun k _ => hcoord k), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Product form of the origin-invariant statistic.** For a sample in the closed cube,
`ω̄²_d = n⁻² ∑ᵢ∑ⱼ 2⁻ᵈ ∏ₖ (1 - |xᵢₖ - xⱼₖ|) - (2/n) ∑ᵢ ∏ₖ (1 + 2xᵢₖ - 2xᵢₖ²)/4 + 3⁻ᵈ`. -/
theorem omegaBarSqD_product_formula {d n : ℕ} (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqD X
      = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X j k|))
        - (2 / (n : ℝ)) * ∑ i : Fin n, ∏ k : Fin d, ((1 + 2 * X i k - 2 * (X i k) ^ 2) / 4)
        + ((1 : ℝ) / 3) ^ d := by
  rw [omegaBarSqD_computing_formula X hX]
  simp only [pairFactorAvg_eq_prod, crossFactorAvg_eq_prod]

/-! ### At `d = 1` the origin-invariant statistic equals the classical Cramér–von Mises statistic -/

/-- At `d = 1`, the `2^1`-corner average `omegaBarSqD` coincides with the base-corner functional
`cvmAtCorner (c0 1)`. -/
theorem omegaBarSqD_d1_eq_cvmAtCorner_c0 {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 1 → ℝ)
    (hX : InCube X) :
    omegaBarSqD X = cvmAtCorner (c0 1) X := by
  rw [omegaBarSqD_product_formula X hX, cvmAtCorner_computing_formula (c0 1) X hX]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S : ℝ := ∑ i : Fin n, X i 0 with hS
  have hp : ∀ i j : Fin n, (1 - max (X i 0) (X j 0))
      = (1 / 2 * (1 - |X i 0 - X j 0|)) + (1 / 2) * (1 - X i 0 - X j 0) := by
    intro i j
    rcases le_total (X i 0) (X j 0) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have hc : ∀ i : Fin n, (1 - X i 0 ^ 2) / 2
      = (1 + 2 * X i 0 - 2 * X i 0 ^ 2) / 4 + (1 - 2 * X i 0) / 4 := fun i => by ring
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ((1 / 2) * (1 - X i 0 - X j 0))
      = (n : ℝ) / 2 - (n : ℝ) / 2 * X i 0 - S / 2 := by
    intro i
    have hsplit : ∀ j : Fin n,
        (1 / 2) * (1 - X i 0 - X j 0) = ((1 : ℝ) / 2 - X i 0 / 2) - X j 0 / 2 :=
      fun j => by ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hS]
    ring
  have hB : ∑ i : Fin n, ∑ j : Fin n, ((1 / 2) * (1 - X i 0 - X j 0))
      = (n : ℝ) ^ 2 / 2 - (n : ℝ) * S := by
    simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hS]
    ring
  have hD : ∑ i : Fin n, (1 - 2 * X i 0) / 4 = (n : ℝ) / 4 - S / 2 := by
    have hsplit : ∀ i : Fin n, (1 - 2 * X i 0) / 4 = (1 : ℝ) / 4 - X i 0 / 2 := fun i => by ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hS]
    ring
  have hpair : ∑ i : Fin n, ∑ j : Fin n, (1 - max (X i 0) (X j 0))
      = ∑ i : Fin n, ∑ j : Fin n, (1 / 2 * (1 - |X i 0 - X j 0|)) + ((n : ℝ) ^ 2 / 2 - (n : ℝ) * S) := by
    rw [← hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hp i j)
  have hcross : ∑ i : Fin n, (1 - X i 0 ^ 2) / 2
      = ∑ i : Fin n, (1 + 2 * X i 0 - 2 * X i 0 ^ 2) / 4 + ((n : ℝ) / 4 - S / 2) := by
    rw [← hD, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hc i)
  simp only [pairFactorGen, crossFactorGen, reflectCoord, c0, Fin.prod_univ_one,
    Bool.false_eq_true, ite_false, pow_one]
  rw [hpair, hcross]
  field_simp
  ring

/-- At `d = 1`, the high-corner functional `cvmAtCorner c1D1 X` equals the base-corner
functional `cvmAtCorner (c0 1) X`. -/
theorem cvmAtCorner_d1_c1_eq_c0 {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 1 → ℝ) (hX : InCube X) :
    cvmAtCorner c1D1 X = cvmAtCorner (c0 1) X := by
  have h1 := omegaBarSqD_d1_eq_cvmAtCorner_c0 hn X hX
  have hne : c0 1 ≠ c1D1 := fun h => by
    have h0 := congr_fun h 0
    simp [c0, c1D1] at h0
  have huniv : (Finset.univ : Finset (Corner 1)) = {c0 1, c1D1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hc : c 0 with
    | false =>
      left
      funext k
      rw [Fin.eq_zero k, hc]
      rfl
    | true =>
      right
      funext k
      rw [Fin.eq_zero k, hc]
      rfl
  unfold omegaBarSqD zimmermanAvg at h1
  rw [huniv, Finset.sum_pair hne] at h1
  have hpow : (2 : ℝ) ^ 1 = 2 := by norm_num
  rw [hpow] at h1
  linarith

/-- **`d = 1` regression, orbit-averaged.** `n · ω̄²_1` equals the classical Cramér–von Mises
order-statistic computing formula. -/
theorem omegaBarSqD_d1_eq_classical {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ)
    (hY : ∀ i, Y i ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) * omegaBarSqD (fun i (_ : Fin 1) => Y i)
      = 1 / (12 * (n : ℝ)) + ∑ i : Fin n, ((2 * ((i : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) - orderStat Y i) ^ 2 := by
  have hX : InCube (fun i (_ : Fin 1) => Y i) := fun i _ => hY i
  rw [omegaBarSqD_d1_eq_cvmAtCorner_c0 hn _ hX]
  exact cvmAtCorner_d1_eq_classical Y hY

/-! ### Uniform and `dataMeasure` integration helpers -/

/-- The uniform law on the unit cube `[0,1]^d` (a single point of the sample). -/
noncomputable abbrev cvmUnitNu (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => uniformOnUnitInterval

/-- `cvmUnitNu d` coincides with the restricted Lebesgue probability measure `cvmP d` on
`unitCube d`. -/
theorem cvmUnitNu_eq_cvmP (d : ℕ) : cvmUnitNu d = cvmP d := by
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
  exact (unitCube_restrict_eq_pi d).symm

/-- Integrating against `uniformOnUnitInterval` is the interval integral on `0..1`. -/
theorem cvmUnif_integral_eq (g : ℝ → ℝ) :
    ∫ t, g t ∂uniformOnUnitInterval = ∫ t in (0 : ℝ)..1, g t := by
  unfold uniformOnUnitInterval
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- One-dimensional expectation of the product cross factor `(1 + 2t - 2t²) / 4`. -/
theorem cvmCross_integral_1d :
    ∫ t, (1 + 2 * t - 2 * t ^ 2) / 4 ∂uniformOnUnitInterval = 1 / 3 := by
  rw [cvmUnif_integral_eq]
  have e : ∀ t : ℝ, (1 + 2 * t - 2 * t ^ 2) / 4 = (1 / 4) + (1 / 2) * t - (1 / 2) * t ^ 2 :=
    fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
  · have hx : ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * x = 1 / 4 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    have hx2 : ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * x ^ 2 = 1 / 6 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
    rw [hx, hx2, intervalIntegral.integral_const]
    norm_num
  all_goals first
    | exact intervalIntegrable_const
    | exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Inner integral `∫₀¹ (1 - |x - y|) dy = 1/2 + x - x²` for `x ∈ [0,1]`. -/
theorem cvmAbs_inner_integral (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, (1 - |x - y|) = 1 / 2 + x - x ^ 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => 1 - |x - y|) volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x 1)]
  have h1 : ∫ y in (0 : ℝ)..x, (1 - |x - y|) = ∫ y in (0 : ℝ)..x, (1 - x + y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx0] at hy
    simp only
    rw [abs_of_nonneg (by linarith [hy.2])]; ring
  have h2 : ∫ y in x..1, (1 - |x - y|) = ∫ y in x..1, (1 + x - y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx1] at hy
    simp only
    rw [abs_of_nonpos (by linarith [hy.1])]; ring
  rw [h1, h2]
  have h3 : ∫ y in (0 : ℝ)..x, (1 - x + y) = x - x ^ 2 / 2 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const, integral_id]
    · simp; ring
    · exact intervalIntegrable_const
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h4 : ∫ y in x..1, (1 + x - y) = (1 - x ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
    · simp; ring
    · exact intervalIntegrable_const
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h3, h4]; ring

/-- Double uniform integral `∬ (1 - |w₁ - w₂|) dw₁ dw₂ = 2/3`. -/
theorem cvmPair_integral_1d :
    ∫ w : ℝ × ℝ, (1 - |w.1 - w.2|)
      ∂(uniformOnUnitInterval.prod uniformOnUnitInterval) = 2 / 3 := by
  have hae1 : ∀ᵐ w : ℝ × ℝ ∂(uniformOnUnitInterval.prod uniformOnUnitInterval),
      w.1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold uniformOnUnitInterval; exact ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_fst).tendsto_ae.eventually h
  have hae2 : ∀ᵐ w : ℝ × ℝ ∂(uniformOnUnitInterval.prod uniformOnUnitInterval),
      w.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold uniformOnUnitInterval; exact ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_snd).tendsto_ae.eventually h
  have hint : Integrable (fun w : ℝ × ℝ => 1 - |w.1 - w.2|)
      (uniformOnUnitInterval.prod uniformOnUnitInterval) := by
    refine Integrable.of_bound
      (by fun_prop : Continuous (fun w : ℝ × ℝ => 1 - |w.1 - w.2|)).aestronglyMeasurable 1 ?_
    filter_upwards [hae1, hae2] with w h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases (w.1 - w.2) <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [integral_prod _ hint]
  have h : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ y, (1 - |(x, y).1 - (x, y).2|) ∂uniformOnUnitInterval = 1 / 2 + x - x ^ 2 := by
    intro x hx
    simp only
    rw [cvmUnif_integral_eq (fun y => 1 - |x - y|)]
    exact cvmAbs_inner_integral x hx.1 hx.2
  have hcongr : ∫ x, (∫ y, (1 - |(x, y).1 - (x, y).2|) ∂uniformOnUnitInterval) ∂uniformOnUnitInterval
      = ∫ x, (1 / 2 + x - x ^ 2) ∂uniformOnUnitInterval := by
    apply integral_congr_ae
    have h0 : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold uniformOnUnitInterval; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h0] with x hx using h x hx
  rw [hcongr, cvmUnif_integral_eq]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const,
    integral_id, integral_pow]
  · norm_num
  all_goals first
    | exact intervalIntegrable_const
    | exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Marginal expectation of a function of a single sample point `X i` under `dataMeasure n d`. -/
theorem cvmIntegral_eval_dataMeasure {n d : ℕ} (i : Fin n) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (cvmUnitNu d)) :
    ∫ X : Fin n → Fin d → ℝ, f (X i) ∂(dataMeasure n d) = ∫ a, f a ∂(cvmUnitNu d) := by
  have h := measurePreserving_eval (fun _ : Fin n => cvmUnitNu d) i
  have h2 : ∫ X : Fin n → Fin d → ℝ, f (X i) ∂(Measure.pi fun _ : Fin n => cvmUnitNu d)
      = ∫ a, f a ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => cvmUnitNu d)) :=
    (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf)).symm
  rw [h.map_eq] at h2
  exact h2

/-- Joint expectation of a function of two distinct sample points `(X i, X j)` under
`dataMeasure n d`. -/
theorem cvmIntegral_pair_dataMeasure {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    (Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (hΦ : AEStronglyMeasurable Φ ((cvmUnitNu d).prod (cvmUnitNu d))) :
    ∫ X : Fin n → Fin d → ℝ, Φ (X i, X j) ∂(dataMeasure n d)
      = ∫ p, Φ p ∂((cvmUnitNu d).prod (cvmUnitNu d)) := by
  have hind : IndepFun (fun X : Fin n → Fin d → ℝ => X i) (fun X => X j)
      (Measure.pi fun _ : Fin n => cvmUnitNu d) := by
    have hpi := iIndepFun_pi (μ := fun _ : Fin n => cvmUnitNu d)
      (X := fun _ => (id : (Fin d → ℝ) → (Fin d → ℝ))) (fun _ => aemeasurable_id)
    exact hpi.indepFun hij
  have hi := measurePreserving_eval (fun _ : Fin n => cvmUnitNu d) i
  have hj := measurePreserving_eval (fun _ : Fin n => cvmUnitNu d) j
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable).1 hind
  have hi' : (Measure.pi fun _ : Fin n => cvmUnitNu d).map (fun X : Fin n → Fin d → ℝ => X i) =
      cvmUnitNu d := hi.map_eq
  have hj' : (Measure.pi fun _ : Fin n => cvmUnitNu d).map (fun X : Fin n → Fin d → ℝ => X j) =
      cvmUnitNu d := hj.map_eq
  rw [hi', hj'] at hmap
  have hm : AEMeasurable (fun X : Fin n → Fin d → ℝ => (X i, X j))
      (Measure.pi fun _ : Fin n => cvmUnitNu d) :=
    (hi.measurable.prodMk hj.measurable).aemeasurable
  show ∫ X : Fin n → Fin d → ℝ, Φ (X i, X j) ∂(Measure.pi fun _ : Fin n => cvmUnitNu d) = _
  rw [← integral_map hm (by rw [hmap]; exact hΦ), hmap]

/-- Tensorization of a product integrand over `(cvmUnitNu d).prod (cvmUnitNu d)`. -/
theorem cvmIntegral_prod_pair_eq_pow {d : ℕ} (h : ℝ → ℝ → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ∏ k, h (p.1 k) (p.2 k) ∂((cvmUnitNu d).prod (cvmUnitNu d))
      = (∫ w : ℝ × ℝ, h w.1 w.2 ∂(uniformOnUnitInterval.prod uniformOnUnitInterval)) ^ d := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => uniformOnUnitInterval) (fun _ => uniformOnUnitInterval)
  have h1 := hmp.integral_comp' (g := fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∏ k, h (p.1 k) (p.2 k))
  rw [← h1]
  have h2 := integral_fintype_prod_eq_pow (ι := Fin d) (fun w : ℝ × ℝ => h w.1 w.2)
    (μ := uniformOnUnitInterval.prod uniformOnUnitInterval)
  rw [Fintype.card_fin] at h2
  exact h2

/-- Any continuous function bounded on `[0,1]^(n × d)` is integrable under `dataMeasure n d`. -/
theorem cvmIntegrable_of_inCube_bound {n d : ℕ} (g : (Fin n → Fin d → ℝ) → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ X : Fin n → Fin d → ℝ, (∀ i k, X i k ∈ Set.Icc (0 : ℝ) 1) → ‖g X‖ ≤ C) :
    Integrable g (dataMeasure n d) := by
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [dataMeasure_ae_mem_Ico n d] with X hX
  exact hC X (fun i k => Set.Ico_subset_Icc_self (hX i k))

/-! ### Chiu–Liu symmetric discrepancy and RKHS quadratic form -/

/-- Closed form of the squared symmetric `L²` discrepancy (Hickernell 1998; Chiu–Liu 2009). -/
noncomputable def sdSq {d n : ℕ} (z : Fin n → Fin d → ℝ) : ℝ :=
  (4 / 3 : ℝ) ^ d - (2 / (n : ℝ)) * ∑ i, ∏ k, (1 + 2 * z i k - 2 * (z i k) ^ 2)
    + (2 ^ d / (n : ℝ) ^ 2) * ∑ i, ∑ j, ∏ k, (1 - |z i k - z j k|)

/-- For samples in the closed unit cube, `omegaBarSqD z = sdSq z / 4^d`. -/
theorem omegaBarSqD_eq_sdSq_div {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    omegaBarSqD z = sdSq z / 4 ^ d := by
  rw [omegaBarSqD_product_formula z hz]
  unfold sdSq
  have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have hprod : ∀ i : Fin n, ∏ k, ((1 + 2 * z i k - 2 * (z i k) ^ 2) / 4)
      = (∏ k, (1 + 2 * z i k - 2 * (z i k) ^ 2)) / 4 ^ d := by
    intro i
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 ^ d) * ∏ k, (1 - |z i k - z j k|))
      = (1 / 2 ^ d) * ∑ i : Fin n, ∑ j : Fin n, ∏ k, (1 - |z i k - z j k|) := by
    simp_rw [← Finset.mul_sum]
  have hsum2 : ∑ i : Fin n, ∏ k, ((1 + 2 * z i k - 2 * (z i k) ^ 2) / 4)
      = (∑ i : Fin n, ∏ k, (1 + 2 * z i k - 2 * (z i k) ^ 2)) / 4 ^ d := by
    simp_rw [hprod]; rw [Finset.sum_div]
  rw [hsum1, hsum2]
  have h3 : ((4 : ℝ) / 3) ^ d = 4 ^ d * (1 / 3) ^ d := by
    rw [div_pow, one_div, inv_pow]; ring
  rw [h3]
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h4d : (0 : ℝ) < 4 ^ d := by positivity
  rw [h4] at h4d ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Pointwise scaling identity `n · ω̄²_d(z) = (n / 4^d) · SD₂²(z)` on the unit cube. -/
theorem statistic_eq_scaled_sdSq {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    (n : ℝ) * omegaBarSqD z = ((n : ℝ) / 4 ^ d) * sdSq z := by
  rw [omegaBarSqD_eq_sdSq_div z hz]; ring

/-- `T_n = (n / 4^d) · SD₂²` as an identity of random variables a.e. under `dataMeasure n d`. -/
theorem statistic_eq_scaled_sdSq_ae {d n : ℕ} :
    ∀ᵐ X ∂(dataMeasure n d),
      (n : ℝ) * omegaBarSqD X = ((n : ℝ) / 4 ^ d) * sdSq X := by
  filter_upwards [dataMeasure_ae_mem_Ico n d] with X hX
  exact statistic_eq_scaled_sdSq X (fun i k => Set.Ico_subset_Icc_self (hX i k))

/-- The symmetric-discrepancy reproducing kernel `K(x,y) = 2^d ∏ₖ (1 - |xₖ - yₖ|)`. -/
noncomputable def sdKernel {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  2 ^ d * ∏ k, (1 - |x k - y k|)

/-- One-dimensional factor integral of the symmetric-discrepancy kernel against
`uniformOnUnitInterval`. -/
theorem sdKernel_factor_integral (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t, (1 - |x - t|) ∂uniformOnUnitInterval = 1 / 2 + x - x ^ 2 := by
  rw [cvmUnif_integral_eq]
  exact cvmAbs_inner_integral x hx0 hx1

/-- `∫ K(x,y) d(cvmUnitNu d)(y) = ∏ₖ (1 + 2 xₖ - 2 xₖ²)` for `x ∈ [0,1]^d`. -/
theorem sdKernel_integral {d : ℕ} (x : Fin d → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, sdKernel x y ∂(cvmUnitNu d) = ∏ k, (1 + 2 * x k - 2 * (x k) ^ 2) := by
  unfold sdKernel
  rw [integral_const_mul]
  have h := integral_fintype_prod_eq_prod (ι := Fin d) (μ := fun _ => uniformOnUnitInterval)
    (fun k (t : ℝ) => 1 - |x k - t|)
  have h' : ∫ y : Fin d → ℝ, ∏ k, (1 - |x k - y k|) ∂(cvmUnitNu d)
      = ∏ k, (1 / 2 + x k - (x k) ^ 2) := by
    show ∫ y : Fin d → ℝ, ∏ k, (1 - |x k - y k|)
      ∂(Measure.pi fun _ : Fin d => uniformOnUnitInterval) = _
    rw [h]
    exact Finset.prod_congr rfl (fun k _ => sdKernel_factor_integral (x k) (hx k).1 (hx k).2)
  rw [h']
  have hfactor : ∀ k : Fin d, (1 / 2 + x k - (x k) ^ 2) = (1 + 2 * x k - 2 * (x k) ^ 2) / 2 :=
    fun k => by ring
  rw [Finset.prod_congr rfl (fun k _ => hfactor k), Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  exact mul_div_cancel₀ _ h2d.ne'

/-- `∬ K dν dν = (4/3)^d`. -/
theorem sdKernel_double_integral {d : ℕ} :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), sdKernel p.1 p.2 ∂((cvmUnitNu d).prod (cvmUnitNu d)) =
      (4 / 3 : ℝ) ^ d := by
  unfold sdKernel
  rw [integral_const_mul]
  have h3 := cvmIntegral_prod_pair_eq_pow (d := d) (fun a b => 1 - |a - b|)
  rw [cvmPair_integral_1d] at h3
  rw [h3, ← mul_pow]
  norm_num

/-- Bilinear form of the kernel `K` on two finite measures: `∫∫ K(x,y) dρ(y) dμ(x)`. -/
noncomputable def kernelForm {d : ℕ} (μ ρ : Measure (Fin d → ℝ)) : ℝ :=
  ∫ x, ∫ y, sdKernel x y ∂ρ ∂μ

/-- The empirical measure `μ_n = n⁻¹ ∑ᵢ δ_{zᵢ}` on `Fin d → ℝ`. -/
noncomputable def cvmEmpMeasure {d n : ℕ} (z : Fin n → Fin d → ℝ) : Measure (Fin d → ℝ) :=
  ((n : ENNReal)⁻¹) • ∑ i, Measure.dirac (z i)

/-- Integration against `cvmEmpMeasure z` is the sample average `n⁻¹ ∑ᵢ f(zᵢ)`. -/
theorem integral_cvmEmpMeasure {d n : ℕ} (z : Fin n → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f x ∂(cvmEmpMeasure z) = (1 / (n : ℝ)) * ∑ i, f (z i) := by
  unfold cvmEmpMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, smul_eq_mul]
  · intro i _
    exact integrable_dirac (by simp)

private theorem sdKernel_symm {d : ℕ} (x y : Fin d → ℝ) : sdKernel x y = sdKernel y x := by
  unfold sdKernel
  congr 1
  exact Finset.prod_congr rfl (fun k _ => by rw [abs_sub_comm])

private theorem sdKernel_bound {d : ℕ} (x y : Fin d → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1) : ‖sdKernel x y‖ ≤ 2 ^ d := by
  unfold sdKernel
  rw [norm_mul, norm_prod]
  have h1 : ∏ k, ‖1 - |x k - y k|‖ ≤ 1 := by
    apply Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
    intro k _
    have a1 := hx k; have a2 := hy k
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases (x k - y k) <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : ‖(2 : ℝ) ^ d‖ = 2 ^ d := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2]
  calc (2 : ℝ) ^ d * ∏ k, ‖1 - |x k - y k|‖ ≤ 2 ^ d * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ d := by ring

private theorem integrable_cvmUnitNu_of_bound {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ x : Fin d → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) → ‖g x‖ ≤ C) :
    Integrable g (cvmUnitNu d) := by
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [shiftMeasure_ae_mem_Ico d] with x hx
  exact hC x (fun k => Set.Ico_subset_Icc_self (hx k))

/-- Empirical–empirical evaluation `Q(μ_n, μ_n)`. -/
theorem kernelForm_emp_emp {d n : ℕ} (z : Fin n → Fin d → ℝ) :
    kernelForm (cvmEmpMeasure z) (cvmEmpMeasure z)
      = (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, sdKernel (z i) (z j) := by
  unfold kernelForm
  simp only [integral_cvmEmpMeasure]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [one_div, one_div, ← mul_inv, pow_two]

/-- Empirical–uniform cross evaluation `Q(μ_n, ν_d)`. -/
theorem kernelForm_emp_nu {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    kernelForm (cvmEmpMeasure z) (cvmUnitNu d)
      = (1 / (n : ℝ)) * ∑ i, ∏ k, (1 + 2 * z i k - 2 * (z i k) ^ 2) := by
  unfold kernelForm
  rw [integral_cvmEmpMeasure]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => sdKernel_integral (z i) (hz i))

/-- Uniform–empirical cross evaluation `Q(ν_d, μ_n)`. -/
theorem kernelForm_nu_emp {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    kernelForm (cvmUnitNu d) (cvmEmpMeasure z)
      = (1 / (n : ℝ)) * ∑ i, ∏ k, (1 + 2 * z i k - 2 * (z i k) ^ 2) := by
  unfold kernelForm
  simp only [integral_cvmEmpMeasure]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsym : ∀ x : Fin d → ℝ, sdKernel x (z i) = sdKernel (z i) x :=
      fun x => sdKernel_symm _ _
    simp_rw [hsym]
    exact sdKernel_integral (z i) (hz i)
  · intro i _
    refine integrable_cvmUnitNu_of_bound _ ?_ (2 ^ d) (fun x hx => sdKernel_bound x (z i) hx (hz i))
    unfold sdKernel
    fun_prop

/-- `∬ K dν dν = (4/3)^d`, as an iterated integral. -/
theorem kernelForm_nu_nu {d : ℕ} : kernelForm (cvmUnitNu d) (cvmUnitNu d) = (4 / 3 : ℝ) ^ d := by
  unfold kernelForm
  have hae : ∀ᵐ x : Fin d → ℝ ∂(cvmUnitNu d),
      ∫ y, sdKernel x y ∂(cvmUnitNu d) = ∏ k, (1 + 2 * x k - 2 * (x k) ^ 2) := by
    filter_upwards [shiftMeasure_ae_mem_Ico d] with x hx
    exact sdKernel_integral x (fun k => Set.Ico_subset_Icc_self (hx k))
  rw [integral_congr_ae hae]
  have h2 := integral_fintype_prod_eq_pow (ι := Fin d)
    (fun t : ℝ => (1 + 2 * t - 2 * t ^ 2)) (μ := uniformOnUnitInterval)
  rw [Fintype.card_fin] at h2
  have h3 : ∫ t, (1 + 2 * t - 2 * t ^ 2) ∂uniformOnUnitInterval = 4 / 3 := by
    have hcross := cvmCross_integral_1d
    rw [integral_div (4 : ℝ) (fun t : ℝ => 1 + 2 * t - 2 * t ^ 2)] at hcross
    linarith
  rw [h3] at h2
  exact h2

/-- **Kernel representation of the symmetric discrepancy**:
`SD₂²(z) = Q(μ_n, μ_n) - Q(μ_n, ν) - Q(ν, μ_n) + Q(ν, ν)`, the quadratic form `‖μ_n - ν‖²_K`
of the signed measure `μ_n - ν` in the kernel `K(x,y) = 2^d ∏ₖ (1 - |xₖ - yₖ|)`. -/
theorem sdSq_eq_kernel_quadratic_form {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    sdSq z = kernelForm (cvmEmpMeasure z) (cvmEmpMeasure z)
      - kernelForm (cvmEmpMeasure z) (cvmUnitNu d)
      - kernelForm (cvmUnitNu d) (cvmEmpMeasure z)
      + kernelForm (cvmUnitNu d) (cvmUnitNu d) := by
  rw [kernelForm_emp_emp, kernelForm_emp_nu z hz, kernelForm_nu_emp z hz, kernelForm_nu_nu]
  unfold sdSq sdKernel
  simp_rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Chiu–Liu identification, kernel form.** For `n ≥ 1`:
`n · ω̄²_d(z) = (n / 4^d) · ‖μ_n - ν‖²_K`. -/
theorem statistic_eq_scaled_kernel_quadratic_form {d n : ℕ} (z : Fin n → Fin d → ℝ) (hz : InCube z) :
    (n : ℝ) * omegaBarSqD z = ((n : ℝ) / 4 ^ d) *
      (kernelForm (cvmEmpMeasure z) (cvmEmpMeasure z)
        - kernelForm (cvmEmpMeasure z) (cvmUnitNu d)
        - kernelForm (cvmUnitNu d) (cvmEmpMeasure z)
        + kernelForm (cvmUnitNu d) (cvmUnitNu d)) := by
  rw [← sdSq_eq_kernel_quadratic_form z hz]
  exact statistic_eq_scaled_sdSq z hz

/-! ### Exact null expectations (`2^{-d} - 3^{-d}`) directly from the product formula -/

/-- Expectation of a cross factor under `dataMeasure n d`. -/
theorem integral_cross_factor {n d : ℕ} (i : Fin n) :
    ∫ X : Fin n → Fin d → ℝ, ∏ k, ((1 + 2 * X i k - 2 * (X i k) ^ 2) / 4) ∂(dataMeasure n d)
      = (1 / 3) ^ d := by
  have h := cvmIntegral_eval_dataMeasure (n := n) (d := d) i
    (fun a => ∏ k, ((1 + 2 * a k - 2 * (a k) ^ 2) / 4))
    (by apply Continuous.aestronglyMeasurable; fun_prop)
  rw [h]
  have h2 := integral_fintype_prod_eq_pow (ι := Fin d)
    (fun t : ℝ => (1 + 2 * t - 2 * t ^ 2) / 4) (μ := uniformOnUnitInterval)
  rw [Fintype.card_fin, cvmCross_integral_1d] at h2
  exact h2

/-- Expectation of a pair factor for two distinct sample points under `dataMeasure n d`. -/
theorem integral_pair_factor_ne {n d : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ X : Fin n → Fin d → ℝ, (1 / 2 ^ d) * ∏ k, (1 - |X i k - X j k|) ∂(dataMeasure n d)
      = (1 / 3) ^ d := by
  rw [integral_const_mul]
  have h := cvmIntegral_pair_dataMeasure (n := n) (d := d) hij
    (fun p => ∏ k, (1 - |p.1 k - p.2 k|))
    (by apply Continuous.aestronglyMeasurable; fun_prop)
  have h3 := cvmIntegral_prod_pair_eq_pow (d := d) (fun a b => 1 - |a - b|)
  rw [cvmPair_integral_1d] at h3
  simp only at h
  rw [h, h3]
  rw [show ((1 : ℝ) / 2 ^ d) = (1 / 2) ^ d by rw [one_div, one_div, inv_pow], ← mul_pow]
  norm_num

/-- Expectation of a diagonal pair factor under `dataMeasure n d`. -/
theorem integral_pair_factor_eq {n d : ℕ} (i : Fin n) :
    ∫ X : Fin n → Fin d → ℝ, (1 / 2 ^ d) * ∏ k, (1 - |X i k - X i k|) ∂(dataMeasure n d)
      = 1 / 2 ^ d := by
  simp

/-- **Exact null mean.** For every `n ≥ 1` and `d`, `E[n · ω̄²_d] = 2⁻ᵈ − 3⁻ᵈ` under the `n`-point
i.i.d. uniform model `dataMeasure n d` on `[0,1]^d`. -/
theorem exact_null_mean {n d : ℕ} (hn : 0 < n) :
    ∫ X : Fin n → Fin d → ℝ, (n : ℝ) * omegaBarSqD X ∂(dataMeasure n d)
      = 1 / 2 ^ d - 1 / 3 ^ d := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let P : Fin n → Fin n → (Fin n → Fin d → ℝ) → ℝ :=
    fun i j X => (1 / 2 ^ d) * ∏ k, (1 - |X i k - X j k|)
  let C : Fin n → (Fin n → Fin d → ℝ) → ℝ :=
    fun i X => ∏ k, ((1 + 2 * X i k - 2 * (X i k) ^ 2) / 4)
  have hae : ∀ᵐ X ∂(dataMeasure n d), (n : ℝ) * omegaBarSqD X
      = (1 / (n : ℝ)) * ∑ i, ∑ j, P i j X - 2 * ∑ i, C i X + (n : ℝ) * (1 / 3) ^ d := by
    filter_upwards [dataMeasure_ae_mem_Ico n d] with X hX
    rw [omegaBarSqD_product_formula X (fun i k => Set.Ico_subset_Icc_self (hX i k))]
    simp only [P, C]
    field_simp
  rw [integral_congr_ae hae]
  have hPint : ∀ i j, Integrable (P i j) (dataMeasure n d) := by
    intro i j
    apply cvmIntegrable_of_inCube_bound _ (by simp only [P]; fun_prop) 1
    intro X hX
    simp only [P]
    rw [norm_mul, norm_prod]
    have h1 : ∏ k, ‖1 - |X i k - X j k|‖ ≤ 1 := by
      apply Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
      intro k _
      have a1 := hX i k; have a2 := hX j k
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> cases abs_cases (X i k - X j k) <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have h2 : ‖(1 : ℝ) / 2 ^ d‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    calc ‖(1 : ℝ) / 2 ^ d‖ * ∏ k, ‖1 - |X i k - X j k|‖ ≤ 1 * 1 :=
        mul_le_mul h2 h1 (Finset.prod_nonneg fun k _ => norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hCint : ∀ i, Integrable (C i) (dataMeasure n d) := by
    intro i
    apply cvmIntegrable_of_inCube_bound _ (by simp only [C]; fun_prop) 1
    intro X hX
    simp only [C]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
    intro k _
    have a1 := hX i k
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [a1.1, a1.2]
  have hPP : Integrable (fun X => ∑ i, ∑ j, P i j X) (dataMeasure n d) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hPint i j
  have hCC : Integrable (fun X => ∑ i, C i X) (dataMeasure n d) :=
    integrable_finsetSum _ fun i _ => hCint i
  have hI1 : Integrable (fun X => (1 / (n : ℝ)) * ∑ i, ∑ j, P i j X) (dataMeasure n d) :=
    hPP.const_mul _
  have hI2 : Integrable (fun X => 2 * ∑ i, C i X) (dataMeasure n d) := hCC.const_mul _
  have hsub : Integrable (fun X => (1 / (n : ℝ)) * ∑ i, ∑ j, P i j X - 2 * ∑ i, C i X)
      (dataMeasure n d) := hI1.sub hI2
  have e1 : ∫ X, ∑ i, ∑ j, P i j X ∂(dataMeasure n d)
      = ∑ i, ∑ j, ∫ X, P i j X ∂(dataMeasure n d) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hPint i j)]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hPint i j))
  have e2 : ∫ X, ∑ i, C i X ∂(dataMeasure n d) = ∑ i, ∫ X, C i X ∂(dataMeasure n d) :=
    integral_finsetSum _ (fun i _ => hCint i)
  have hmain : ∫ X, ((1 / (n : ℝ)) * ∑ i, ∑ j, P i j X - 2 * ∑ i, C i X + (n : ℝ) * (1 / 3) ^ d)
        ∂(dataMeasure n d)
      = (1 / (n : ℝ)) * ∑ i, ∑ j, (∫ X, P i j X ∂(dataMeasure n d))
        - 2 * ∑ i, ∫ X, C i X ∂(dataMeasure n d) + (n : ℝ) * (1 / 3) ^ d := by
    rw [integral_add hsub (integrable_const _), integral_sub hI1 hI2, integral_const_mul,
      integral_const_mul, e1, e2]
    simp
  rw [hmain]
  have hCv : ∀ i, ∫ X, C i X ∂(dataMeasure n d) = (1 / 3) ^ d := fun i => integral_cross_factor i
  have hPv : ∀ i j, ∫ X, P i j X ∂(dataMeasure n d) = if i = j then 1 / 2 ^ d else (1 / 3) ^ d := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [ite_true, P]; exact integral_pair_factor_eq i
    · simp only [h, ite_false, P]; exact integral_pair_factor_ne h
  have hrow : ∀ i : Fin n, ∑ j, ∫ X, P i j X ∂(dataMeasure n d)
      = 1 / 2 ^ d + ((n : ℝ) - 1) * (1 / 3) ^ d := by
    intro i
    have hsplit : ∀ j : Fin n, (∫ X, P i j X ∂(dataMeasure n d))
        = (if i = j then (1 / 2 ^ d - (1 / 3) ^ d) else 0) + (1 / 3) ^ d := by
      intro j; rw [hPv]; by_cases h : i = j <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
    ring
  simp only [hCv, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [one_div_pow]
  field_simp
  ring

end SteinGate
