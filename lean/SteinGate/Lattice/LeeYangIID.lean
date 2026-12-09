/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap
-/
import Mathlib
import SteinGate.Lattice.LeeYang

/-!
# Obligation #7, Layer C (iid / independent-occupancy case) — the magnitude bridge

`lean/SteinGate/LeeYang.lean` proves the **product-form** Lee–Yang magnitude bound
`leeYang_charFun_magnitude_le` and the `charFun`-generic LCLT assembly
(`leeYang_*_charFun`, `leeYang_lclt_pointwise_le`), but every generic theorem takes the
magnitude hypothesis `hmag : ∀ t, ‖charFun ν t‖ ≤ exp(−(2/π²)t²W)` *as an assumption*.

This file **discharges `hmag` in the kernel for the iid / independent-occupancy regime**:
for independent Bernoulli occupancy `p : ι → ℝ` (`0 < p_i ≤ 1`) the occupation count
`X = ∑_i 𝟙{site i occupied}` has law `ν = iidOccupancyLaw p` with

    charFun ν t = ∏_i ((1 − p_i) + p_i e^{it}) = ∏_i (λ_i + e^{it})/(λ_i + 1),
    λ_i = (1−p_i)/p_i ≥ 0,

so by Layer A (`leeYang_charFun_magnitude_le`) and the iid bridge
(`leeYang_W_eq_bernoulliVar`, `λ_i/(λ_i+1)² = p_i(1−p_i)`):

    ‖charFun ν t‖ ≤ exp(−(2/π²) t² W),    W = ∑_i p_i(1−p_i) = Var(X).

This is the regime where Lee–Yang holds *unconditionally* (the PGF `∏_i(1−p_i+p_i z)` has real
nonnegative roots `−λ_i`), so the sharp `|F|⁻¹` rate ingredient is supplied with no external
hypothesis — the exact thing the Stein/α-mixing route cannot produce. (The capstone chaining
this into the sharp `|F|⁻¹` local-CLT is `iidOccupancy_sharp_lclt` in
`lean/SteinGate/LeeYangCubic.lean`.)

**Independence is free:** the occupancy law is built as a `MeasureTheory.Measure.pi` of two-point
Bernoulli measures, whose coordinate independence is `ProbabilityTheory.iIndepFun_pi`; the
characteristic-function factorization is `iIndepFun.charFun_map_fun_sum_eq_prod`.
-/

namespace SteinGate

open Real MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

/-- **Two-point Bernoulli law on `ℝ`.** Mass `1 − q` at `0` and mass `q` at `1`; the per-site
occupancy distribution of `𝟙{site occupied}`. -/
noncomputable def bernoulliReal (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ) + ENNReal.ofReal q • Measure.dirac (1 : ℝ)

/-- `bernoulliReal q` is a probability measure when `0 ≤ q ≤ 1` (total mass `(1−q)+q = 1`). -/
lemma isProbabilityMeasure_bernoulliReal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliReal q) := by
  constructor
  simp only [bernoulliReal, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hq0]
  norm_num

/-- **Per-site characteristic function.** `charFun (bernoulliReal q) t = (1−q) + q·e^{it}`. -/
lemma charFun_bernoulliReal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    charFun (bernoulliReal q) t
      = ((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [charFun_apply_real, bernoulliReal,
    integral_add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - q)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, mul_one]
  rw [Complex.real_smul, Complex.real_smul]
  push_cast; ring

/-- **Bernoulli CF in Lee–Yang root form.** For `0 < q`,
`(1−q) + q·e^{it} = (λ + e^{it})/(λ + 1)` with `λ = (1−q)/q` (the real nonnegative root). -/
lemma bernoulli_eq_leeYang_ratio (q : ℝ) (hq : 0 < q) (t : ℝ) :
    ((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      = (((((1 - q) / q : ℝ) : ℂ)) + Complex.exp ((t : ℂ) * Complex.I))
          / ((((1 - q) / q : ℝ) : ℂ) + 1) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  ring

/-- **Independent-occupancy law.** Law of the occupation count `X = ∑_i 𝟙{site i occupied}` for
independent Bernoulli occupancy `p : ι → ℝ`, built as the pushforward of the product of the
per-site two-point laws under summation. -/
noncomputable def iidOccupancyLaw {ι : Type*} [Fintype ι] (p : ι → ℝ) : Measure ℝ :=
  (Measure.pi (fun i => bernoulliReal (p i))).map (fun x => ∑ i, x i)

/-- **CF factorization (Layer C, iid).** `charFun (iidOccupancyLaw p) t = ∏_i ((1−p_i)+p_i e^{it})`.
Independence (`iIndepFun_pi`) makes the joint CF the product of the per-site CFs
(`iIndepFun.charFun_map_fun_sum_eq_prod`); each factor is `charFun_bernoulliReal`. -/
lemma iidOccupancyLaw_charFun {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    charFun (iidOccupancyLaw p) t
      = ∏ i, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  haveI : ∀ i, IsProbabilityMeasure (bernoulliReal (p i)) :=
    fun i => isProbabilityMeasure_bernoulliReal (p i) (hp0 i) (hp1 i)
  rw [iidOccupancyLaw]
  have hpi : charFun ((Measure.pi (fun i => bernoulliReal (p i))).map (fun x => ∑ i, x i))
      = ∏ i, charFun (bernoulliReal (p i)) := by
    rw [iIndepFun.charFun_map_fun_sum_eq_prod]
    · exact Finset.prod_congr rfl fun i _ => by rw [(measurePreserving_eval _ i).map_eq]
    · exact aemeasurable_id.eval
    · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [congrFun hpi t, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ => charFun_bernoulliReal (p i) (hp0 i) (hp1 i) t

/-- **The `hmag` discharge (Layer C, iid).** For independent Bernoulli occupancy `p` (`0 < p_i ≤ 1`)
and `|t| ≤ π`,
`‖charFun (iidOccupancyLaw p) t‖ ≤ exp(−(2/π²) t² · ∑_i p_i(1−p_i))`.

This is the **kernel-discharged Lee–Yang magnitude bound** for a concrete law: combining the CF
factorization (`iidOccupancyLaw_charFun`), the root-form rewrite (`bernoulli_eq_leeYang_ratio`),
Layer A (`leeYang_charFun_magnitude_le`), and the iid variance identity
(`leeYang_W_eq_bernoulliVar`, `λ_i/(λ_i+1)² = p_i(1−p_i)`). The exponent constant is exactly
`W = ∑_i p_i(1−p_i) = Var(X)`. -/
lemma iidOccupancyLaw_charFun_magnitude_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) (ht : |t| ≤ π) :
    ‖charFun (iidOccupancyLaw p) t‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ i, p i * (1 - p i)) := by
  set lam : ι → ℝ := fun i => (1 - p i) / p i with hlamdef
  have hlam0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ lam i :=
    fun i _ => div_nonneg (by linarith [hp1 i]) (hp0 i).le
  have hcf : charFun (iidOccupancyLaw p) t
      = ∏ i, ((lam i : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / ((lam i : ℂ) + 1) := by
    rw [iidOccupancyLaw_charFun p (fun i => (hp0 i).le) hp1 t]
    exact Finset.prod_congr rfl fun i _ => bernoulli_eq_leeYang_ratio (p i) (hp0 i) t
  have hW : ∑ i, lam i / (lam i + 1) ^ 2 = ∑ i, p i * (1 - p i) :=
    Finset.sum_congr rfl fun i _ => by
      simpa only [hlamdef] using (leeYang_W_eq_bernoulliVar (p i) (hp0 i) (hp1 i)).2
  calc ‖charFun (iidOccupancyLaw p) t‖
      = ‖∏ i, ((lam i : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) / ((lam i : ℂ) + 1)‖ := by
        rw [hcf]
    _ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ i, lam i / (lam i + 1) ^ 2) :=
        leeYang_charFun_magnitude_le Finset.univ lam hlam0 t ht
    _ = Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ i, p i * (1 - p i)) := by rw [hW]

/-- **`hmag` for the iid occupancy law, in the exact form consumed by the LCLT assembly.** The
hypothesis `hmag` of `leeYang_distance_tail_le_charFun` /
`leeYang_sharp_halfline_integral_le_charFun` (and hence, via `hhalf`, of
`leeYang_lclt_pointwise_le`) is discharged unconditionally for
`ν = iidOccupancyLaw p` with `W = ∑_i p_i(1−p_i)`. On `(0, π]` we have `|t| = t ≤ π`. -/
lemma iidOccupancyLaw_hmag {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun (iidOccupancyLaw p) t‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ i, p i * (1 - p i)) :=
  fun t ht => iidOccupancyLaw_charFun_magnitude_le p hp0 hp1 t
    (by rw [abs_of_nonneg ht.1.le]; exact ht.2)

/-! ## Integer support — `IsLatticeMeasure (iidOccupancyLaw p)`

The occupancy count `X = ∑_i 𝟙{site i occupied}` takes values in `ℤ` (each site contributes `0`
or `1`), so its law is a lattice measure — the carrier hypothesis `Stein.IsLatticeMeasure` consumed
by the M5e Fourier-inversion endpoint `latticeMass_sub_gaussianDensity_le_explicit_sigma` and hence
by `leeYang_lclt_pointwise_le`. This is one of the two structural inputs needed to instantiate the
pointwise LCLT for the iid law (the other being the center envelope `henv`; see the note below). -/

/-- **Each Bernoulli site is supported on `{0, 1}`.** `bernoulliReal q`-a.e. point is `0` or `1`
(the complement `{0,1}ᶜ` is null: both atoms `0, 1` lie in `{0,1}`). -/
lemma ae_bernoulliReal_zero_or_one (q : ℝ) :
    ∀ᵐ a ∂(bernoulliReal q), a = 0 ∨ a = 1 := by
  rw [ae_iff, bernoulliReal, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul]
  norm_num

/-- `{a : ℝ | a = 0 ∨ a = 1}` is measurable (it is `{0} ∪ {1}`). -/
lemma measurableSet_zero_or_one : MeasurableSet {a : ℝ | a = 0 ∨ a = 1} := by
  rw [Set.ofPred_or]; exact (measurableSet_singleton 0).union (measurableSet_singleton 1)

/-- **Integer support of the occupancy law.** `iidOccupancyLaw p` is supported on `ℤ ⊆ ℝ`: a.e.
sample `x` of the product law has every coordinate in `{0,1}` (each `bernoulliReal (p_i)` is, by
`ae_bernoulliReal_zero_or_one`, and `iIndepFun_pi`/`ae_all_iff` lift this coordinatewise), so the
pushforward `∑_i x_i` is a (nonnegative) integer. Discharges the `Stein.IsLatticeMeasure` hypothesis
of `leeYang_lclt_pointwise_le` / `latticeMass_sub_gaussianDensity_le_explicit_sigma`. -/
lemma isLatticeMeasure_iidOccupancyLaw {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsLatticeMeasure (iidOccupancyLaw p) := by
  haveI : ∀ i, IsProbabilityMeasure (bernoulliReal (p i)) :=
    fun i => isProbabilityMeasure_bernoulliReal (p i) (hp0 i) (hp1 i)
  have hmeas : Measurable (fun x : ι → ℝ => ∑ i, x i) := by
    refine Finset.measurable_sum _ ?_; intro i _; exact measurable_pi_apply i
  have hset : MeasurableSet {y : ℝ | ∃ n : ℤ, y = (n : ℝ)} := by
    have heq : {y : ℝ | ∃ n : ℤ, y = (n : ℝ)} = Set.range ((↑) : ℤ → ℝ) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
    rw [heq]; exact (Set.countable_range _).measurableSet
  rw [iidOccupancyLaw, IsLatticeMeasure, ae_map_iff hmeas.aemeasurable hset]
  have hcoord : ∀ i, ∀ᵐ x ∂(Measure.pi fun i => bernoulliReal (p i)), x i = 0 ∨ x i = 1 := by
    intro i
    have h := ae_bernoulliReal_zero_or_one (p i)
    rw [← (measurePreserving_eval (fun j => bernoulliReal (p j)) i).map_eq] at h
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_zero_or_one).mp h
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x hx
  refine ⟨∑ i, (if x i = 1 then (1 : ℤ) else 0), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx i with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

end SteinGate
