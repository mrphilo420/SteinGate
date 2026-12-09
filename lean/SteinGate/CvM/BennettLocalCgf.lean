/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A local, variance-scaled cgf bound for bounded centered random variables

`lean/SteinGate/BernsteinMaximal.lean` (Part Q) supplies the missing maximal inequality for
families with a LOCAL quadratic cgf bound `cgf Y μ l ≤ C l² v` (valid only for
`|l| ≤ (2Cb)⁻¹`, not all real `l`) — but doesn't itself produce such a bound for any
concrete process. This file supplies that: for `X` bounded (`|X| ≤ b` a.s.) and centered
(`E[X] = 0`), `cgf X μ t ≤ t² · Var(X)` for `|t| ≤ b⁻¹`, a genuinely VARIANCE-scaled bound
(unlike mathlib's `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`, the crude range-based
Hoeffding lemma, whose constant is fixed by the range alone — exactly the gap
`evidence_map.md`'s "confirmed obstruction" identified).

**Derivation.** Pointwise, for `|tX(ω)| ≤ 1`, mathlib's `Real.abs_exp_sub_one_sub_id_le`
gives `exp(tX(ω)) - 1 - tX(ω) ≤ (tX(ω))²`, i.e. `exp(tX(ω)) ≤ 1 + tX(ω) + t²X(ω)²`.
Taking expectation (using `E[X]=0`): `E[exp(tX)] ≤ 1 + t²·E[X²] ≤ exp(t²·E[X²])` (via
`1+y≤e^y`). This avoids the raw power-series/Bennett-formula argument sketched by hand in
the prior session (`evidence_map.md` Part P) — `abs_exp_sub_one_sub_id_le` supplies exactly
the needed pointwise quadratic remainder bound directly.
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Local Bennett-type quadratic cgf bound for bounded, centered random variables.**
    If `|X| ≤ b` a.s. and `E[X] = 0`, then for `|t| ≤ b⁻¹`, `cgf X μ t ≤ t²·E[X²]` — a
    genuinely variance-scaled bound, valid on the local range Bernstein-type chaining
    (`expected_max_bernstein`) needs. -/
theorem local_cgf_bound_of_bounded_centered {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hX_meas : AEMeasurable X μ)
    (hX_bound : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (hX_center : ∫ ω, X ω ∂μ = 0)
    {t : ℝ} (ht : |t| ≤ b⁻¹) :
    cgf X μ t ≤ t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
  have hX_range : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-b) b := by
    filter_upwards [hX_bound] with ω hω; exact abs_le.mp hω
  have hX_int : Integrable X μ := Integrable.of_mem_Icc (-b) b hX_meas hX_range
  have hX2_bound : ∀ᵐ ω ∂μ, ‖(X ω) ^ 2‖ ≤ b ^ 2 := by
    filter_upwards [hX_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X ω)), ← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hX2_int : Integrable (fun ω => (X ω) ^ 2) μ := by
    apply Integrable.mono' (integrable_const (b ^ 2))
      (hX_meas.pow_const 2).aestronglyMeasurable hX2_bound
  have htX_bound : ∀ᵐ ω ∂μ, |t * X ω| ≤ 1 := by
    filter_upwards [hX_bound] with ω hω
    calc |t * X ω| = |t| * |X ω| := abs_mul t (X ω)
      _ ≤ b⁻¹ * b := mul_le_mul ht hω (abs_nonneg _) (by positivity)
      _ = 1 := by field_simp
  have hexp_bound : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + t ^ 2 * (X ω) ^ 2 := by
    filter_upwards [htX_bound] with ω hω
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le hω)).2
    nlinarith [h]
  have hexp_meas : AEStronglyMeasurable (fun ω => exp (t * X ω)) μ :=
    (hX_meas.const_mul t).exp.aestronglyMeasurable
  have hexp_int : Integrable (fun ω => exp (t * X ω)) μ := by
    apply Integrable.mono' (integrable_const (1 + |t| * b + t ^ 2 * b ^ 2)) hexp_meas
    filter_upwards [hexp_bound, htX_bound, hX_bound] with ω hbound htx hxb
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have h1 : t * X ω ≤ |t| * b := by
      calc t * X ω ≤ |t * X ω| := le_abs_self _
        _ = |t| * |X ω| := abs_mul t (X ω)
        _ ≤ |t| * b := by gcongr
    calc exp (t * X ω) ≤ 1 + t * X ω + t ^ 2 * (X ω) ^ 2 := hbound
      _ ≤ 1 + |t| * b + t ^ 2 * b ^ 2 := by
          have h2 : (X ω) ^ 2 ≤ b ^ 2 := by
            rw [← sq_abs (X ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hxb 2
          nlinarith [h1, h2, sq_nonneg t]
  have hrhs_int : Integrable (fun ω => 1 + t * X ω + t ^ 2 * (X ω) ^ 2) μ :=
    ((integrable_const (1 : ℝ)).add (hX_int.const_mul t)).add (hX2_int.const_mul (t ^ 2))
  have hint1_int : Integrable (fun ω => (1 : ℝ) + t * X ω) μ :=
    (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
  have hstep1 : ∫ ω, exp (t * X ω) ∂μ ≤ ∫ ω, (1 + t * X ω + t ^ 2 * (X ω) ^ 2) ∂μ :=
    integral_mono_ae hexp_int hrhs_int hexp_bound
  have hstep2 : ∫ ω, (1 + t * X ω + t ^ 2 * (X ω) ^ 2) ∂μ
      = 1 + t * ∫ ω, X ω ∂μ + t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
    have e1 : ∫ ω, ((1 : ℝ) + t * X ω) + t ^ 2 * (X ω) ^ 2 ∂μ
        = ∫ ω, ((1 : ℝ) + t * X ω) ∂μ + ∫ ω, t ^ 2 * (X ω) ^ 2 ∂μ :=
      integral_add hint1_int (hX2_int.const_mul (t ^ 2))
    have e2 : ∫ ω, ((1 : ℝ) + t * X ω) ∂μ = ∫ ω, (1 : ℝ) ∂μ + ∫ ω, t * X ω ∂μ :=
      integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t)
    rw [show (fun ω => 1 + t * X ω + t ^ 2 * (X ω) ^ 2)
          = (fun ω => (1 + t * X ω) + t ^ 2 * (X ω) ^ 2) from rfl, e1, e2,
      integral_const, integral_const_mul, integral_const_mul, smul_eq_mul,
      probReal_univ, mul_one]
  have hmean_bound : ∫ ω, exp (t * X ω) ∂μ ≤ 1 + t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
    rw [hstep2, hX_center] at hstep1
    linarith [hstep1]
  have hexp_pos : 0 < ∫ ω, exp (t * X ω) ∂μ := integral_exp_pos hexp_int
  unfold cgf mgf
  calc log (∫ ω, exp (t * X ω) ∂μ)
      ≤ log (1 + t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ) := log_le_log hexp_pos hmean_bound
    _ ≤ t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
        have := Real.add_one_le_exp (t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ)
        calc log (1 + t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ)
            = log (t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ + 1) := by ring_nf
          _ ≤ log (exp (t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ)) := log_le_log (by linarith [hexp_pos, hmean_bound]) this
          _ = t ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := log_exp _

/-- **Uniform-in-`n` local cgf bound for a normalized iid sum.** If `Z 1, …, Z n` are iid
    (independent, identically bounded and centered, with common variance `v`), the
    normalized sum `S_n := n^{-1/2}·∑ᵢ Z i` satisfies the SAME local quadratic cgf bound
    `cgf S_n μ t ≤ t²·v` for `|t| ≤ b⁻¹` — the valid range does NOT shrink with `n` (the
    per-term bound is applied at `s = t/√n`, and `|t/√n| ≤ 1/b` only gets EASIER to satisfy
    as `n` grows for fixed `|t| ≤ b⁻¹`), so `expected_max_bernstein`'s hypotheses can be met
    with an `n`-independent `(C, v, b)` triple — exactly what makes a genuinely uniform-in-`n`
    Bernstein-chaining application to the finite-`n` empirical CvM process possible. -/
theorem local_cgf_bound_of_iid_bounded_centered_sum
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ} {b v : ℝ} (hb : 0 < b)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    (hZ_indep : iIndepFun Z μ)
    (hZ_bound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b)
    (hZ_center : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_var : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = v)
    {t : ℝ} (ht : |t| ≤ b⁻¹) :
    cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t ≤ t ^ 2 * v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrtn_pos : 0 < (n : ℝ)⁻¹.sqrt := Real.sqrt_pos.mpr (by positivity)
  have hscale : cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t
      = cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t) := by
    unfold cgf; rw [mgf_const_mul]
  have hst : |(n : ℝ)⁻¹.sqrt * t| ≤ b⁻¹ := by
    have hsqrtn_le_one : (n : ℝ)⁻¹.sqrt ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
      exact Real.sqrt_le_sqrt (by
        rw [inv_le_one_iff₀]; right; exact_mod_cast hn)
    calc |(n : ℝ)⁻¹.sqrt * t| = (n : ℝ)⁻¹.sqrt * |t| := by
          rw [abs_mul, abs_of_pos hsqrtn_pos]
      _ ≤ 1 * |t| := by gcongr
      _ = |t| := one_mul _
      _ ≤ b⁻¹ := ht
  have hZ_int_exp : ∀ i, ∀ s : ℝ, Integrable (fun ω => exp (s * Z i ω)) μ := by
    intro i s
    have hrange : ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (-b) b := by
      filter_upwards [hZ_bound i] with ω hω; exact abs_le.mp hω
    exact integrable_exp_mul_of_mem_Icc (hZ_meas i) hrange
  have hfun_eq : (fun ω => ∑ i, Z i ω) = ∑ i : Fin n, Z i := by
    funext ω; rw [Finset.sum_apply]
  have hcgf_sum : cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t)
      = ∑ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) := by
    rw [hfun_eq]
    exact hZ_indep.cgf_sum₀ hZ_meas (fun i _ => hZ_int_exp i _)
  have hper_term : ∀ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) ≤ ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v := by
    intro i
    have := local_cgf_bound_of_bounded_centered hb (hZ_meas i) (hZ_bound i) (hZ_center i) hst
    rwa [hZ_var i] at this
  have hsum_bound : ∑ i : Fin n, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t)
      ≤ ∑ i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v :=
    Finset.sum_le_sum (fun i _ => hper_term i)
  have hsum_rhs : ∑ _i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v = t ^ 2 * v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    rw [nsmul_eq_mul]
    field_simp
  calc cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t
      = cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t) := hscale
    _ = ∑ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) := hcgf_sum
    _ ≤ ∑ _i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v := hsum_bound
    _ = t ^ 2 * v := hsum_rhs

/-- **The `√n`-widened local cgf bound for a normalized iid sum.**
`local_cgf_bound_of_iid_bounded_centered_sum` states its valid domain as `|t| ≤ b⁻¹`, but
the proof only ever needs the *rescaled* argument `n^{-1/2}·t` to satisfy `|n^{-1/2}·t| ≤
b⁻¹` — which holds for the much wider `|t| ≤ √n·b⁻¹`, not just `|t| ≤ b⁻¹`. The original
statement discarded this `√n` of slack via the (valid but unnecessarily crude) step
`n^{-1/2} ≤ 1`. This is the same bound, same proof shape, with the domain restored to what
the argument actually supports — the mechanism `OPEN_OBLIGATIONS.md` Obligation #11
identifies as the Lean-level counterpart of Ossiander (1987)'s `n`-dependent chaining-depth
truncation `k_n`: a maximal inequality built on this domain can safely chain to a level
`K(n)` that grows with `n`, rather than needing an `n`-independent bound that forces
`K → ∞` for fixed `n` (which diverges, see `CvMChainingPerLevelBound.lean`). -/
theorem local_cgf_bound_of_iid_bounded_centered_sum_widened
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ} {b v : ℝ} (hb : 0 < b)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    (hZ_indep : iIndepFun Z μ)
    (hZ_bound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b)
    (hZ_center : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_var : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = v)
    {t : ℝ} (ht : |t| ≤ (n : ℝ).sqrt * b⁻¹) :
    cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t ≤ t ^ 2 * v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrtn_pos : 0 < (n : ℝ)⁻¹.sqrt := Real.sqrt_pos.mpr (by positivity)
  have hscale : cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t
      = cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t) := by
    unfold cgf; rw [mgf_const_mul]
  have hinv_sqrt_mul_sqrt : (n : ℝ)⁻¹.sqrt * (n : ℝ).sqrt = 1 := by
    rw [Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos)]
  have hst : |(n : ℝ)⁻¹.sqrt * t| ≤ b⁻¹ := by
    calc |(n : ℝ)⁻¹.sqrt * t| = (n : ℝ)⁻¹.sqrt * |t| := by
          rw [abs_mul, abs_of_pos hsqrtn_pos]
      _ ≤ (n : ℝ)⁻¹.sqrt * ((n : ℝ).sqrt * b⁻¹) := by gcongr
      _ = ((n : ℝ)⁻¹.sqrt * (n : ℝ).sqrt) * b⁻¹ := by ring
      _ = b⁻¹ := by rw [hinv_sqrt_mul_sqrt, one_mul]
  have hZ_int_exp : ∀ i, ∀ s : ℝ, Integrable (fun ω => exp (s * Z i ω)) μ := by
    intro i s
    have hrange : ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (-b) b := by
      filter_upwards [hZ_bound i] with ω hω; exact abs_le.mp hω
    exact integrable_exp_mul_of_mem_Icc (hZ_meas i) hrange
  have hfun_eq : (fun ω => ∑ i, Z i ω) = ∑ i : Fin n, Z i := by
    funext ω; rw [Finset.sum_apply]
  have hcgf_sum : cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t)
      = ∑ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) := by
    rw [hfun_eq]
    exact hZ_indep.cgf_sum₀ hZ_meas (fun i _ => hZ_int_exp i _)
  have hper_term : ∀ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) ≤ ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v := by
    intro i
    have := local_cgf_bound_of_bounded_centered hb (hZ_meas i) (hZ_bound i) (hZ_center i) hst
    rwa [hZ_var i] at this
  have hsum_bound : ∑ i : Fin n, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t)
      ≤ ∑ i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v :=
    Finset.sum_le_sum (fun i _ => hper_term i)
  have hsum_rhs : ∑ _i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v = t ^ 2 * v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    rw [nsmul_eq_mul]
    field_simp
  calc cgf (fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω) μ t
      = cgf (fun ω => ∑ i, Z i ω) μ ((n : ℝ)⁻¹.sqrt * t) := hscale
    _ = ∑ i, cgf (Z i) μ ((n : ℝ)⁻¹.sqrt * t) := hcgf_sum
    _ ≤ ∑ _i : Fin n, ((n : ℝ)⁻¹.sqrt * t) ^ 2 * v := hsum_bound
    _ = t ^ 2 * v := hsum_rhs

end SteinGate
