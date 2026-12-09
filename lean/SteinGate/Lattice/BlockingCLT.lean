/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2c (part 1): the Stein blocking decomposition and its first bounds

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields";
roadmap item **M2c** (Bolthausen 1982 / Karácsony 2006 blocking
computation; see `docs/M2_FEASIBILITY_BRIEF.md`).

Bolthausen's proof of the CLT for stationary α-mixing fields bounds
the Stein defect `E[(iλ − S̄)e^{iλS̄}]` of the normalized sum via the
neighborhood decomposition `(iλ − S̄)e^{iλS̄} = A₁ − A₂ − A₃`, where
`T_a` is the sum of the field over the `m`-neighborhood of site `a`.
This file provides the session-1 layer:

* `norm_exp_I_mul_sub_one_le` — `‖e^{ix} − 1‖ ≤ |x|` (all real `x`);
* `norm_exp_I_mul_sub_one_sub_le` — `‖e^{ix} − 1 − ix‖ ≤ x²/2`
  (all real `x`; mathlib only has the `‖z‖ ≤ 1`-restricted complex
  version) — the kernel inequality behind the `A₂` bound;
* `stein_blocking_identity` — **the algebraic decomposition**: for
  any finite family `y : ι → ℂ`, any "local sums" `t : ι → ℂ`, and
  any `z : ℂ` (instantiated as `z = iλ`),

      (z − S)·e^{zS} = A₁ − A₂ − A₃,   S = Σ_a y_a,
      A₁ = z·e^{zS}·(1 − Σ_a y_a t_a),
      A₂ = e^{zS}·Σ_a y_a (1 − e^{−z t_a} − z t_a),
      A₃ = Σ_a y_a e^{z(S − t_a)};

  the identity is purely algebraic — `t` need not be a neighborhood
  sum, so the same lemma serves every blocking schedule;
* `norm_A2_le` — the pointwise `A₂` bound
  `‖A₂‖ ≤ (λ²/2)·Σ_a |y_a| t_a²` (real `y, t`, `z = iλ`);
* `norm_integral_centered_mul_le` — the per-site `A₃` bound, the
  first consumer of M2b: for centered bounded `𝔐`-measurable `ξ` and
  unimodular `𝔑`-measurable `V`, `‖E[ξV]‖ ≤ 16·C₁·α(𝔐, 𝔑)`.
-/
import Mathlib
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.SteinLimit

namespace SteinGate

open MeasureTheory Complex Finset

/-! ## Kernel inequalities on the imaginary axis -/

section Kernel

/-- `e^{ix} − 1 = ∫₀ˣ i e^{it} dt`. -/
private lemma exp_I_mul_sub_one_eq (x : ℝ) :
    Complex.exp (Complex.I * x) - 1
      = ∫ t in (0:ℝ)..x, Complex.I * Complex.exp (Complex.I * t) := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) x,
      HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
        (Complex.I * Complex.exp (Complex.I * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.I * Complex.exp (Complex.I * t)) volume 0 x :=
    (Continuous.intervalIntegrable (by continuity) _ _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [h]

/-- `‖e^{ix} − 1‖ ≤ |x|` for every real `x`. -/
theorem norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
  rw [exp_I_mul_sub_one_eq]
  refine le_trans
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_)
    (by simp)
  intro t _
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem norm_exp_I_mul_sub_one_sub_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ x ^ 2 / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) x,
      HasDerivAt
        (fun s : ℝ => Complex.exp (Complex.I * s) - 1 - Complex.I * s)
        (Complex.I * (Complex.exp (Complex.I * t) - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
        (Complex.I * Complex.exp (Complex.I * t)) t := by
      simpa [mul_comm] using h1.cexp
    have h3 := (h2.sub_const 1).sub h1
    convert h3 using 1 <;> first | rfl | ring
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.I * (Complex.exp (Complex.I * t) - 1))
      volume 0 x :=
    (Continuous.intervalIntegrable (by continuity) _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  have heq : Complex.exp (Complex.I * x) - 1 - Complex.I * x
      = ∫ t in (0:ℝ)..x, Complex.I * (Complex.exp (Complex.I * t) - 1) := by
    rw [hftc]; ring
  rw [heq]
  calc ‖∫ t in (0:ℝ)..x, Complex.I * (Complex.exp (Complex.I * t) - 1)‖
      ≤ ∫ t in (0:ℝ)..x, ‖Complex.I * (Complex.exp (Complex.I * t) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx
    _ ≤ ∫ t in (0:ℝ)..x, t := by
        apply intervalIntegral.integral_mono_on hx
        · exact (Continuous.intervalIntegrable (by continuity) _ _)
        · exact intervalIntegral.intervalIntegrable_id
        · intro t ht
          rw [norm_mul, Complex.norm_I, one_mul]
          calc ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| :=
                norm_exp_I_mul_sub_one_le t
            _ = t := abs_of_nonneg ht.1
    _ = x ^ 2 / 2 := by
        rw [integral_id]
        ring

/-- **The kernel inequality**: `‖e^{ix} − 1 − ix‖ ≤ x²/2` for every
real `x` (no smallness restriction, unlike mathlib's
`Complex.norm_exp_sub_one_sub_id_le`). -/
theorem norm_exp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ x ^ 2 / 2 := by
  rcases le_total 0 x with hx | hx
  · exact norm_exp_I_mul_sub_one_sub_le_of_nonneg hx
  · have hsymm : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖
        = ‖Complex.exp (Complex.I * (-x : ℝ)) - 1 - Complex.I * (-x : ℝ)‖ := by
      have hconj : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1
            - Complex.I * ((-x : ℝ) : ℂ)
          = starRingEnd ℂ
              (Complex.exp (Complex.I * x) - 1 - Complex.I * x) := by
        simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
          map_one, ← Complex.exp_conj]
        push_cast
        ring_nf
      rw [hconj, RCLike.norm_conj]
    rw [hsymm]
    calc ‖Complex.exp (Complex.I * (-x : ℝ)) - 1 - Complex.I * (-x : ℝ)‖
        ≤ (-x) ^ 2 / 2 :=
          norm_exp_I_mul_sub_one_sub_le_of_nonneg (by linarith)
      _ = x ^ 2 / 2 := by ring

/-- **Two-branch kernel inequality**:
`‖1 − e^{−ix} − ix‖ ≤ min(x²/2, 2|x|)` for every real `x`. -/
theorem norm_one_sub_exp_neg_I_mul_sub_le (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(Complex.I * x)) - Complex.I * x‖
      ≤ min (x ^ 2 / 2) (2 * |x|) := by
  apply le_min
  · have hx : (1 : ℂ) - Complex.exp (-(Complex.I * x)) - Complex.I * x =
        -(Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1 - Complex.I * ((-x : ℝ) : ℂ)) := by
      have harg : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
      push_cast
      ring
    rw [hx, norm_neg]
    calc ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1 - Complex.I * ((-x : ℝ) : ℂ)‖
        ≤ (-x) ^ 2 / 2 := norm_exp_I_mul_sub_one_sub_le (-x)
      _ = x ^ 2 / 2 := by ring
  · have hsub : (1 : ℂ) - Complex.exp (-(Complex.I * x)) =
        -(Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1) := by
      have harg : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
      ring
    calc ‖(1 : ℂ) - Complex.exp (-(Complex.I * x)) - Complex.I * x‖
        ≤ ‖(1 : ℂ) - Complex.exp (-(Complex.I * x))‖ + ‖Complex.I * (x : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ |-x| + |x| := by
          apply add_le_add
          · rw [hsub, norm_neg]
            exact norm_exp_I_mul_sub_one_le (-x)
          · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = 2 * |x| := by rw [abs_neg]; ring

end Kernel

/-! ## The blocking decomposition -/

section Decomposition

variable {ι : Type*}

/-- **The Stein blocking identity** (Bolthausen 1982, display (4);
Karácsony 2006, p. 153): for any finite family `y`, any local sums
`t`, and any `z ∈ ℂ` (instantiated as `z = iλ`), with `S = Σ_a y_a`,

    (z − S)·e^{zS} = A₁ − A₂ − A₃.

Purely algebraic: `t` is arbitrary, so the same identity serves every
neighborhood/blocking schedule. -/
theorem stein_blocking_identity (A : Finset ι) (y t : ι → ℂ) (z : ℂ) :
    (z - ∑ a ∈ A, y a) * Complex.exp (z * ∑ a ∈ A, y a)
      = z * Complex.exp (z * ∑ a ∈ A, y a) * (1 - ∑ a ∈ A, y a * t a)
        - Complex.exp (z * ∑ a ∈ A, y a)
            * ∑ a ∈ A, y a * (1 - Complex.exp (-(z * t a)) - z * t a)
        - ∑ a ∈ A, y a * Complex.exp (z * (∑ b ∈ A, y b - t a)) := by
  set S : ℂ := ∑ a ∈ A, y a with hS
  set E : ℂ := Complex.exp (z * S) with hE
  -- A₃'s exponentials factor through E
  have hsplit : ∀ a ∈ A,
      y a * Complex.exp (z * (S - t a))
        = y a * (E * Complex.exp (-(z * t a))) := by
    intro a _
    congr 1
    rw [hE, ← Complex.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl hsplit]
  -- distribute the A₂ sum
  have hA2 : ∑ a ∈ A, y a * (1 - Complex.exp (-(z * t a)) - z * t a)
      = (∑ a ∈ A, y a) - (∑ a ∈ A, y a * Complex.exp (-(z * t a)))
        - z * ∑ a ∈ A, y a * t a := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hA2, ← hS]
  -- now an identity in the atoms S, E, and two opaque sums
  have h3 : ∑ a ∈ A, y a * (E * Complex.exp (-(z * t a)))
      = E * ∑ a ∈ A, y a * Complex.exp (-(z * t a)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h3]
  ring

end Decomposition

/-! ## The pointwise A₂ bound -/

section A2Bound

variable {ι : Type*}

/-- **Pointwise `A₂` bound**: with `z = iλ` and real data `y, t`,

    ‖Σ_a y_a (1 − e^{−iλ t_a} − iλ t_a)‖ ≤ (λ²/2)·Σ_a |y_a| t_a².

(The prefactor `e^{iλS}` of `A₂` is unimodular, so this bounds `‖A₂‖`.) -/
theorem norm_A2_sum_le (A : Finset ι) (y t : ι → ℝ) (lam : ℝ) :
    ‖∑ a ∈ A, (y a : ℂ)
        * (1 - Complex.exp (-(Complex.I * lam * t a)) - Complex.I * lam * t a)‖
      ≤ lam ^ 2 / 2 * ∑ a ∈ A, |y a| * t a ^ 2 := by
  calc ‖∑ a ∈ A, (y a : ℂ)
          * (1 - Complex.exp (-(Complex.I * lam * t a)) - Complex.I * lam * t a)‖
      ≤ ∑ a ∈ A, ‖(y a : ℂ)
          * (1 - Complex.exp (-(Complex.I * lam * t a)) - Complex.I * lam * t a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ A, |y a| * (lam ^ 2 / 2 * t a ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        -- 1 − e^{−iλt} − iλt = −(e^{ix} − 1 − ix) at x = −λt
        have hb := norm_exp_I_mul_sub_one_sub_le (-(lam * t a))
        have hx : (1 : ℂ) - Complex.exp (-(Complex.I * lam * t a))
            - Complex.I * lam * t a
            = -(Complex.exp (Complex.I * ((-(lam * t a) : ℝ) : ℂ)) - 1
                - Complex.I * ((-(lam * t a) : ℝ) : ℂ)) := by
          have harg : -(Complex.I * lam * t a)
              = Complex.I * ((-(lam * t a) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [harg]
          push_cast
          ring
        rw [hx, norm_neg]
        calc ‖Complex.exp (Complex.I * ((-(lam * t a) : ℝ) : ℂ)) - 1
                - Complex.I * ((-(lam * t a) : ℝ) : ℂ)‖
            ≤ (-(lam * t a)) ^ 2 / 2 := hb
          _ = lam ^ 2 / 2 * t a ^ 2 := by ring
    _ = lam ^ 2 / 2 * ∑ a ∈ A, |y a| * t a ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring

end A2Bound

/-! ## The per-site A₃ bound (first consumer of M2b) -/

section IntegralHelper

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Ambient helper: the complex coercion of a centered integrable real
variable integrates to zero. -/
private lemma integral_coe_eq_zero {ξ : Ω → ℝ} (hξi : Integrable ξ μ)
    (hcent : ∫ ω, ξ ω ∂μ = 0) :
    (∫ ω, (ξ ω : ℂ) ∂μ) = 0 := by
  have hUi : Integrable (fun ω => (ξ ω : ℂ)) μ := hξi.ofReal
  apply Complex.ext
  · have h1 : (∫ ω, (ξ ω : ℂ) ∂μ).re = ∫ ω, ((ξ ω : ℂ)).re ∂μ := by
      simpa using (Complex.reCLM.integral_comp_comm hUi).symm
    rw [h1]
    simpa using hcent
  · have h2 : (∫ ω, (ξ ω : ℂ) ∂μ).im = ∫ ω, ((ξ ω : ℂ)).im ∂μ := by
      simpa using (Complex.imCLM.integral_comp_comm hUi).symm
    rw [h2]
    simp

end IntegralHelper

section A3Bound

variable {Ω : Type*}

/-- **Per-site `A₃` bound**: for a centered bounded `𝔐`-measurable
real variable `ξ` and a unimodular (or merely bounded-by-one)
`𝔑`-measurable complex variable `V`,

    ‖E[ξ·V]‖ ≤ 16·C₁·α(𝔐, 𝔑).

Bolthausen applies this with `ξ = X_a` (centered field value, local
σ-algebra) and `V = e^{iλ(S̄ − S̄_{a,m})}` (measurable w.r.t. the
sites at distance > m from `a`). -/
theorem norm_integral_centered_mul_le
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {ξ : Ω → ℝ} (hξ : @Measurable Ω ℝ mM _ ξ)
    {V : Ω → ℂ} (hV : @Measurable Ω ℂ mN _ V)
    {C₁ : ℝ} (hC₁ : ∀ ω, |ξ ω| ≤ C₁) (hC₁0 : 0 ≤ C₁)
    (hVb : ∀ ω, ‖V ω‖ ≤ 1)
    (hcent : ∫ ω, ξ ω ∂μ = 0) :
    ‖∫ ω, (ξ ω : ℂ) * V ω ∂μ‖
      ≤ 16 * C₁ * @alphaMixCoef Ω m0 μ mM mN := by
  set U : Ω → ℂ := fun ω => (ξ ω : ℂ) with hU_def
  have hUmeas : @Measurable Ω ℂ mM _ U :=
    Complex.measurable_ofReal.comp hξ
  have hUb : ∀ ω, ‖U ω‖ ≤ C₁ := fun ω => by
    rw [hU_def]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact hC₁ ω
  have hbound := @norm_complex_cov_le_of_alphaMixCoef Ω m0 μ inferInstance
    mM mN hmM hmN U V hUmeas hV C₁ 1 hUb hVb hC₁0 one_pos.le
  -- E[U] = (E[ξ] : ℂ) = 0
  have hUm0 : @Measurable Ω ℂ m0 _ U :=
    @Measurable.mono Ω ℂ mM m0 _ _ U hUmeas hmM le_rfl
  have hξm0 : @Measurable Ω ℝ m0 _ ξ :=
    @Measurable.mono Ω ℝ mM m0 _ _ ξ hξ hmM le_rfl
  have hξaesm : @AEStronglyMeasurable Ω ℝ _ m0 m0 ξ μ :=
    hξm0.aestronglyMeasurable
  have hξi : Integrable ξ μ :=
    Integrable.mono' (integrable_const C₁) hξaesm
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hC₁ ω)
  have hEU : (∫ ω, U ω ∂μ) = 0 := by
    simp only [hU_def]
    exact @integral_coe_eq_zero Ω m0 μ ξ hξi hcent
  rw [hEU, zero_mul, sub_zero] at hbound
  calc ‖∫ ω, (ξ ω : ℂ) * V ω ∂μ‖
      ≤ 16 * C₁ * 1 * @alphaMixCoef Ω m0 μ mM mN := hbound
    _ = 16 * C₁ * @alphaMixCoef Ω m0 μ mM mN := by ring

end A3Bound


/-! ## Part 2: integrated bounds -/

section VarianceExpansion

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Finite-family variance expansion** (the engine of the `A₁`
estimate): if every pair covariance is bounded by `β a b`, then the
variance of the finite sum is bounded by `Σ_{a,b} β a b`.  In part 3
the `β`'s come from M2a/M2b at long range and from crude
boundedness at short range — Bolthausen's display (5). -/
theorem abs_var_sum_le_sum_covBound (A : Finset ι) (W : ι → Ω → ℝ)
    (hm : ∀ a, Measurable (W a)) {C : ι → ℝ} (hb : ∀ a ω, |W a ω| ≤ C a)
    {β : ι → ι → ℝ}
    (hcov : ∀ a ∈ A, ∀ b ∈ A,
      |(∫ ω, W a ω * W b ω ∂μ) - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)|
        ≤ β a b) :
    |(∫ ω, (∑ a ∈ A, W a ω) ^ 2 ∂μ) - (∫ ω, ∑ a ∈ A, W a ω ∂μ) ^ 2|
      ≤ ∑ a ∈ A, ∑ b ∈ A, β a b := by
  have hbnd : ∀ {f : Ω → ℝ} {K : ℝ}, Measurable f → (∀ ω, |f ω| ≤ K) →
      Integrable f μ := fun {f K} hf hK =>
    Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hK ω)
  have hWi : ∀ a, Integrable (W a) μ := fun a => hbnd (hm a) (hb a)
  have hWWi : ∀ a b, Integrable (fun ω => W a ω * W b ω) μ := fun a b =>
    hbnd ((hm a).mul (hm b)) (K := C a * C b) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hb a ω) (hb b ω) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hb a ω))
  -- expand the square of the sum
  have hsq : (∫ ω, (∑ a ∈ A, W a ω) ^ 2 ∂μ)
      = ∑ a ∈ A, ∑ b ∈ A, ∫ ω, W a ω * W b ω ∂μ := by
    have hpt : ∀ ω, (∑ a ∈ A, W a ω) ^ 2
        = ∑ a ∈ A, ∑ b ∈ A, W a ω * W b ω := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hpt]
    rw [integral_finsetSum A fun a _ => integrable_finsetSum A
      fun b _ => hWWi a b]
    exact Finset.sum_congr rfl fun a _ =>
      integral_finsetSum A fun b _ => hWWi a b
  -- expand the square of the integral
  have hsqI : (∫ ω, ∑ a ∈ A, W a ω ∂μ) ^ 2
      = ∑ a ∈ A, ∑ b ∈ A, (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ) := by
    rw [integral_finsetSum A fun a _ => hWi a, sq, Finset.sum_mul_sum]
  rw [hsq, hsqI, ← Finset.sum_sub_distrib]
  calc |∑ a ∈ A, ((∑ b ∈ A, ∫ ω, W a ω * W b ω ∂μ)
          - ∑ b ∈ A, (∫ ω, W a ω ∂μ) * ∫ ω, W b ω ∂μ)|
      ≤ ∑ a ∈ A, |(∑ b ∈ A, ∫ ω, W a ω * W b ω ∂μ)
          - ∑ b ∈ A, (∫ ω, W a ω ∂μ) * ∫ ω, W b ω ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, β a b := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← Finset.sum_sub_distrib]
        calc |∑ b ∈ A, ((∫ ω, W a ω * W b ω ∂μ)
                - (∫ ω, W a ω ∂μ) * ∫ ω, W b ω ∂μ)|
            ≤ ∑ b ∈ A, |(∫ ω, W a ω * W b ω ∂μ)
                - (∫ ω, W a ω ∂μ) * ∫ ω, W b ω ∂μ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b ∈ A, β a b :=
              Finset.sum_le_sum fun b hb' => hcov a ha b hb'

end VarianceExpansion

section IntegratedBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Integrated `A₁` bound**: `‖E[A₁]‖ ≤ |λ|·E|1 − Σ_a Y_a T_a|`.
(The second moment of `1 − Σ Y_a T_a` is then controlled by
`abs_var_sum_le_sum_covBound`.) -/
theorem norm_integral_A1_le (lam : ℝ) (S G : Ω → ℝ) :
    ‖∫ ω, Complex.I * lam * Complex.exp (Complex.I * lam * S ω) * (G ω : ℂ) ∂μ‖
      ≤ |lam| * ∫ ω, |G ω| ∂μ := by
  calc ‖∫ ω, Complex.I * lam * Complex.exp (Complex.I * lam * S ω) * (G ω : ℂ) ∂μ‖
      ≤ ∫ ω, ‖Complex.I * lam * Complex.exp (Complex.I * lam * S ω) * (G ω : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, |lam| * |G ω| ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
        have h1 : ‖Complex.exp (Complex.I * lam * S ω)‖ = 1 := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re]
        rw [h1, mul_one]
        simp [Complex.norm_real, Real.norm_eq_abs]
    _ = |lam| * ∫ ω, |G ω| ∂μ := by
        rw [integral_const_mul]

/-- **Integrated `A₂` bound**:
`‖E[A₂]‖ ≤ (λ²/2)·Σ_a E[|Y_a|·T_a²]`. -/
theorem norm_integral_A2_le (A : Finset ι) (Y T : ι → Ω → ℝ) (S : Ω → ℝ)
    (lam : ℝ)
    (hYm : ∀ a, Measurable (Y a)) (hTm : ∀ a, Measurable (T a))
    {CY CT : ι → ℝ} (hYb : ∀ a ω, |Y a ω| ≤ CY a) (hTb : ∀ a ω, |T a ω| ≤ CT a) :
    ‖∫ ω, Complex.exp (Complex.I * lam * S ω)
        * ∑ a ∈ A, (Y a ω : ℂ)
            * (1 - Complex.exp (-(Complex.I * lam * T a ω))
               - Complex.I * lam * T a ω) ∂μ‖
      ≤ lam ^ 2 / 2 * ∑ a ∈ A, ∫ ω, |Y a ω| * T a ω ^ 2 ∂μ := by
  have hbnd : ∀ {f : Ω → ℝ} {K : ℝ}, Measurable f → (∀ ω, |f ω| ≤ K) →
      Integrable f μ := fun {f K} hf hK =>
    Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hK ω)
  have hdom : ∀ a, Integrable (fun ω => |Y a ω| * T a ω ^ 2) μ := fun a =>
    hbnd ((hYm a).abs.mul ((hTm a).pow_const 2))
      (K := CY a * CT a ^ 2) fun ω => by
        rw [abs_mul, abs_abs, abs_pow, sq_abs]
        apply mul_le_mul (hYb a ω) _ (sq_nonneg _)
          (le_trans (abs_nonneg _) (hYb a ω))
        calc T a ω ^ 2 = |T a ω| ^ 2 := (sq_abs _).symm
          _ ≤ CT a ^ 2 := by
              have := hTb a ω
              have := abs_nonneg (T a ω)
              nlinarith
  calc ‖∫ ω, Complex.exp (Complex.I * lam * S ω)
          * ∑ a ∈ A, (Y a ω : ℂ)
              * (1 - Complex.exp (-(Complex.I * lam * T a ω))
                 - Complex.I * lam * T a ω) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * lam * S ω)
          * ∑ a ∈ A, (Y a ω : ℂ)
              * (1 - Complex.exp (-(Complex.I * lam * T a ω))
                 - Complex.I * lam * T a ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, lam ^ 2 / 2 * ∑ a ∈ A, |Y a ω| * T a ω ^ 2 ∂μ := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => norm_nonneg _)
          (((integrable_finsetSum A fun a _ => hdom a).const_mul _))
        filter_upwards with ω
        rw [norm_mul]
        have h1 : ‖Complex.exp (Complex.I * lam * S ω)‖ = 1 := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re]
        rw [h1, one_mul]
        exact norm_A2_sum_le A (fun a => Y a ω) (fun a => T a ω) lam
    _ = lam ^ 2 / 2 * ∑ a ∈ A, ∫ ω, |Y a ω| * T a ω ^ 2 ∂μ := by
        rw [integral_const_mul,
          integral_finsetSum A fun a _ => hdom a]

end IntegratedBounds

section A3Integrated

variable {Ω ι : Type*}

/-- **Integrated `A₃` bound** (per-site σ-algebra families): if each
`Y_a` is centered, bounded by `C a`, and `𝔐_a`-measurable, and each
remainder `R_a = S − T_a` is `𝔑_a`-measurable, then

    ‖E[Σ_a Y_a e^{iλR_a}]‖ ≤ Σ_a 16·C_a·α(𝔐_a, 𝔑_a). -/
theorem norm_integral_A3_le
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (Y R : ι → Ω → ℝ)
    (mM mN : ι → MeasurableSpace Ω)
    (hmM : ∀ a, mM a ≤ m0) (hmN : ∀ a, mN a ≤ m0)
    (hY : ∀ a, @Measurable Ω ℝ (mM a) _ (Y a))
    (hR : ∀ a, @Measurable Ω ℝ (mN a) _ (R a))
    {C : ι → ℝ} (hC : ∀ a ω, |Y a ω| ≤ C a) (hC0 : ∀ a, 0 ≤ C a)
    (hcent : ∀ a, ∫ ω, Y a ω ∂μ = 0) (lam : ℝ) :
    ‖∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
        * Complex.exp (Complex.I * lam * R a ω) ∂μ‖
      ≤ ∑ a ∈ A, 16 * C a * @alphaMixCoef Ω m0 μ (mM a) (mN a) := by
  have hYm0 : ∀ a, @Measurable Ω ℝ m0 _ (Y a) := fun a =>
    @Measurable.mono Ω ℝ (mM a) m0 _ _ (Y a) (hY a) (hmM a) le_rfl
  have hRm0 : ∀ a, @Measurable Ω ℝ m0 _ (R a) := fun a =>
    @Measurable.mono Ω ℝ (mN a) m0 _ _ (R a) (hR a) (hmN a) le_rfl
  -- the summands are integrable (bounded × unimodular)
  have hsummand : ∀ a, Integrable
      (fun ω => (Y a ω : ℂ) * Complex.exp (Complex.I * lam * R a ω)) μ := by
    intro a
    have hm : @Measurable Ω ℂ m0 _
        (fun ω => (Y a ω : ℂ) * Complex.exp (Complex.I * lam * R a ω)) := by
      apply Measurable.mul
      · exact Complex.measurable_ofReal.comp (hYm0 a)
      · exact Complex.measurable_exp.comp
          (((Complex.measurable_ofReal.comp (hRm0 a)).const_mul
            (Complex.I * lam)))
    apply Integrable.mono' (integrable_const (C a))
      hm.aestronglyMeasurable
    filter_upwards with ω
    rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * lam * R a ω)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [h1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hC a ω
  rw [integral_finsetSum A fun a _ => hsummand a]
  calc ‖∑ a ∈ A, ∫ ω, (Y a ω : ℂ)
          * Complex.exp (Complex.I * lam * R a ω) ∂μ‖
      ≤ ∑ a ∈ A, ‖∫ ω, (Y a ω : ℂ)
          * Complex.exp (Complex.I * lam * R a ω) ∂μ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ A, 16 * C a * @alphaMixCoef Ω m0 μ (mM a) (mN a) := by
        apply Finset.sum_le_sum
        intro a _
        apply @norm_integral_centered_mul_le Ω m0 μ inferInstance
          (mM a) (mN a) (hmM a) (hmN a) (Y a) (hY a)
          (fun ω => Complex.exp (Complex.I * lam * R a ω)) ?_
          (C a) (hC a) (hC0 a) ?_ (hcent a)
        · exact Complex.measurable_exp.comp
            (((Complex.measurable_ofReal.comp (hR a)).const_mul
              (Complex.I * lam)))
        · intro ω
          rw [Complex.norm_exp]
          simp [Complex.mul_re]

end A3Integrated


/-! ## Part 3: the master Stein-defect bound -/

section MasterBound

variable {Ω ι : Type*}

/-- **The master blocking bound** (M2c, assembled): for a finite system
with sum `S = Σ_{a∈A} Y_a` and arbitrary local sums `T_a`,

    ‖steinDefect (law S) s‖
      ≤ |s|·E|1 − Σ_a Y_aT_a|  +  (s²/2)·Σ_a E[|Y_a|T_a²]
        +  Σ_a 16·C_a·α(𝔐_a, 𝔑_a).

The three terms are Bolthausen's `A₁`, `A₂`, `A₃`; the first is then
controlled by `abs_var_sum_le_sum_covBound`, the third by the mixing
decay of the field. -/
theorem norm_steinDefect_map_le
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (Y T : ι → Ω → ℝ)
    (mM mN : ι → MeasurableSpace Ω)
    (hmM : ∀ a, mM a ≤ m0) (hmN : ∀ a, mN a ≤ m0)
    (hYloc : ∀ a, @Measurable Ω ℝ (mM a) _ (Y a))
    (hRloc : ∀ a, @Measurable Ω ℝ (mN a) _
      (fun ω => (∑ b ∈ A, Y b ω) - T a ω))
    (hTm : ∀ a, Measurable (T a))
    {CY CT : ι → ℝ}
    (hYb : ∀ a ω, |Y a ω| ≤ CY a) (hTb : ∀ a ω, |T a ω| ≤ CT a)
    (hCY0 : ∀ a, 0 ≤ CY a)
    (hcent : ∀ a, ∫ ω, Y a ω ∂μ = 0) (s : ℝ) :
    ‖steinDefect (μ.map (fun ω => ∑ a ∈ A, Y a ω)) s‖
      ≤ |s| * (∫ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ∂μ)
        + s ^ 2 / 2 * ∑ a ∈ A, (∫ ω, |Y a ω| * T a ω ^ 2 ∂μ)
        + ∑ a ∈ A, 16 * CY a * @alphaMixCoef Ω m0 μ (mM a) (mN a) := by
  have hYm : ∀ a, Measurable (Y a) := fun a =>
    @Measurable.mono Ω ℝ (mM a) m0 _ _ (Y a) (hYloc a) (hmM a) le_rfl
  set S : Ω → ℝ := fun ω => ∑ a ∈ A, Y a ω with hS_def
  have hSm : Measurable S := Finset.measurable_sum A fun a _ => hYm a
  -- 1. unfold the pushforward
  have hmap : steinDefect (μ.map S) s
      = ∫ ω, ((s : ℂ) * Complex.I - (S ω : ℂ))
          * Complex.exp (s * S ω * Complex.I) ∂μ := by
    rw [steinDefect]
    rw [integral_map hSm.aemeasurable]
    exact (Continuous.aestronglyMeasurable (by continuity))
  rw [hmap]
  -- 2. pointwise blocking decomposition (z = I·s)
  have hpt : ∀ ω, ((s : ℂ) * Complex.I - (S ω : ℂ))
        * Complex.exp (s * S ω * Complex.I)
      = Complex.I * s * Complex.exp (Complex.I * s * S ω)
            * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)
        - Complex.exp (Complex.I * s * S ω)
            * ∑ a ∈ A, (Y a ω : ℂ)
                * (1 - Complex.exp (-(Complex.I * s * T a ω))
                   - Complex.I * s * T a ω)
        - ∑ a ∈ A, (Y a ω : ℂ)
            * Complex.exp (Complex.I * s * (S ω - T a ω)) := by
    intro ω
    have hid := stein_blocking_identity A
      (fun a => ((Y a ω : ℝ) : ℂ)) (fun a => ((T a ω : ℝ) : ℂ))
      (Complex.I * s)
    simp only [hS_def]
    push_cast
    push_cast at hid
    ring_nf
    ring_nf at hid
    convert hid using 2 <;> ring_nf
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  -- 3. split the integral (with explicit-lambda integrability)
  have hbndC : ∀ {f : Ω → ℂ} {K : ℝ}, Measurable f → (∀ ω, ‖f ω‖ ≤ K) →
      Integrable f μ := fun {f K} hf hK =>
    Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hK)
  set KG : ℝ := 1 + ∑ a ∈ A, CY a * CT a with hKG_def
  have hGb : ∀ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ≤ KG := by
    intro ω
    rw [hKG_def]
    calc |1 - ∑ a ∈ A, Y a ω * T a ω|
        ≤ |(1 : ℝ)| + |∑ a ∈ A, Y a ω * T a ω| := abs_sub _ _
      _ ≤ 1 + ∑ a ∈ A, CY a * CT a := by
          rw [abs_one]
          gcongr
          calc |∑ a ∈ A, Y a ω * T a ω| ≤ ∑ a ∈ A, |Y a ω * T a ω| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a ∈ A, CY a * CT a := by
                apply Finset.sum_le_sum
                intro a _
                rw [abs_mul]
                exact mul_le_mul (hYb a ω) (hTb a ω) (abs_nonneg _)
                  (le_trans (abs_nonneg _) (hYb a ω))
  have hGm : Measurable fun ω => (1 : ℝ) - ∑ a ∈ A, Y a ω * T a ω :=
    (measurable_const.sub
      (Finset.measurable_sum A fun a _ => (hYm a).mul (hTm a)))
  have hexpSm : Measurable fun ω => Complex.exp (Complex.I * s * S ω) :=
    Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp hSm).const_mul (Complex.I * s))
  -- shared measurability and pointwise bounds for A₁, A₂
  have hA1m : Measurable (fun ω =>
      Complex.I * s * Complex.exp (Complex.I * s * S ω)
        * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)) :=
    (hexpSm.const_mul _).mul (Complex.measurable_ofReal.comp hGm)
  have hexp1 : ∀ ω, ‖Complex.exp (Complex.I * s * S ω)‖ = 1 := by
    intro ω
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hA1pt : ∀ ω, ‖Complex.I * s * Complex.exp (Complex.I * s * S ω)
        * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)‖ ≤ |s| * KG := by
    intro ω
    calc ‖Complex.I * s * Complex.exp (Complex.I * s * S ω)
            * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)‖
        = ‖Complex.I * (s : ℂ)‖ * ‖Complex.exp (Complex.I * s * S ω)‖
            * ‖((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul]
      _ = |s| * |1 - ∑ a ∈ A, Y a ω * T a ω| := by
          rw [hexp1 ω, mul_one, Complex.norm_real, Real.norm_eq_abs]
          congr 1
          simp only [norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |s| * KG :=
          mul_le_mul_of_nonneg_left (hGb ω) (abs_nonneg s)
  have hA1i : Integrable (fun ω =>
      Complex.I * s * Complex.exp (Complex.I * s * S ω)
        * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)) μ :=
    hbndC hA1m hA1pt
  -- A₂
  have hYT2 : ∀ a ω, |Y a ω| * T a ω ^ 2 ≤ CY a * CT a ^ 2 := by
    intro a ω
    apply mul_le_mul (hYb a ω) _ (sq_nonneg _)
      (le_trans (abs_nonneg _) (hYb a ω))
    calc T a ω ^ 2 = |T a ω| ^ 2 := (sq_abs _).symm
      _ ≤ CT a ^ 2 := by
          have := hTb a ω
          have := abs_nonneg (T a ω)
          nlinarith
  have hA2m : Measurable (fun ω =>
      Complex.exp (Complex.I * s * S ω)
        * ∑ a ∈ A, (Y a ω : ℂ)
            * (1 - Complex.exp (-(Complex.I * s * T a ω))
               - Complex.I * s * T a ω)) := by
    apply Measurable.mul hexpSm
    apply Finset.measurable_sum
    intro a _
    apply Measurable.mul (Complex.measurable_ofReal.comp (hYm a))
    have hTC : Measurable fun ω => Complex.I * s * (T a ω : ℂ) :=
      (Complex.measurable_ofReal.comp (hTm a)).const_mul _
    exact (measurable_const.sub
      (Complex.measurable_exp.comp hTC.neg)).sub hTC
  have hA2pt : ∀ ω, ‖Complex.exp (Complex.I * s * S ω)
        * ∑ a ∈ A, (Y a ω : ℂ)
            * (1 - Complex.exp (-(Complex.I * s * T a ω))
               - Complex.I * s * T a ω)‖
      ≤ s ^ 2 / 2 * ∑ a ∈ A, CY a * CT a ^ 2 := by
    intro ω
    rw [norm_mul, hexp1 ω, one_mul]
    calc ‖∑ a ∈ A, (Y a ω : ℂ)
            * (1 - Complex.exp (-(Complex.I * s * T a ω))
               - Complex.I * s * T a ω)‖
        ≤ s ^ 2 / 2 * ∑ a ∈ A, |Y a ω| * T a ω ^ 2 :=
          norm_A2_sum_le A (fun a => Y a ω) (fun a => T a ω) s
      _ ≤ s ^ 2 / 2 * ∑ a ∈ A, CY a * CT a ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun a _ => hYT2 a _
  have hA2i : Integrable (fun ω =>
      Complex.exp (Complex.I * s * S ω)
        * ∑ a ∈ A, (Y a ω : ℂ)
            * (1 - Complex.exp (-(Complex.I * s * T a ω))
               - Complex.I * s * T a ω)) μ :=
    hbndC hA2m hA2pt
  -- A₃
  have hA3i : Integrable (fun ω => ∑ a ∈ A, (Y a ω : ℂ)
      * Complex.exp (Complex.I * s * (S ω - T a ω))) μ := by
    apply integrable_finsetSum
    intro a _
    apply hbndC (K := CY a)
    · exact (Complex.measurable_ofReal.comp (hYm a)).mul
        (Complex.measurable_exp.comp
          (((Complex.measurable_ofReal.comp hSm).sub
            (Complex.measurable_ofReal.comp (hTm a))).const_mul
            (Complex.I * s)))
    · intro ω
      have h1 : ‖Complex.exp (Complex.I * s * ((S ω : ℂ) - (T a ω : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hYb a ω
  -- A₁ − A₂ with explicit lambda
  have hA12i : Integrable (fun ω =>
      Complex.I * s * Complex.exp (Complex.I * s * S ω)
          * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ)
        - Complex.exp (Complex.I * s * S ω)
            * ∑ a ∈ A, (Y a ω : ℂ)
                * (1 - Complex.exp (-(Complex.I * s * T a ω))
                   - Complex.I * s * T a ω)) μ := by
    apply hbndC (K := |s| * KG + s ^ 2 / 2 * ∑ a ∈ A, CY a * CT a ^ 2)
      (hA1m.sub hA2m)
    intro ω
    exact le_trans (norm_sub_le _ _) (add_le_add (hA1pt ω) (hA2pt ω))
  -- split the integral
  rw [integral_sub hA12i hA3i, integral_sub hA1i hA2i]
  -- align the A₃ integrand with the lemma's coercion shape
  have hA3cast : (∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
        * Complex.exp (Complex.I * s * (S ω - T a ω)) ∂μ)
      = ∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
        * Complex.exp (Complex.I * s * ((S ω - T a ω : ℝ) : ℂ)) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    push_cast
    ring
  -- triangle + the three bounds
  have b1 := norm_integral_A1_le (μ := μ) s S
    (fun ω => 1 - ∑ a ∈ A, Y a ω * T a ω)
  have b2 := norm_integral_A2_le (μ := μ) A Y T S s hYm hTm hYb hTb
  have b3 := norm_integral_A3_le (μ := μ) A Y
    (fun a ω => S ω - T a ω) mM mN hmM hmN hYloc
    (fun a => hRloc a) hYb hCY0 hcent s
  calc ‖((∫ ω, Complex.I * s * Complex.exp (Complex.I * s * S ω)
            * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ) ∂μ)
          - ∫ ω, Complex.exp (Complex.I * s * S ω)
              * ∑ a ∈ A, (Y a ω : ℂ)
                  * (1 - Complex.exp (-(Complex.I * s * T a ω))
                     - Complex.I * s * T a ω) ∂μ)
        - ∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
            * Complex.exp (Complex.I * s * (S ω - T a ω)) ∂μ‖
      ≤ ‖(∫ ω, Complex.I * s * Complex.exp (Complex.I * s * S ω)
            * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ) ∂μ)
          - ∫ ω, Complex.exp (Complex.I * s * S ω)
              * ∑ a ∈ A, (Y a ω : ℂ)
                  * (1 - Complex.exp (-(Complex.I * s * T a ω))
                     - Complex.I * s * T a ω) ∂μ‖
        + ‖∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
            * Complex.exp (Complex.I * s * (S ω - T a ω)) ∂μ‖ :=
        norm_sub_le _ _
    _ ≤ (‖∫ ω, Complex.I * s * Complex.exp (Complex.I * s * S ω)
            * ((1 - ∑ a ∈ A, Y a ω * T a ω : ℝ) : ℂ) ∂μ‖
          + ‖∫ ω, Complex.exp (Complex.I * s * S ω)
              * ∑ a ∈ A, (Y a ω : ℂ)
                  * (1 - Complex.exp (-(Complex.I * s * T a ω))
                     - Complex.I * s * T a ω) ∂μ‖)
        + ‖∫ ω, ∑ a ∈ A, (Y a ω : ℂ)
            * Complex.exp (Complex.I * s * (S ω - T a ω)) ∂μ‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ |s| * (∫ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ∂μ)
        + s ^ 2 / 2 * ∑ a ∈ A, (∫ ω, |Y a ω| * T a ω ^ 2 ∂μ)
        + ∑ a ∈ A, 16 * CY a * @alphaMixCoef Ω m0 μ (mM a) (mN a) := by
        apply add_le_add (add_le_add b1 b2)
        rw [hA3cast]
        exact b3

end MasterBound




/-! ## Part 3b + M2d: blocking ⟹ CLT -/

section SequentialCLT

open Filter Topology

variable {Ω ι : Type*}

/-- **M2c/M2d, assembled without a uniform moment bound**: the master blocking bound
controls the Stein defect uniformly on compact intervals, so `tendsto_gaussian_of_steinDefect_uniform`
gives weak convergence to `N(0,1)` using only fixed-`n` integrability from boundedness of
`Y_{n,a}` over the finite set `A_n`. -/
theorem tendsto_gaussian_of_blocking_no_moment
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ℕ → Finset ι) (Y T : ℕ → ι → Ω → ℝ)
    (mM mN : ℕ → ι → MeasurableSpace Ω)
    (hmM : ∀ n a, mM n a ≤ m0) (hmN : ∀ n a, mN n a ≤ m0)
    (hYloc : ∀ n a, @Measurable Ω ℝ (mM n a) _ (Y n a))
    (hRloc : ∀ n a, @Measurable Ω ℝ (mN n a) _
      (fun ω => (∑ b ∈ A n, Y n b ω) - T n a ω))
    (hTm : ∀ n a, Measurable (T n a))
    {CY CT : ℕ → ι → ℝ}
    (hYb : ∀ n a ω, |Y n a ω| ≤ CY n a) (hTb : ∀ n a ω, |T n a ω| ≤ CT n a)
    (hCY0 : ∀ n a, 0 ≤ CY n a)
    (hcent : ∀ n a, ∫ ω, Y n a ω ∂μ = 0)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ A n, Y n a ω))
    (h1 : Tendsto (fun n => ∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ)
      atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∑ a ∈ A n, ∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ)
      atTop (𝓝 0))
    (h3 : Tendsto (fun n => ∑ a ∈ A n,
        16 * CY n a * @alphaMixCoef Ω m0 μ (mM n a) (mN n a))
      atTop (𝓝 0)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  have hYm : ∀ n a, Measurable (Y n a) := fun n a =>
    @Measurable.mono Ω ℝ (mM n a) m0 _ _ (Y n a) (hYloc n a) (hmM n a) le_rfl
  have hSm : ∀ n, Measurable (fun ω => ∑ a ∈ A n, Y n a ω) := fun n =>
    Finset.measurable_sum (A n) fun a _ => hYm n a
  have hSi : ∀ n, Integrable (fun ω => ∑ a ∈ A n, Y n a ω) μ := fun n =>
    integrable_finsetSum (A n) fun a _ =>
      Integrable.mono' (integrable_const (CY n a))
        (hYm n a).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hYb n a ω)
  apply tendsto_gaussian_of_steinDefect_uniform _ ?_ ?_
  · intro n
    rw [memLp_one_iff_integrable, hν n]
    rw [integrable_map_measure aestronglyMeasurable_id
      (hSm n).aemeasurable]
    exact hSi n
  · intro t
    refine ⟨fun n =>
        |t| * (∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ)
          + t ^ 2 / 2 * ∑ a ∈ A n, (∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ)
          + ∑ a ∈ A n, 16 * CY n a * @alphaMixCoef Ω m0 μ (mM n a) (mN n a),
      ?_, ?_⟩
    · have hz : (0 : ℝ) = |t| * 0 + t ^ 2 / 2 * 0 + 0 := by ring
      rw [hz]
      exact ((h1.const_mul _).add (h2.const_mul _)).add h3
    · intro n s hs
      have hst : |s| ≤ |t| := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg ht]
          exact hs.2
        · rw [Set.uIcc_of_ge ht] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht]
          linarith [hs.1]
      have hsq : s ^ 2 ≤ t ^ 2 := by
        nlinarith [sq_abs s, sq_abs t, abs_nonneg s, abs_nonneg t, hst]
      have hb1_nonneg : 0 ≤ ∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ :=
        integral_nonneg fun _ => abs_nonneg _
      have hb2_nonneg : 0 ≤ ∑ a ∈ A n, ∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ :=
        Finset.sum_nonneg fun a _ => integral_nonneg fun _ => by positivity
      rw [hν n]
      calc ‖steinDefect (μ.map (fun ω => ∑ a ∈ A n, Y n a ω)) s‖
          ≤ |s| * (∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ)
            + s ^ 2 / 2 * ∑ a ∈ A n, (∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ)
            + ∑ a ∈ A n, 16 * CY n a * @alphaMixCoef Ω m0 μ (mM n a) (mN n a) :=
            norm_steinDefect_map_le (A n) (Y n) (T n) (mM n) (mN n)
              (hmM n) (hmN n) (hYloc n) (hRloc n) (hTm n)
              (hYb n) (hTb n) (hCY0 n) (hcent n) s
        _ ≤ |t| * (∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ)
            + t ^ 2 / 2 * ∑ a ∈ A n, (∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ)
            + ∑ a ∈ A n, 16 * CY n a * @alphaMixCoef Ω m0 μ (mM n a) (mN n a) := by
            gcongr

/-- **M2c/M2d, assembled: the blocking CLT.**  For a sequence of finite
systems (sites `A n`, normalized field `Y n`, local sums `T n`,
near/far σ-algebras `mM n`, `mN n`) whose three Bolthausen terms vanish:

* `h1` — the variance-normalization term `E|1 − Σ_a Y_a T_a| → 0`
  (controlled in applications by `abs_var_sum_le_sum_covBound`),
* `h2` — the local-smallness term `Σ_a E[|Y_a|T_a²] → 0`,
* `h3` — the mixing term `Σ_a C_a·α(𝔐_a, 𝔑_a) → 0`
  (controlled by `alpha_of_expDecay` / polynomial decay),

the laws of the normalized sums converge weakly to `N(0,1)`.  This preserves the
historical `Cmom`/`hmom` signature for downstream callers while delegating directly
to `tendsto_gaussian_of_blocking_no_moment`. -/
theorem tendsto_gaussian_of_blocking
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ℕ → Finset ι) (Y T : ℕ → ι → Ω → ℝ)
    (mM mN : ℕ → ι → MeasurableSpace Ω)
    (hmM : ∀ n a, mM n a ≤ m0) (hmN : ∀ n a, mN n a ≤ m0)
    (hYloc : ∀ n a, @Measurable Ω ℝ (mM n a) _ (Y n a))
    (hRloc : ∀ n a, @Measurable Ω ℝ (mN n a) _
      (fun ω => (∑ b ∈ A n, Y n b ω) - T n a ω))
    (hTm : ∀ n a, Measurable (T n a))
    {CY CT : ℕ → ι → ℝ}
    (hYb : ∀ n a ω, |Y n a ω| ≤ CY n a) (hTb : ∀ n a ω, |T n a ω| ≤ CT n a)
    (hCY0 : ∀ n a, 0 ≤ CY n a)
    (hcent : ∀ n a, ∫ ω, Y n a ω ∂μ = 0)
    {Cmom : ℝ}
    (_hmom : ∀ n, ∫ ω, |∑ a ∈ A n, Y n a ω| ∂μ ≤ Cmom)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ A n, Y n a ω))
    (h1 : Tendsto (fun n => ∫ ω, |1 - ∑ a ∈ A n, Y n a ω * T n a ω| ∂μ)
      atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∑ a ∈ A n, ∫ ω, |Y n a ω| * T n a ω ^ 2 ∂μ)
      atTop (𝓝 0))
    (h3 : Tendsto (fun n => ∑ a ∈ A n,
        16 * CY n a * @alphaMixCoef Ω m0 μ (mM n a) (mN n a))
      atTop (𝓝 0)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) :=
  tendsto_gaussian_of_blocking_no_moment A Y T mM mN hmM hmN hYloc hRloc hTm
    hYb hTb hCY0 hcent ν hν h1 h2 h3

end SequentialCLT

end SteinGate
