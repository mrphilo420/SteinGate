/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the `j = 0` case, Dudley's auxiliary function `H`

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), proof of Proposition 1.36
for `j = 0`. Dudley introduces the auxiliary function (in `ν`, printed p. 49-50, PDF p. 62-63)
```
  H(ν) := (3/2)·log(3/2) − (1/2)·log(2π) + ν/4 + 0.4/ν − (1/2)·log(ν),
```
and needs `H(ν) ≥ c` for some explicit positive constant `c` and all `ν > 0` (Dudley's own target
constant, the *exact* minimum, is `0.01534…`). This file proves the deliberately weaker, easier,
round bound `H(ν) ≥ 0.01` for all `ν > 0` — comfortably sufficient for Proposition 1.36's needs,
with a large numeric margin (the true minimum `H(ν₀) ≈ 0.015340` at `ν₀ = 1+√2.6 ≈ 2.61245` sits
well above `0.01`).

**Proof strategy.** `H'(ν) = 1/4 − 0.4/ν² − 1/(2ν) = (ν²−2ν−1.6)/(4ν²)`. The quadratic
`ν²−2ν−1.6` factors (using its own root as witness) as `(ν−ν₀)(ν+ν₀−2)` where
`ν₀ := 1+√2.6`; since `ν₀ > 2`, the second factor `ν+ν₀−2` is strictly positive for every `ν>0`,
so the *sign* of `H'(ν)` exactly tracks the sign of `ν−ν₀`: `H' ≤ 0` on `(0,ν₀]`, `H' ≥ 0` on
`[ν₀,∞)`. Two monotonicity lemmas (`antitoneOn_of_deriv_nonpos` / `monotoneOn_of_deriv_nonneg`,
mirroring `massartJ0Phi_monotoneOn` in `MassartProp136JEq0Core.lean`) then give
`H(ν) ≥ H(ν₀)` for every `ν>0`. Finally `H(ν₀) ≥ 0.01` is checked by rigorous rational brackets:
`√2.6 ∈ (1.6124,1.6125)` (hence `ν₀ ∈ (2.6124,2.6125)`), `2π < 6.2832` (`Real.pi_lt_d4`), and
truncated-Taylor-series log bounds (`massart_log_near_helper`, reused from `MassartBinomial.lean`)
at the relevant rational anchors, combined via `nlinarith`.
-/

import Mathlib
import SteinGate.MassartDudley.MassartLemma2
import SteinGate.MassartDudley.MassartProp136JEq0Core

namespace SteinGate

open Real Set

/-- Dudley's auxiliary function
`H(ν) := (3/2)·log(3/2) − (1/2)·log(2π) + ν/4 + 0.4/ν − (1/2)·log(ν)` (Prop. 1.36, `j=0` case). -/
noncomputable def massartJ0H (nu : ℝ) : ℝ :=
  (3 / 2) * Real.log (3 / 2) - (1 / 2) * Real.log (2 * Real.pi) + nu / 4 + 0.4 / nu
    - (1 / 2) * Real.log nu

theorem massartJ0H_hasDerivAt (nu : ℝ) (hnu : 0 < nu) :
    HasDerivAt massartJ0H (1 / 4 - 0.4 / nu ^ 2 - 1 / (2 * nu)) nu := by
  have hne : nu ≠ 0 := hnu.ne'
  have hconst : HasDerivAt
      (fun _ : ℝ => (3 / 2 : ℝ) * Real.log (3 / 2) - (1 / 2) * Real.log (2 * Real.pi)) (0 : ℝ)
      nu := hasDerivAt_const nu _
  have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4 : ℝ) nu := by
    simpa using (hasDerivAt_id nu).div_const (4 : ℝ)
  have hrecip : HasDerivAt (fun x : ℝ => (0.4 : ℝ) / x) (-(0.4) / nu ^ 2) nu := by
    have h : HasDerivAt (fun x : ℝ => (0.4 : ℝ) * x⁻¹) (0.4 * (-(nu ^ 2)⁻¹)) nu :=
      (hasDerivAt_inv hne).const_mul (0.4 : ℝ)
    have heq : (fun x : ℝ => (0.4 : ℝ) * x⁻¹) = (fun x : ℝ => (0.4 : ℝ) / x) := by
      funext x; rw [div_eq_mul_inv]
    rw [heq] at h
    refine h.congr_deriv ?_
    field_simp
  have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) (1 / (2 * nu)) nu := by
    have h : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) ((1 / 2) * nu⁻¹) nu :=
      (Real.hasDerivAt_log hne).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    field_simp
  have hsum := ((hconst.add hlin).add hrecip).sub hlog
  refine hsum.congr_deriv ?_
  ring

/-- The critical point of `H`: the unique positive root of `H'(ν) = 0`. -/
noncomputable def massartJ0Nu0 : ℝ := 1 + Real.sqrt 2.6

theorem massartJ0Nu0_sq : massartJ0Nu0 ^ 2 - 2 * massartJ0Nu0 - 1.6 = 0 := by
  unfold massartJ0Nu0
  have h : Real.sqrt 2.6 ^ 2 = 2.6 := Real.sq_sqrt (by norm_num)
  linear_combination h

theorem massartJ0Nu0_gt_two : (2 : ℝ) < massartJ0Nu0 := by
  unfold massartJ0Nu0
  have h : (1 : ℝ) < Real.sqrt 2.6 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The quadratic in `H'`'s numerator factors through `ν₀`, using `ν₀² − 2ν₀ − 1.6 = 0`. -/
theorem massartJ0_deriv_num_factor (nu : ℝ) :
    nu ^ 2 - 2 * nu - 1.6 = (nu - massartJ0Nu0) * (nu + massartJ0Nu0 - 2) := by
  linear_combination massartJ0Nu0_sq

theorem massartJ0H_deriv_eq (nu : ℝ) (hne : nu ≠ 0) :
    1 / 4 - 0.4 / nu ^ 2 - 1 / (2 * nu) = (nu ^ 2 - 2 * nu - 1.6) / (4 * nu ^ 2) := by
  field_simp
  ring

theorem massartJ0H_deriv_nonpos_of_le (nu : ℝ) (hnu : 0 < nu) (hle : nu ≤ massartJ0Nu0) :
    1 / 4 - 0.4 / nu ^ 2 - 1 / (2 * nu) ≤ 0 := by
  rw [massartJ0H_deriv_eq nu hnu.ne']
  have hfactor_pos : (0 : ℝ) < nu + massartJ0Nu0 - 2 := by linarith [massartJ0Nu0_gt_two]
  have h1 : nu - massartJ0Nu0 ≤ 0 := by linarith
  have h2 : nu ^ 2 - 2 * nu - 1.6 ≤ 0 := by
    rw [massartJ0_deriv_num_factor]
    exact mul_nonpos_of_nonpos_of_nonneg h1 hfactor_pos.le
  apply div_nonpos_of_nonpos_of_nonneg h2
  positivity

theorem massartJ0H_deriv_nonneg_of_ge (nu : ℝ) (hnu : 0 < nu) (hge : massartJ0Nu0 ≤ nu) :
    (0 : ℝ) ≤ 1 / 4 - 0.4 / nu ^ 2 - 1 / (2 * nu) := by
  rw [massartJ0H_deriv_eq nu hnu.ne']
  have hfactor_pos : (0 : ℝ) < nu + massartJ0Nu0 - 2 := by linarith [massartJ0Nu0_gt_two]
  have h1 : (0 : ℝ) ≤ nu - massartJ0Nu0 := by linarith
  have h2 : (0 : ℝ) ≤ nu ^ 2 - 2 * nu - 1.6 := by
    rw [massartJ0_deriv_num_factor]
    exact mul_nonneg h1 hfactor_pos.le
  apply div_nonneg h2
  positivity

theorem massartJ0H_antitoneOn : AntitoneOn massartJ0H (Set.Ioc (0 : ℝ) massartJ0Nu0) := by
  have hcont : ContinuousOn massartJ0H (Set.Ioc (0 : ℝ) massartJ0Nu0) := by
    intro x hx
    exact (massartJ0H_hasDerivAt x hx.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massartJ0H (Set.Ioo (0 : ℝ) massartJ0Nu0) := by
    intro x hx
    exact (massartJ0H_hasDerivAt x hx.1).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ x ∈ interior (Set.Ioc (0 : ℝ) massartJ0Nu0), deriv massartJ0H x ≤ 0 := by
    rw [interior_Ioc]
    intro x hx
    have hd := massartJ0H_hasDerivAt x hx.1
    rw [hd.deriv]
    exact massartJ0H_deriv_nonpos_of_le x hx.1 hx.2.le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc 0 massartJ0Nu0) hcont
    (by rw [interior_Ioc]; exact hdiff) hderiv_nonpos

theorem massartJ0H_monotoneOn : MonotoneOn massartJ0H (Set.Ici massartJ0Nu0) := by
  have hcont : ContinuousOn massartJ0H (Set.Ici massartJ0Nu0) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by linarith [massartJ0Nu0_gt_two]) hx
    exact (massartJ0H_hasDerivAt x hxpos).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massartJ0H (Set.Ioi massartJ0Nu0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hxpos : 0 < x := lt_trans (by linarith [massartJ0Nu0_gt_two]) hx
    exact (massartJ0H_hasDerivAt x hxpos).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici massartJ0Nu0), 0 ≤ deriv massartJ0H x := by
    rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hxpos : 0 < x := lt_trans (by linarith [massartJ0Nu0_gt_two]) hx
    have hd := massartJ0H_hasDerivAt x hxpos
    rw [hd.deriv]
    exact massartJ0H_deriv_nonneg_of_ge x hxpos hx.le
  exact monotoneOn_of_deriv_nonneg (convex_Ici massartJ0Nu0) hcont
    (by rw [interior_Ici]; exact hdiff) hderiv_nonneg

/-- `ν₀` is the global minimizer of `H` over `(0,∞)`. -/
theorem massartJ0H_ge_at_nu0 (nu : ℝ) (hnu : 0 < nu) :
    massartJ0H massartJ0Nu0 ≤ massartJ0H nu := by
  rcases le_total nu massartJ0Nu0 with h | h
  · have hmemNu : nu ∈ Set.Ioc (0 : ℝ) massartJ0Nu0 := ⟨hnu, h⟩
    have hmemNu0 : massartJ0Nu0 ∈ Set.Ioc (0 : ℝ) massartJ0Nu0 :=
      ⟨by linarith [massartJ0Nu0_gt_two], le_refl _⟩
    exact massartJ0H_antitoneOn hmemNu hmemNu0 h
  · have hmemNu0 : massartJ0Nu0 ∈ Set.Ici massartJ0Nu0 := Set.self_mem_Ici
    have hmemNu : nu ∈ Set.Ici massartJ0Nu0 := h
    exact massartJ0H_monotoneOn hmemNu0 hmemNu h

/-! ## Numeric bound `H(ν₀) ≥ 0.01`

Rigorous rational brackets, following the `massart_log_near_helper` / sqrt-bracketing patterns
of `MassartBinomial.lean`. -/

private theorem massartJ0_log_eight_eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem massartJ0_log15_lo : (0.404458 : ℝ) ≤ Real.log (3 / 2) := by
  have key := massart_log_near_helper 1 (-0.5) 0.404458 0.406412 (by norm_num) (by norm_num) 10
    (by norm_num [Finset.sum_range_succ, Real.log_one])
    (by norm_num [Finset.sum_range_succ, Real.log_one])
  have heq : (1 : ℝ) * (1 - (-0.5)) = 3 / 2 := by norm_num
  rw [heq] at key
  exact key.1

private theorem massartJ0_log2pi_hi : Real.log (6.2832 : ℝ) ≤ (1.837881 : ℝ) := by
  have key := massart_log_near_helper 8 (0.2146) 1.837878 1.837881 (by norm_num) (by norm_num)
    8
    (by norm_num [Finset.sum_range_succ, massartJ0_log_eight_eq]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ, massartJ0_log_eight_eq]; nlinarith [Real.log_two_lt_d9])
  have heq : (8 : ℝ) * (1 - 0.2146) = 6.2832 := by norm_num
  rw [heq] at key
  exact key.2

private theorem massartJ0_lognu0_hi : Real.log (2.6125 : ℝ) ≤ (0.960311 : ℝ) := by
  have key := massart_log_near_helper 2 (-0.30625) 0.960304 0.960311 (by norm_num)
    (by norm_num) 10
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_gt_d9])
    (by norm_num [Finset.sum_range_succ]; nlinarith [Real.log_two_lt_d9])
  have heq : (2 : ℝ) * (1 - (-0.30625)) = 2.6125 := by norm_num
  rw [heq] at key
  exact key.2

theorem massartJ0Nu0_lo : (2.6124 : ℝ) ≤ massartJ0Nu0 := by
  unfold massartJ0Nu0
  have hsqrt : (1.6124 : ℝ) ≤ Real.sqrt 2.6 := by
    rw [show (1.6124 : ℝ) = Real.sqrt (1.6124 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt; norm_num
  linarith

theorem massartJ0Nu0_hi : massartJ0Nu0 ≤ (2.6125 : ℝ) := by
  unfold massartJ0Nu0
  have hsqrt : Real.sqrt 2.6 ≤ (1.6125 : ℝ) := by
    rw [show (1.6125 : ℝ) = Real.sqrt (1.6125 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt; norm_num
  linarith

/-- **The numeric core**: `H(ν₀) ≥ 0.01`, with a large margin (true value `≈ 0.015340`). -/
theorem massartJ0H_nu0_numeric_bound : (0.01 : ℝ) ≤ massartJ0H massartJ0Nu0 := by
  have hlog15 : (0.404458 : ℝ) ≤ Real.log (3 / 2) := massartJ0_log15_lo
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi_hi : (2 : ℝ) * Real.pi < 6.2832 := by linarith
  have hlog2pi_mono : Real.log (2 * Real.pi) ≤ Real.log 6.2832 :=
    Real.log_le_log (by positivity) h2pi_hi.le
  have hlog2pi_hi : Real.log (6.2832 : ℝ) ≤ (1.837881 : ℝ) := massartJ0_log2pi_hi
  have hnu0_lo : (2.6124 : ℝ) ≤ massartJ0Nu0 := massartJ0Nu0_lo
  have hnu0_hi : massartJ0Nu0 ≤ (2.6125 : ℝ) := massartJ0Nu0_hi
  have hnu0_pos : (0 : ℝ) < massartJ0Nu0 := by linarith
  have hlognu0_mono : Real.log massartJ0Nu0 ≤ Real.log (2.6125 : ℝ) :=
    Real.log_le_log hnu0_pos hnu0_hi
  have hlognu0_hi : Real.log (2.6125 : ℝ) ≤ (0.960311 : ℝ) := massartJ0_lognu0_hi
  have hrecip : (0.4 : ℝ) / 2.6125 ≤ 0.4 / massartJ0Nu0 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2.6125) hnu0_pos]
    nlinarith [hnu0_hi]
  unfold massartJ0H
  nlinarith [hlog15, hlog2pi_mono, hlog2pi_hi, hnu0_lo, hnu0_hi, hlognu0_mono, hlognu0_hi, hrecip]

/-- **Main theorem**: Dudley's auxiliary function `H` satisfies `H(ν) ≥ 0.01` for all `ν > 0`
(the deliberately weaker, round substitute for Dudley's own sharp constant `0.01534…`). -/
theorem massartJ0H_ge : ∀ nu : ℝ, 0 < nu → (0.01 : ℝ) ≤ massartJ0H nu := by
  intro nu hnu
  have hge := massartJ0H_ge_at_nu0 nu hnu
  have hmin := massartJ0H_nu0_numeric_bound
  linarith

end SteinGate
