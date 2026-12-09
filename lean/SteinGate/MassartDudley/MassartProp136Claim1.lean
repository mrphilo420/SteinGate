/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: Claim 1

**Main result.** For `x ∈ [0,1]` and `β := 0.826`:
```
  (1+2x)^{-1/2} ≤ (1 - x + 1.5x²)·exp(-βx³).
```
This is `massart_claim1` below — the first of three self-contained numeric-calculus "Claims"
Dudley's proof of Proposition 1.36 needs (the Stirling-refined comparison feeding Massart's
Theorem 1, the sharp DKW sup-norm constant). Proposition 1.36 itself is a much larger multi-part
assembly (Stirling's formula with error bounds, all three Claims, a case split on `j=0` vs
`j≥1`) not attempted here; this file closes only the first, genuinely atomic sub-lemma.

**Proof strategy** (mirroring Massart's own argument). Let `ρ(y) := 1 + (135/32)y - exp(2βy)`.
1. `ρ` is concave on `[0,1]`: `ρ'' = -4β²exp(2βy) < 0` everywhere
   (`concaveOn_of_deriv2_nonpos`).
2. `ρ(0) = 0` exactly, and `ρ(1) ≥ 0` via a numeric bound on `exp(1.652)` (a 6-term Taylor
   expansion via `Real.exp_bound`, giving `exp(1.652) ≤ 2087/400`, comfortably inside the true
   value `≈ 5.2175` vs the needed bound `< 5.21875`).
3. Concavity + the two endpoint values give `ρ(y) ≥ y·ρ(1) ≥ 0` for `y ∈ [0,1]`.
4. Instantiate at `y = x³` (valid since `x³ ∈ [0,1]` for `x ∈ [0,1]`): `exp(2βx³) ≤ 1+(135/32)x³`.
5. A **pure polynomial identity** (verified via `ring`, cross-checked with `sympy` first):
   `(1-x+1.5x²)²(1+2x) = 1 + (135/32)x³ + (1/32)x³(5-12x)²`, with the extra term manifestly
   nonnegative for `x ≥ 0`. Combining with step 4 gives `exp(2βx³) ≤ (1-x+1.5x²)²(1+2x)`.
6. Take square roots (both sides nonnegative, `1-x+1.5x² > 0` throughout since its discriminant
   is negative) and rearrange to the stated form.
-/

import Mathlib

namespace SteinGate

open Set

/-- `ρ(y) := 1 + (135/32)y - exp(2βy)` with `β := 0.826`, the auxiliary function whose
concavity on `[0,1]` drives Claim 1. -/
noncomputable def massartClaim1Rho (y : ℝ) : ℝ := 1 + (135/32)*y - Real.exp (2*0.826*y)

theorem massartClaim1Rho_hasDerivAt (y : ℝ) :
    HasDerivAt massartClaim1Rho (135/32 - 2*0.826*Real.exp (2*0.826*y)) y := by
  have h1 : HasDerivAt (fun y => (2*0.826:ℝ)*y) (2*0.826:ℝ) y := by
    simpa using (hasDerivAt_id y).const_mul (2*0.826:ℝ)
  have h2 : HasDerivAt (fun y => Real.exp (2*0.826*y)) (Real.exp (2*0.826*y) * (2*0.826)) y :=
    (Real.hasDerivAt_exp (2*0.826*y)).comp y h1
  have h3 : HasDerivAt (fun y => (1:ℝ) + (135/32)*y) (135/32:ℝ) y := by
    simpa using (hasDerivAt_id y).const_mul (135/32:ℝ) |>.const_add 1
  have hval : (135/32 - Real.exp (2*0.826*y) * (2*0.826))
      = (135/32 - 2*0.826*Real.exp (2*0.826*y)) := by ring
  rw [← hval]
  exact h3.sub h2

theorem massartClaim1Rho_deriv (y : ℝ) :
    deriv massartClaim1Rho y = 135/32 - 2*0.826*Real.exp (2*0.826*y) :=
  (massartClaim1Rho_hasDerivAt y).deriv

theorem massartClaim1Rho_deriv_hasDerivAt (y : ℝ) :
    HasDerivAt (deriv massartClaim1Rho) (-4*0.826^2*Real.exp (2*0.826*y)) y := by
  have heq : deriv massartClaim1Rho = fun y => 135/32 - 2*0.826*Real.exp (2*0.826*y) := by
    funext y; exact massartClaim1Rho_deriv y
  rw [heq]
  have h1 : HasDerivAt (fun y => (2*0.826:ℝ)*y) (2*0.826:ℝ) y := by
    simpa using (hasDerivAt_id y).const_mul (2*0.826:ℝ)
  have h2 : HasDerivAt (fun y => Real.exp (2*0.826*y)) (Real.exp (2*0.826*y) * (2*0.826)) y :=
    (Real.hasDerivAt_exp (2*0.826*y)).comp y h1
  have h3 := (h2.const_mul (2*0.826:ℝ)).const_sub (135/32:ℝ)
  refine h3.congr_deriv ?_
  ring

theorem massartClaim1Rho_deriv2 (y : ℝ) :
    deriv (deriv massartClaim1Rho) y = -4*0.826^2*Real.exp (2*0.826*y) :=
  (massartClaim1Rho_deriv_hasDerivAt y).deriv

theorem massartClaim1Rho_continuous : Continuous massartClaim1Rho := by
  unfold massartClaim1Rho
  fun_prop

/-- **`ρ` is concave on `[0,1]`.** Since `ρ'' = -4β²exp(2βy) < 0` everywhere. -/
theorem massartClaim1Rho_concaveOn : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) massartClaim1Rho := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1) massartClaim1Rho_continuous.continuousOn
  · intro y _
    exact (massartClaim1Rho_hasDerivAt y).differentiableAt.differentiableWithinAt
  · intro y _
    have heq : deriv massartClaim1Rho = fun y => 135/32 - 2*0.826*Real.exp (2*0.826*y) := by
      funext y; exact massartClaim1Rho_deriv y
    rw [heq]
    have h1 : HasDerivAt (fun y => (2*0.826:ℝ)*y) (2*0.826:ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (2*0.826:ℝ)
    have h2 : HasDerivAt (fun y => Real.exp (2*0.826*y)) (Real.exp (2*0.826*y) * (2*0.826)) y :=
      (Real.hasDerivAt_exp (2*0.826*y)).comp y h1
    exact (h2.const_mul (2*0.826:ℝ)).const_sub (135/32:ℝ) |>.differentiableAt.differentiableWithinAt
  · intro y _
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      massartClaim1Rho_deriv2]
    have : (0:ℝ) < Real.exp (2*0.826*y) := Real.exp_pos _
    nlinarith

theorem massartClaim1Rho_zero : massartClaim1Rho 0 = 0 := by unfold massartClaim1Rho; simp

/-- **Numeric bound on `exp(1.652)`**, via a 6-term Taylor expansion with `Real.exp_bound`'s
explicit remainder estimate — exact rational arithmetic throughout, so `norm_num`/`linarith`
close every step without floating point. -/
theorem massartClaim1_exp_1_652_bound : Real.exp (2*0.826) ≤ 2087/400 := by
  have hx : |(0.826:ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 6) (by norm_num)
  have habs : Real.exp (0.826:ℝ) - ∑ i ∈ Finset.range 6, (0.826:ℝ)^i / i.factorial
      ≤ |Real.exp (0.826:ℝ) - ∑ i ∈ Finset.range 6, (0.826:ℝ)^i / i.factorial| :=
    le_abs_self _
  have hsum : ∑ i ∈ Finset.range 6, (0.826:ℝ)^i / i.factorial
      = 8563742677095793/3750000000000000 := by
    norm_num [Finset.sum_range_succ]
  have herr : |(0.826:ℝ)|^6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * (6:ℕ)))
      = 34737483216310063/67500000000000000000 := by
    norm_num
  have hexp_le : Real.exp (0.826:ℝ) ≤ 154182105670940584063/67500000000000000000 := by
    rw [hsum] at hb habs
    rw [herr] at hb
    linarith [hb, habs]
  have hexp_nonneg : (0:ℝ) ≤ Real.exp (0.826:ℝ) := (Real.exp_pos _).le
  have hsq : Real.exp (0.826:ℝ) * Real.exp (0.826:ℝ) ≤
      (154182105670940584063/67500000000000000000)
        * (154182105670940584063/67500000000000000000) := by
    apply mul_le_mul hexp_le hexp_le hexp_nonneg (by norm_num)
  rw [show (2*0.826:ℝ) = 0.826 + 0.826 from by ring, Real.exp_add]
  refine hsq.trans ?_
  norm_num

theorem massartClaim1Rho_one_nonneg : 0 ≤ massartClaim1Rho 1 := by
  unfold massartClaim1Rho
  have h := massartClaim1_exp_1_652_bound
  have heq : (2:ℝ)*0.826*1 = 2*0.826 := by ring
  rw [heq]
  linarith

/-- **`ρ ≥ 0` on `[0,1]`**, via concavity + `ρ(0)=0` + `ρ(1)≥0`: a concave function with
`ρ(0)=0` satisfies `ρ(y) ≥ y·ρ(1) ≥ 0` for `y ∈ [0,1]`. -/
theorem massartClaim1Rho_nonneg_on_Icc : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ massartClaim1Rho y := by
  intro y hy
  have hconcave := massartClaim1Rho_concaveOn
  obtain ⟨hy0, hy1⟩ := hy
  rcases eq_or_lt_of_le hy0 with h0 | h0
  · rw [← h0, massartClaim1Rho_zero]
  rcases eq_or_lt_of_le hy1 with h1 | h1
  · rw [h1]; exact massartClaim1Rho_one_nonneg
  have ha : (0:ℝ) ≤ 1 - y := by linarith
  have hb : (0:ℝ) ≤ y := hy0
  have hab : (1 - y) + y = 1 := by ring
  have hcomb := hconcave.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomb
  rw [massartClaim1Rho_zero] at hcomb
  nlinarith [hcomb, massartClaim1Rho_one_nonneg, mul_nonneg hy0 massartClaim1Rho_one_nonneg]

/-- **Claim 1** (Massart 1990 / Dudley Prop 1.36's proof). For `x ∈ [0,1]`,
`(1+2x)^{-1/2} ≤ (1 - x + 1.5x²)·exp(-βx³)` with `β := 0.826`. -/
theorem massart_claim1 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + 2*x)^(-(1:ℝ)/2) ≤ (1 - x + 1.5*x^2) * Real.exp (-0.826*x^3) := by
  have hx3mem : x^3 ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · calc x^3 ≤ 1^3 := by gcongr
        _ = 1 := by norm_num
  have hrho := massartClaim1Rho_nonneg_on_Icc (x^3) hx3mem
  unfold massartClaim1Rho at hrho
  have hexp_le : Real.exp (2*0.826*x^3) ≤ 1 + (135/32)*x^3 := by linarith
  have hpoly_pos : (0:ℝ) < 1 - x + 1.5*x^2 := by nlinarith [sq_nonneg (x - 1/3)]
  have hextra_nonneg : (0:ℝ) ≤ (1/32)*x^3*(5-12*x)^2 := by positivity
  have hident : (1 - x + 1.5*x^2)^2 * (1+2*x)
      = 1 + (135/32)*x^3 + (1/32)*x^3*(5-12*x)^2 := by ring
  have hstep : Real.exp (2*0.826*x^3) ≤ (1 - x + 1.5*x^2)^2 * (1+2*x) := by
    rw [hident]; linarith
  have h1x2_nonneg : (0:ℝ) ≤ 1 + 2*x := by linarith
  have hsqrt_step : Real.exp (0.826*x^3) ≤ (1 - x + 1.5*x^2) * Real.sqrt (1+2*x) := by
    have hlhs_nonneg : (0:ℝ) ≤ Real.exp (0.826*x^3) := (Real.exp_pos _).le
    have hrhs_nonneg : (0:ℝ) ≤ (1 - x + 1.5*x^2) * Real.sqrt (1+2*x) :=
      mul_nonneg hpoly_pos.le (Real.sqrt_nonneg _)
    have hsq : Real.exp (0.826*x^3) ^ 2 ≤ ((1 - x + 1.5*x^2) * Real.sqrt (1+2*x))^2 := by
      rw [mul_pow, Real.sq_sqrt h1x2_nonneg, ← Real.exp_nat_mul]
      push_cast
      rw [show (2:ℝ)*(0.826*x^3) = 2*0.826*x^3 from by ring]
      exact hstep
    nlinarith [sq_nonneg (Real.exp (0.826*x^3) - (1 - x + 1.5*x^2) * Real.sqrt (1+2*x)),
      hlhs_nonneg, hrhs_nonneg, hsq]
  have hexp_pos : (0:ℝ) < Real.exp (0.826*x^3) := Real.exp_pos _
  have hsqrt_pos : (0:ℝ) < Real.sqrt (1+2*x) := Real.sqrt_pos.mpr (by linarith)
  have hfinal : (Real.sqrt (1+2*x))⁻¹ ≤ (1 - x + 1.5*x^2) * (Real.exp (0.826*x^3))⁻¹ := by
    have hstep2 : (1:ℝ)/(Real.sqrt (1+2*x)) ≤ (1 - x + 1.5*x^2)/(Real.exp (0.826*x^3)) := by
      rw [div_le_div_iff₀ hsqrt_pos hexp_pos]
      nlinarith [hsqrt_step]
    rw [one_div] at hstep2
    rwa [div_eq_mul_inv] at hstep2
  calc (1 + 2*x)^(-(1:ℝ)/2) = (Real.sqrt (1+2*x))⁻¹ := by
        rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) from by ring, Real.rpow_neg h1x2_nonneg,
          ← Real.sqrt_eq_rpow]
    _ ≤ (1 - x + 1.5*x^2) * (Real.exp (0.826*x^3))⁻¹ := hfinal
    _ = (1 - x + 1.5*x^2) * Real.exp (-0.826*x^3) := by
        rw [show (-0.826*x^3:ℝ) = -(0.826*x^3) from by ring, Real.exp_neg]

end SteinGate
