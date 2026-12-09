/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: Claim 2

**Main result.** For `n : ℕ` positive, `ε, s' > 0` with `nε ≥ 2`, `ns' ≥ 1`, and `ε ≤ 3s'`, and
`vₙ(s') := 1/(s'(s'² - 1/(4n²)))`:
```
  (1 + 2ε/(3s'))^{-1/2} ≤ (1 - ε/(3s') + ε²/(6s'²)) · exp(-ε²vₙ(s')/(24n)).
```
This is `massart_claim2` below — the second of three self-contained numeric-calculus "Claims"
Dudley's proof of Proposition 1.36 needs (see `lean/SteinGate/MassartProp136Claim1.lean` for Claim 1
and `lean/SteinGate/MassartProp136Claim3.lean` for Claim 3).

**Where `ε ≤ 3s'` comes from.** Dudley's own statement of Claim 2 gives only `nε ≥ 2` and
`ns' ≥ 1` as hypotheses, deriving `ε ≤ 3s'` separately from Proposition 1.36's ambient context
(`j < n - λ√n`, `s' = 1 - 2ε/3 - j/n`). Stated as a standalone lemma it is not implied by
`nε≥2, ns'≥1` alone, so — matching the self-contained style already used for Claims 1 and 3 —
`ε ≤ 3s'` is added here as an explicit hypothesis (it is exactly what Claim 1 needs to apply at
`x := ε/(3s') ∈ [0,1]`).

**Proof strategy.** Apply `massart_claim1` at `x := ε/(3s')` (valid since `0 ≤ x ≤ 1` from
`ε ≤ 3s'`), giving `(1+2x)^{-1/2} ≤ (1-x+1.5x²)exp(-βx³)`. The base and polynomial factor match
Claim 2's statement exactly after substitution (`1-x+1.5x² = 1-ε/(3s')+ε²/(6s'²)`, verified by
`field_simp`/`ring`). The remaining work is the exponent comparison `βx³ ≥ ε²vₙ(s')/(24n)`, which
reduces (clearing denominators, substituting `X := nε ≥ 2`, `Y := ns' ≥ 1`) to the single
polynomial fact `413·X·(4Y²-1) ≥ 2250·Y²` — an `nlinarith`-provable consequence of `X≥2, Y≥1`
(this is Dudley's own reduction; independently re-verified here both numerically, 2000 random
trials, and symbolically via `sympy`, before any Lean was written).
-/

import SteinGate.MassartDudley.MassartProp136Claim1

namespace SteinGate

/-- **Claim 2** (Massart 1990 / Dudley Prop 1.36's proof). For `n` positive, `ε, s' > 0` with
`nε ≥ 2`, `ns' ≥ 1`, and `ε ≤ 3s'`: `(1+2ε/(3s'))^{-1/2} ≤ (1-ε/(3s')+ε²/(6s'²))·exp(-ε²vₙ(s')/
(24n))`, where `vₙ(s') := 1/(s'(s'²-1/(4n²)))`. -/
theorem massart_claim2 (n : ℕ) (hn : 1 ≤ n) (ε sp : ℝ) (hsp : 0 < sp)
    (hnε : 2 ≤ (n : ℝ) * ε) (hnsp : 1 ≤ (n : ℝ) * sp) (hle : ε ≤ 3 * sp) :
    (1 + 2*ε/(3*sp))^(-(1:ℝ)/2) ≤
      (1 - ε/(3*sp) + ε^2/(6*sp^2))
        * Real.exp (-(ε^2 * (1/(sp*(sp^2 - 1/(4*(n:ℝ)^2)))))/(24*(n:ℝ))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hεpos : 0 < ε := by nlinarith [hnε, hnR]
  set x : ℝ := ε/(3*sp) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef, div_le_one (by positivity)]
    linarith [hle]
  have hclaim1 := massart_claim1 x hx0 hx1
  have hbase_eq : (1:ℝ) + 2*x = 1 + 2*ε/(3*sp) := by rw [hxdef]; ring
  have hpoly_eq : 1 - x + 1.5*x^2 = 1 - ε/(3*sp) + ε^2/(6*sp^2) := by
    rw [hxdef]; field_simp; ring
  have hpoly_nonneg : (0:ℝ) ≤ 1 - x + 1.5*x^2 := by nlinarith [sq_nonneg (x-1/3)]
  have hnspR : (0:ℝ) < 4*(n:ℝ)^2*sp^2 - 1 := by nlinarith [hnsp]
  have heq4n2 : sp^2 - 1/(4*(n:ℝ)^2) = (4*(n:ℝ)^2*sp^2-1)/(4*(n:ℝ)^2) := by
    rw [eq_div_iff (by positivity : (4:ℝ)*(n:ℝ)^2 ≠ 0), sub_mul,
      div_mul_cancel₀ _ (by positivity : (4:ℝ)*(n:ℝ)^2 ≠ 0)]; ring
  have hd1pos : (0:ℝ) < sp^2 - 1/(4*(n:ℝ)^2) := by rw [heq4n2]; positivity
  -- the crux exponent inequality: βx³ ≥ ε²vₙ(s')/(24n)
  have hexp_ineq :
      ε^2 * (1/(sp*(sp^2 - 1/(4*(n:ℝ)^2))))/(24*(n:ℝ)) ≤ 0.826*x^3 := by
    rw [hxdef]
    have hvn : (1:ℝ)/(sp*(sp^2 - 1/(4*(n:ℝ)^2))) = 4*(n:ℝ)^2/(sp*(4*(n:ℝ)^2*sp^2-1)) := by
      rw [div_eq_div_iff (mul_ne_zero hsp.ne' hd1pos.ne') (mul_ne_zero hsp.ne' hnspR.ne')]
      field_simp
    rw [hvn]
    have hterm : ε^2 * (4*(n:ℝ)^2/(sp*(4*(n:ℝ)^2*sp^2-1))) / (24*(n:ℝ))
        = (ε^2 * (4*(n:ℝ)^2)) / (sp*(4*(n:ℝ)^2*sp^2-1) * (24*(n:ℝ))) := by
      rw [mul_div_assoc', div_div]
    rw [hterm, div_pow, show (0.826:ℝ)*(ε^3/(3*sp)^3) = (0.826*ε^3)/(3*sp)^3 from by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hX : (2:ℝ) ≤ (n:ℝ)*ε := hnε
    have hY : (1:ℝ) ≤ (n:ℝ)*sp := hnsp
    have hkey : 413*((n:ℝ)*ε)*(4*((n:ℝ)*sp)^2-1) ≥ 2250*((n:ℝ)*sp)^2 := by
      nlinarith [sq_nonneg ((n:ℝ)*sp - 1), sq_nonneg ((n:ℝ)*ε - 2),
        mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
        mul_nonneg (sub_nonneg.mpr hX) (sq_nonneg ((n:ℝ)*sp-1)),
        mul_nonneg (sub_nonneg.mpr hY) (sq_nonneg ((n:ℝ)*sp-1))]
    have hscaled := mul_le_mul_of_nonneg_right hkey (show (0:ℝ) ≤ ε^2*sp from by positivity)
    nlinarith [hscaled, mul_pos hnR hεpos, mul_pos hnR hsp]
  have hexp_mono : Real.exp (-0.826*x^3)
      ≤ Real.exp (-(ε^2 * (1/(sp*(sp^2 - 1/(4*(n:ℝ)^2)))))/(24*(n:ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hexp_ineq]
  calc (1 + 2*ε/(3*sp))^(-(1:ℝ)/2) = (1+2*x)^(-(1:ℝ)/2) := by rw [hbase_eq]
    _ ≤ (1 - x + 1.5*x^2) * Real.exp (-0.826*x^3) := hclaim1
    _ ≤ (1 - x + 1.5*x^2)
          * Real.exp (-(ε^2 * (1/(sp*(sp^2 - 1/(4*(n:ℝ)^2)))))/(24*(n:ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_mono hpoly_nonneg
    _ = (1 - ε/(3*sp) + ε^2/(6*sp^2))
          * Real.exp (-(ε^2 * (1/(sp*(sp^2 - 1/(4*(n:ℝ)^2)))))/(24*(n:ℝ))) := by rw [hpoly_eq]

end SteinGate
