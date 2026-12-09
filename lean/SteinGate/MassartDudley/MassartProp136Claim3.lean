/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: Claim 3

**Main result.** For `n : ℕ` positive, `ε > 0`, `s > 0` with `1/n ≤ ε ≤ 3s/2`, and
`vₙ(s) := 1/(s·(s² - 1/(4n²)))`:
```
  (1 + 12n(s - 2ε/3))⁻¹ ≥ 1/(12ns) + ε²·vₙ(s)/(24n).
```
This is `massart_claim3` below — the third of three self-contained numeric-calculus "Claims"
Dudley's proof of Proposition 1.36 needs (see `lean/SteinGate/MassartProp136Claim1.lean` for Claim 1
and this file's context). Claim 2 and the final Proposition 1.36 assembly are not attempted
here.

**Verification discipline.** This proof was independently re-derived from scratch twice
(cross-checked against Dudley's own proof sketch, which turned out to have no sign or
coefficient errors — a genuine discrepancy would have shown up as two independent derivations
disagreeing) before any Lean was written, then every polynomial identity was symbolically
verified with `sympy` before formalizing, following this project's standing discipline of
numerical/symbolic pre-verification.

**Proof strategy.** Substituting `x := nε ≥ 1` and `t := ns` makes `n` cancel completely from
the cleared-denominator form of the inequality — a genuine simplification over Dudley's own
`n`-explicit derivation. Writing `y := x - 1 ≥ 0` and `m := 3t - 2x ≥ 0` (both nonnegative from
the hypotheses `ε ≥ 1/n` and `ε ≤ 3s/2`), the entire inequality reduces to a single **exact
polynomial identity** with an immediate sum-of-nonnegative-terms proof:
```
  9·D = (32y+28)m² + (56y²+96y+40)m + (128y³+350y²+244y+31) ≥ 31 > 0
```
where `D := Q - P·A` is the cross-multiplied difference of the original inequality's two sides
(`A := 1+12ns-8nε`, `Q := 12ns(4n²s²-1)`, `P := 4n²s²-1+2n²ε²`). Every coefficient in the
certificate is a positive integer, so the bound is immediate given `y, m ≥ 0` — no case split,
no calculus, no `s`-monotonicity argument (unlike Dudley's own proof, which uses a derivative
argument to reduce to `s = 2ε/3` before hitting an equivalent cubic). The identity itself
(`massart_claim3_core`'s content) was verified by `sympy` expansion before transcription.
-/

import Mathlib

namespace SteinGate

open Set

/-- **The single-variable core.** For `y, m ≥ 0`, the cubic-in-`y` plus quadratic-in-`m`
combination arising from Claim 3's cleared-denominator form is bounded below by its value at
`y = m = 0`, namely `31`. Every coefficient is a positive integer, so this is an immediate
sum-of-nonnegative-terms fact. -/
theorem massart_claim3_core (y m : ℝ) (hy0 : 0 ≤ y) (hm0 : 0 ≤ m) :
    31 ≤ (32*y+28)*m^2 + (56*y^2+96*y+40)*m + (128*y^3+350*y^2+244*y+31) := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 32*y+28) (sq_nonneg m),
    mul_nonneg (by nlinarith [sq_nonneg y] : (0:ℝ) ≤ 56*y^2+96*y+40) hm0,
    mul_nonneg (mul_nonneg hy0 hy0) hy0, sq_nonneg y, hy0, hm0]

/-- **Claim 3** (Massart 1990 / Dudley Prop 1.36's proof). For `n` positive, `ε > 0`, `s > 0`
with `1/n ≤ ε ≤ 3s/2`, and `vₙ(s) := 1/(s(s² - 1/(4n²)))`:
`(1+12n(s-2ε/3))⁻¹ ≥ 1/(12ns) + ε²vₙ(s)/(24n)`. -/
theorem massart_claim3 (n : ℕ) (hn : 1 ≤ n) (ε s : ℝ) (_hε : 0 < ε) (hs : 0 < s)
    (h1 : 1 / (n : ℝ) ≤ ε) (h2 : ε ≤ 3 * s / 2) :
    1/(1 + 12*(n:ℝ)*(s - 2*ε/3)) ≥ 1/(12*(n:ℝ)*s)
      + ε^2 * (1/(s*(s^2 - 1/(4*(n:ℝ)^2)))) / (24*(n:ℝ)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set y : ℝ := n*ε - 1 with hydef
  set m : ℝ := 3*n*s - 2*n*ε with hmdef
  have hy0 : 0 ≤ y := by
    rw [hydef]
    have hdiv := (div_le_iff₀ hnR).mp h1
    linarith
  have hm0 : 0 ≤ m := by
    rw [hmdef]
    nlinarith [h2, hnR]
  set A : ℝ := 1 + 12*(n:ℝ)*s - 8*(n:ℝ)*ε with hAdef
  set Q : ℝ := 12*(n:ℝ)*s*(4*(n:ℝ)^2*s^2 - 1) with hQdef
  set P : ℝ := 4*(n:ℝ)^2*s^2 - 1 + 2*(n:ℝ)^2*ε^2 with hPdef
  have hA_eq : A = 1 + 4*m := by rw [hAdef, hmdef]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; linarith
  have ht23 : (2:ℝ)/3 ≤ (n:ℝ)*s := by nlinarith [hy0, hm0]
  have hQ_pos : 0 < Q := by
    rw [hQdef]
    have hs2pos : (0:ℝ) < 4*(n:ℝ)^2*s^2 - 1 := by nlinarith [ht23]
    have hnspos : (0:ℝ) < (n:ℝ)*s := by positivity
    nlinarith [mul_pos hnspos hs2pos]
  have hD : 0 ≤ Q - P*A := by
    have hcert : 31 ≤ (32*y+28)*m^2 + (56*y^2+96*y+40)*m + (128*y^3+350*y^2+244*y+31) :=
      massart_claim3_core y m hy0 hm0
    have hident : 9*(Q - P*A) =
        (32*y+28)*m^2 + (56*y^2+96*y+40)*m + (128*y^3+350*y^2+244*y+31) := by
      rw [hQdef, hPdef, hAdef, hydef, hmdef]; ring
    nlinarith [hcert, hident]
  have hstep : P/Q ≤ 1/A := by
    rw [div_le_div_iff₀ hQ_pos hA_pos]
    linarith [hD]
  have hnne : (n:ℝ) ≠ 0 := ne_of_gt hnR
  have hsne : s ≠ 0 := ne_of_gt hs
  have h4n2s2 : (0:ℝ) < 4*(n:ℝ)^2*s^2 - 1 := by nlinarith [ht23]
  have h4n2s2ne : 4*(n:ℝ)^2*s^2 - 1 ≠ 0 := h4n2s2.ne'
  have hn2ne : (4:ℝ)*(n:ℝ)^2 ≠ 0 := by positivity
  have hd1ne : s*(s^2 - 1/(4*(n:ℝ)^2)) ≠ 0 := by
    have hd1pos : (0:ℝ) < s^2 - 1/(4*(n:ℝ)^2) := by
      have heq2 : s^2 - 1/(4*(n:ℝ)^2) = (4*(n:ℝ)^2*s^2-1)/(4*(n:ℝ)^2) := by
        rw [eq_div_iff hn2ne, sub_mul, div_mul_cancel₀ _ hn2ne]; ring
      rw [heq2]; positivity
    exact mul_ne_zero hsne hd1pos.ne'
  have hd2ne : s*(4*(n:ℝ)^2*s^2-1) ≠ 0 := mul_ne_zero hsne h4n2s2ne
  have hvn : (1:ℝ)/(s*(s^2 - 1/(4*(n:ℝ)^2))) = 4*(n:ℝ)^2/(s*(4*(n:ℝ)^2*s^2-1)) := by
    rw [div_eq_div_iff hd1ne hd2ne]
    field_simp
  have hRHS_eq : 1/(12*(n:ℝ)*s) + ε^2 * (1/(s*(s^2 - 1/(4*(n:ℝ)^2)))) / (24*(n:ℝ)) = P/Q := by
    rw [hvn, hPdef, hQdef]
    have hterm2 : ε^2 * (4*(n:ℝ)^2/(s*(4*(n:ℝ)^2*s^2-1))) / (24*(n:ℝ))
        = (ε^2 * (4*(n:ℝ)^2)) / (s*(4*(n:ℝ)^2*s^2-1) * (24*(n:ℝ))) := by
      rw [mul_div_assoc', div_div]
    rw [hterm2, div_add_div _ _ (by positivity : (12:ℝ)*(n:ℝ)*s ≠ 0)
      (by positivity : s*(4*(n:ℝ)^2*s^2-1)*(24*(n:ℝ)) ≠ 0)]
    rw [div_eq_div_iff (by positivity)
      (by positivity : (12:ℝ)*(n:ℝ)*s*(4*(n:ℝ)^2*s^2-1) ≠ 0)]
    ring
  have hLHS_eq : 1/(1 + 12*(n:ℝ)*(s - 2*ε/3)) = 1/A := by
    rw [hAdef]; ring_nf
  rw [hRHS_eq, hLHS_eq]
  exact hstep

end SteinGate
