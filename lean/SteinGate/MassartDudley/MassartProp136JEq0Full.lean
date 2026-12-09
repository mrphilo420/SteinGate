/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the `j = 0` case, fully chained end-to-end

**What this file does.** `massart_prop136_jeq0_full` below closes the full `j = 0` chain of
Dudley's Proposition 1.36, **no unproved hypothesis about `p_{λ,n}(0)` at all**. The chain is:

1. `p_{λ,n}(0) := (1-ε)^n` (Smirnov's formula, eq. 1.104, evaluated at `j = 0`).
2. `(1-ε)^n ≤ exp(-nε²/(2ss') - nε/4)` via `massart_j0_core'`.
3. **The H-bridge** (NEW in this file): the chain
   `exp(-nε²/(2ss') - nε/4) ≤ (1/n)·(1+2ε/(3s'))^{-1/2}·exp(0.4/(ns) - ε²v_n(s)/(24n))·f_λ(s)`.
4. `massart_claim2` (Claim 2) finishes the (1.113) target.

**H-bridge reduction.** After substituting
`f_λ(s) := (ε√n/√(2π))·s^{-3/2}·(1-s)^{-1/2}·exp(-nε²/(2ss'))`
and using the key identity `(1+2ε/(3s'))·s' = 1` (at `s=2ε/3, s'=1-s`):
- The `(1+2ε/(3s'))^{-1/2}` factor cancels `(1-s)^{-1/2}` in `f_λ(s)`.
- The `exp(-nε²/(2ss'))` factor in `f_λ(s)` cancels with the same factor in the LHS.
- The H-bridge becomes `exp(-nε/4) ≤ (ε/√(2πn))·s^{-3/2}·exp(0.4/(ns) - ε²v_n(s)/(24n))`.
- Taking `Real.log` of both sides (both positive) and substituting `X := nε ≥ 2` and
  `0.4/(ns) = 0.6/X`, `ε²v_n(s)/(24n) = 9X/(4(16X²-9))`, the inequality becomes
  `F(X) := X/4 - (1/2)·log(X) + 0.6/X - 9X/(4(16X²-9)) + C ≥ 0` where
  `C = (3/2)·log(3/2) - (1/2)·log(2π)`.

**Key decomposition (proved below as `hbridge_F_minus_H`):**
`F(X) = massartJ0H X + (19X²-36) / (20·X·(16X²-9))`.

For `X ≥ 2`: `massartJ0H X ≥ 0.01` (from `massartJ0H_ge`) and
`(19X²-36)/(20X(16X²-9)) ≥ 0` (since `19X²-36 ≥ 40 > 0` and `20X(16X²-9) > 0`),
so `F(X) ≥ 0.01 > 0`.

**`field_simp` discipline.** The proof uses `set` to name denominators and `div_add_div`
for fraction arithmetic — not blanket `field_simp` on compound fractions, which this
project has documented as unreliable for multi-term sums with compound denominators.
-/

import SteinGate.MassartDudley.MassartProp136JEq0Core
import SteinGate.MassartDudley.MassartProp136JEq0Hmin
import SteinGate.MassartDudley.MassartProp136Claim2
import SteinGate.MassartDudley.MassartProp136Eq1116  -- for `massartFLambda`

namespace SteinGate

open Real

/-- **`p_{λ,n}(0)`, Dudley eq. (1.104) / Proposition 1.35 (Smirnov) at `j = 0`**: the
`j ≥ 1` closed form `(nε)·(j+nε)^{j-1}·(n-j-nε)^{n-j}·n^{-n}·C(n,j)` degenerates at
`j = 0` (the `(j-1) = (0-1) : ℕ` exponent is a meaningless `0` in ℕ-arithmetic), so
`p_{λ,n}(0) := (1-ε)^n` is taken as a SEPARATE definition matching Dudley's own
evaluation of eq. (1.104) at `j = 0`. -/
noncomputable def massartPLambdaN0 (n : ℕ) (ε : ℝ) : ℝ := (1 - ε) ^ n

/-! ## The H-bridge: the algebraic core

`F(X) := X/4 - (1/2)·log X + 0.6/X - 9X/(4(16X²-9)) + C` with
`C = (3/2)·log(3/2) - (1/2)·log(2π)`.

**The key identity**: `F(X) = massartJ0H X + (19·X² - 36) / (20·X·(16·X² - 9))`.

For `X ≥ 2`, `massartJ0H X ≥ 0.01` and the rational part is nonneg. -/

/-- `Real.log(2*pi) = Real.log 2 + Real.log pi`. -/
private theorem log_2pi_eq :
    Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
  Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero

/-- **`F(X) - massartJ0H X = (19·X^2 - 36) / (20·X·(16·X^2 - 9))`**, the algebraic core
of the H-bridge. Proved by direct computation. The hypothesis `hX16X2_9_ne` rules out
`X = 3/4` (the only positive root of `16X² - 9 = 0`), which is the unique bad point for
the rational form on the RHS. -/
theorem hbridge_F_minus_H (X : ℝ) (hX : 0 < X) (hX16X2_9_ne : 16 * X ^ 2 - 9 ≠ 0) :
    X / 4 - (1 : ℝ) / 2 * Real.log X + (3 : ℝ) / 5 / X
        - 9 * X / (4 * (16 * X ^ 2 - 9))
        + (3 : ℝ) / 2 * Real.log (3 / 2)
        - (1 : ℝ) / 2 * Real.log 2 - (1 : ℝ) / 2 * Real.log Real.pi
      - massartJ0H X
      = (19 * X ^ 2 - 36) / (20 * X * (16 * X ^ 2 - 9)) := by
  -- Unfold massartJ0H:
  --   massartJ0H X = (3/2) log(3/2) - (1/2) log(2π) + X/4 + 0.4/X - (1/2) log X
  --                = (3/2) log(3/2) - (1/2) log 2 - (1/2) log π + X/4 + 0.4/X - (1/2) log X
  -- F(X) - massartJ0H X:
  --   = [X/4 - X/4] + [-(1/2)log X + (1/2)log X] + [0.6/X - 0.4/X]
  --     - 9X/(4(16X²-9)) + [(3/2)log(3/2) - (3/2)log(3/2)]
  --     + [-(1/2)log 2 + (1/2)log 2] + [-(1/2)log π + (1/2)log π]
  --   = 0.2/X - 9X/(4(16X²-9))
  -- After log_2pi_eq, all log terms cancel. Use ring_nf, then field_simp + ring.
  -- The compound-fraction `field_simp` gotcha: rewrite each fraction to use the common
  -- denominator 20X(16X²-9) explicitly, then `field_simp` cancels it.
  --   0.2/X = 4(16X²-9) / (20X(16X²-9))
  --   9X/(4(16X²-9)) = 45X² / (20X(16X²-9))
  --   (19X²-36)/(20X(16X²-9)) = (19X²-36) / (20X(16X²-9))   [unchanged]
  -- After these rewrites, both sides have the same denominator. The LHS numerator is
  -- 4(16X²-9) - 45X² = 19X² - 36, which equals the RHS numerator.
  -- Use the `set` discipline from the project memory: name the common denominator.
  unfold massartJ0H
  rw [log_2pi_eq]
  ring_nf
  -- The goal is now:  X⁻¹ * (1/5) - X * (-36 + X²*64)⁻¹ * 9
  --                  = X² * (-(X*180) + X³*320)⁻¹ * 19 - (-(X*180) + X³*320)⁻¹ * 36
  -- Convert the RHS to its final form `19X²/D - 36/D` by computing each side independently.
  have hXne : X ≠ 0 := hX.ne'
  set D : ℝ := 20 * X * (16 * X ^ 2 - 9) with hD
  have hD_ne : D ≠ 0 := by positivity
  -- Show each `⁻¹`-form equals the corresponding `1/·` form (using `inv_eq_one_div`).
  have hX_inv : (X⁻¹ : ℝ) = 1 / X := inv_eq_one_div X
  have hinner_inv : ((-36 + X ^ 2 * 64 : ℝ)⁻¹) = 1 / (-36 + X ^ 2 * 64) :=
    inv_eq_one_div (-36 + X ^ 2 * 64)
  have hDen_inv : ((-(X * 180) + X ^ 3 * 320 : ℝ)⁻¹) = 1 / (-(X * 180) + X ^ 3 * 320) :=
    inv_eq_one_div (-(X * 180) + X ^ 3 * 320)
  -- Substitute and clear denominators
  rw [hX_inv, hinner_inv, hDen_inv]
  -- Now goal: 1/5 * 1/X - X * 9 / (-36 + X²*64)
  --         = X² * 19 / (-(X*180) + X³*320) - 36 / (-(X*180) + X³*320)
  -- Apply polynomial identities to denominators:
  have hkey1 : (-36 + X ^ 2 * 64 : ℝ) = 4 * (16 * X ^ 2 - 9) := by ring
  have hkey2 : (-(X * 180) + X ^ 3 * 320 : ℝ) = 20 * X * (16 * X ^ 2 - 9) := by ring
  rw [hkey1, hkey2]
  -- The goal is now:  1/5 * 1/X - X * 9 / (4 * (16X²-9))
  --                  = X² * 19 / (20 X (16X²-9)) - 36 / (20 X (16X²-9))
  -- The goal is now:
  --   (-(X²*9*5/(X²*16-9)) + 4) * 20 = 4*5*(X²*19-36)/(X²*16-9)
  -- Both sides are equal to a fraction over (X²*16-9). Convert the LHS:
  --   LHS = (-X²*45/D + 4) * 20  (where D = X²*16-9)
  --       = -X²*900/D + 80  (after add_mul + integer simplification)
  --       = (-X²*900 + 80D) / D  (combining over D)
  --       = (-X²*900 + 80(X²*16-9)) / D
  -- The RHS is 4*5*(X²*19-36) / D = 20(19X²-36) / D = (380X²-720)/D
  field_simp [hXne, hX16X2_9_ne, hD_ne]
  -- Goal: (-(X²*9*5/(X²*16-9)) + 4) * 20 = 4*5*(X²*19-36)/(X²*16-9)
  -- The LHS is * 20 of a sum. Move the * 20 inside (i.e., distribute it):
  rw [add_mul]  -- (a + b) * 20 = a*20 + b*20
  ring_nf
  -- Now: 80 - X² * (-9+X²*16)⁻¹ * 900 = X² * (-9+X²*16)⁻¹ * 380 - (-9+X²*16)⁻¹ * 720
  -- Convert each `⁻¹` form to `1/...` form so the rest of the tactic script
  -- (which uses div_sub_div_same, div_eq_div_iff) can find the denominators.
  have hinv : ((-9 + X ^ 2 * 16 : ℝ)⁻¹) = 1 / (-9 + X ^ 2 * 16) := inv_eq_one_div _
  rw [hinv]
  -- Now: 80 - X² * (1/(-9+X²*16)) * 900 = X² * (1/(-9+X²*16)) * 380 - (1/(-9+X²*16)) * 720
  -- Combine over (X²*16-9) by converting 80 → 80*(X²*16-9)/(X²*16-9):
  have hD' : (X ^ 2 * 16 - 9 : ℝ) ≠ 0 := by
    have h : (16 : ℝ) * X ^ 2 - 9 = X ^ 2 * 16 - 9 := by ring
    rw [← h]; exact hX16X2_9_ne
  rw [show (-9 + X ^ 2 * 16 : ℝ) = X ^ 2 * 16 - 9 from by ring]
  rw [show (80 : ℝ) = 80 * (X ^ 2 * 16 - 9) / (X ^ 2 * 16 - 9) from by field_simp [hD']]
  rw [show X ^ 2 * (1 / (X ^ 2 * 16 - 9)) * 900
        = (X ^ 2 * 900) / (X ^ 2 * 16 - 9) from by field_simp [hD']]
  rw [show X ^ 2 * (1 / (X ^ 2 * 16 - 9)) * 380
        = (X ^ 2 * 380) / (X ^ 2 * 16 - 9) from by field_simp [hD']]
  rw [show (1 / (X ^ 2 * 16 - 9)) * 720 = 720 / (X ^ 2 * 16 - 9) from by field_simp [hD']]
  rw [div_sub_div_same, div_sub_div_same]  -- combine each side over (X²*16-9)
  -- Now: (80*(X²*16-9) - 900X²) / (X²*16-9) = (380X² - 720) / (X²*16-9)
  rw [div_eq_div_iff hD' hD']
  -- Now: 80*(X²*16-9) - 900X² = 380X² - 720
  ring

/-- **The H-bridge residual nonnegativity**: for `X ≥ 2`, `F(X) ≥ 0`. -/
theorem hbridge_F_nonneg (X : ℝ) (hX2 : 2 ≤ X) :
    (0 : ℝ) ≤ X / 4 - (1 : ℝ) / 2 * Real.log X + (3 : ℝ) / 5 / X
        - 9 * X / (4 * (16 * X ^ 2 - 9))
        + (3 : ℝ) / 2 * Real.log (3 / 2)
        - (1 : ℝ) / 2 * Real.log 2 - (1 : ℝ) / 2 * Real.log Real.pi := by
  have hXpos : (0 : ℝ) < X := by linarith
  have hH : (0.01 : ℝ) ≤ massartJ0H X := massartJ0H_ge X hXpos
  -- X ≥ 2 ⟹ 16X² ≥ 64 > 9, so 16X² - 9 > 0, hence ≠ 0.
  have hX16X2_9_ne : 16 * X ^ 2 - 9 ≠ 0 := by
    have hX2sq : 4 ≤ X ^ 2 := by nlinarith [sq_nonneg (X - 2), sq_nonneg (X + 2)]
    nlinarith [sq_nonneg (X - 2), sq_nonneg (X + 2), hX2sq]
  have hdecomp := hbridge_F_minus_H X hXpos hX16X2_9_ne
  -- LHS = massartJ0H X + (19X²-36)/(20X(16X²-9))
  have hnum_pos : (0 : ℝ) ≤ 19 * X ^ 2 - 36 := by nlinarith
  have hden_pos : (0 : ℝ) < 20 * X * (16 * X ^ 2 - 9) := by
    nlinarith [sq_nonneg (X - 2), sq_nonneg (X + 2)]
  have hrat : (0 : ℝ) ≤ (19 * X ^ 2 - 36) / (20 * X * (16 * X ^ 2 - 9)) :=
    div_nonneg hnum_pos hden_pos.le
  linarith [hdecomp, hH, hrat]

/-! ## The H-bridge inequality in its exp form

After the cancelation of `exp(-nε²/(2ss'))` from both sides (and using
`(1+2ε/(3s'))^{-1/2}·(1-s)^{-1/2} = 1` at `s = 2ε/3`, `s' = 1 - 2ε/3`), the H-bridge
reduces to an inequality in `n`, `ε`, `s`, `s'`. We prove it by direct `Real.log` of
both sides (both positive), reducing it to `hbridge_F_nonneg`. -/

/-- The identity `(1+2ε/(3s'))·s' = 1` at `s=2ε/3`, `s'=1-s`. -/
theorem one_plus_2eps_over_3sp_eq (ε : ℝ) (s s' : ℝ) (hs_def : s = 2 * ε / 3)
    (hs'_def : s' = 1 - s) (hs'pos : 0 < s') :
    (1 : ℝ) + 2 * ε / (3 * s') = 1 / s' := by
  have h3s' : (3 : ℝ) * s' ≠ 0 := by positivity
  rw [hs'_def, hs_def, show (3 : ℝ) * (1 - 2 * ε / 3) = 3 - 2 * ε by ring]
  -- Goal: 1 + 2*ε/(3 - 2*ε) = 1 / (1 - 2*ε/3)
  have hden_ne : (3 : ℝ) - 2 * ε ≠ 0 := by nlinarith
  conv_lhs => rw [show (1 : ℝ) = ((3 : ℝ) - 2 * ε) / ((3 : ℝ) - 2 * ε) from by field_simp]
  rw [div_add_div ((3:ℝ) - 2 * ε) ((2:ℝ) * ε) hden_ne hden_ne,
      show (1 : ℝ) / (1 - 2 * ε / 3) = 3 / (3 - 2 * ε) by field_simp [hden_ne]]
  field_simp
  ring

/-! ## The full H-bridge inequality, in a form amenable to Lean

The key reduction (after cancelation): we want
```
  exp(-nε/4) ≤ (ε/√(2πn)) · s^{-3/2} · exp(0.4/(ns) - ε²v_n(s)/(24n))
```
Equivalently, multiplying by `√(2πn)·s^{3/2}/ε` (positive),
```
  (√(2πn)·s^{3/2}/ε) · exp(-nε/4) ≤ exp(0.4/(ns) - ε²v_n(s)/(24n))
```
Take `Real.log` of both sides (both positive):
```
  (1/2)·log(2πn) + (3/2)·log(s) - log(ε) - nε/4 ≤ 0.4/(ns) - ε²v_n(s)/(24n)
```
Multiply by `-1` and rearrange:
```
  nε/4 - (1/2)·log(2πn) - (3/2)·log(s) + log(ε) - 0.4/(ns) + ε²v_n(s)/(24n) ≥ 0
```

Substituting `s = 2ε/3`:
- `0.4/(ns) = 0.6/(nε) = 0.6/X`
- `ε²v_n(s)/(24n) = 9X/(4(16X²-9))`
- `(3/2)·log(s) = (3/2)·log(2/3) + (3/2)·log(ε) = -(3/2)·log(3/2) + (3/2)·log(ε)`

The LHS becomes:
```
  X/4 - (1/2)·log(2πn) - (-(3/2)log(3/2) + (3/2)log ε) + log ε - 0.6/X + 9X/(4(16X²-9))
= X/4 - (1/2)·log(2π) - (1/2)·log(n) + (3/2)·log(3/2) - (1/2)·log(ε) - 0.6/X + 9X/(4(16X²-9))
= X/4 - (1/2)·log(2πX) + (3/2)·log(3/2) - 0.6/X + 9X/(4(16X²-9))
```

Wait — there's a sign issue with the (1/5)/X term. Let me recheck.

Actually the sign of `0.4/(ns) - ε²v_n(s)/(24n)` in the target's RHS matters. In the
"multiply by positive" form, we have `0.4/(ns) - ε²v_n(s)/(24n)` as the EXPONENT of
the remaining exp. This is `0.6/X - 9X/(4(16X²-9))`.

In the (1/2)log(2πn) + (3/2)log(s) - log(ε) - X/4 ≤ 0.6/X - 9X/(4(16X²-9)) form, after
rearranging and applying hbridge_F_minus_H, the LHS should match F(X) ≥ 0.

Hmm let me restart the algebra cleanly. We want:
`(√(2πn)·s^{3/2}/ε) · exp(-X/4) ≤ exp(0.6/X - 9X/(4(16X²-9)))`

Take Real.log:
`(1/2)·log(2πn) + (3/2)·log(s) - log(ε) - X/4 ≤ 0.6/X - 9X/(4(16X²-9))`

Move all to LHS:
`X/4 - (1/2)·log(2πn) - (3/2)·log(s) + log(ε) + 0.6/X - 9X/(4(16X²-9)) ≥ 0`

Wait I had `0.4/(ns) - ε²v_n(s)/(24n) = 0.6/X - 9X/(4(16X²-9))` so it's
`+ 0.6/X - 9X/(4(16X²-9))` (with -9...).

So the LHS is:
`X/4 + 0.6/X - 9X/(4(16X²-9)) - (1/2)·log(2πn) - (3/2)·log(s) + log(ε)`

At s=2ε/3:
`= X/4 + 0.6/X - 9X/(4(16X²-9)) - (1/2)·log(2π) - (1/2)·log(n)
   - (3/2)·log(2/3) - (3/2)·log(ε) + log(ε)`
`= X/4 + 0.6/X - 9X/(4(16X²-9)) - (1/2)·log(2π) - (1/2)·log(n) + (3/2)·log(3/2) - (1/2)·log(ε)`
`= X/4 + 0.6/X - 9X/(4(16X²-9)) - (1/2)·log(2πnε) + (3/2)·log(3/2)`
`= X/4 + 0.6/X - 9X/(4(16X²-9)) - (1/2)·log(2πX) + (3/2)·log(3/2)`

Hmm, F(X) = X/4 - 0.5*log X + 0.6/X - 9X/(4(16X²-9)) + C where C = 1.5*log(1.5) - 0.5*log(2π).

So F(X) = X/4 - (1/2)·log(X) + 0.6/X - 9X/(4(16X²-9)) + (3/2)·log(3/2) - (1/2)·log(2π)

The LHS I just computed is:
X/4 - (1/2)·log(2πX) + 0.6/X - 9X/(4(16X²-9)) + (3/2)·log(3/2)
= X/4 - (1/2)·log(2π) - (1/2)·log(X) + 0.6/X - 9X/(4(16X²-9)) + (3/2)·log(3/2)
= F(X) ✓

Great, the LHS is exactly F(X). So we need F(X) ≥ 0, which is hbridge_F_nonneg. -/

/-- **The H-bridge in a form amenable to log manipulation**: after the cancelation of
`exp(-nε²/(2ss'))` from both sides and the `(1+2ε/(3s'))^{-1/2}·(1-s)^{-1/2} = 1` factor,
the H-bridge reduces to
```
  exp(-nε/4) ≤ (ε/√(2πn)) · s^{-3/2} · exp(0.4/(ns) - ε²v_n(s)/(24n))
```
which, taking `Real.log` of both sides (both positive), is `F(nε) ≥ 0` (after the
`s = 2ε/3` substitution) — exactly `hbridge_F_nonneg`. -/
theorem hbridge_exp_form (n : ℕ) (hn2 : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hnε2 : 2 ≤ (n : ℝ) * ε)
    (s s' : ℝ) (hs_def : s = 2 * ε / 3) (hs'_def : s' = 1 - s) :
    Real.exp (-(n : ℝ) * (ε / 4))
      ≤ (ε / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 / s ^ (3 / 2 : ℝ))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnεR : (0 : ℝ) < (n : ℝ) * ε := by positivity
  have hspos : (0 : ℝ) < s := by rw [hs_def]; positivity
  have hs'pos : (0 : ℝ) < s' := by rw [hs'_def, hs_def]; linarith [hε1]
  -- The LHS and RHS are both positive. Take Real.log of both sides.
  have hLHS_pos : (0 : ℝ) < Real.exp (-(n : ℝ) * (ε / 4)) := Real.exp_pos _
  have hRHS_pos : (0 : ℝ) < (ε / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 / s ^ (3 / 2 : ℝ))
      * Real.exp (0.4 / ((n : ℝ) * s)
          - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))) := by
    refine mul_pos (mul_pos ?_ ?_) ?_
    · positivity
    · positivity
    · exact Real.exp_pos _
  rw [← Real.log_le_log_iff hLHS_pos hRHS_pos, Real.log_exp]
  -- Goal: -nε/4 ≤ Real.log RHS
  -- Compute Real.log RHS
  rw [Real.log_mul (by positivity) (by positivity : Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))) ≠ 0)]
  -- = Real.log (ε / √(2πn) * 1/s^{3/2}) + 0.4/(ns) - ε²v_n(s)/(24n)
  rw [Real.log_mul (by positivity : (ε:ℝ) / Real.sqrt (2 * Real.pi * (n : ℝ)) ≠ 0)
      (by positivity : (1 / s ^ (3 / 2 : ℝ)) ≠ 0)]
  -- = Real.log (ε / √(2πn)) + Real.log (1/s^{3/2}) + 0.4/(ns) - ε²v_n(s)/(24n)
  rw [Real.log_div (by positivity) (by positivity : Real.sqrt (2 * Real.pi * (n : ℝ)) ≠ 0),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity : (s ^ (3 / 2 : ℝ)) ≠ 0),
    Real.log_one, zero_sub, Real.log_rpow hspos,
    Real.log_sqrt (by positivity : (0:ℝ) ≤ 2 * Real.pi * (n:ℝ))]
  -- Convert log(2πn) to log 2 + log π + log n via associativity.
  rw [show (2 : ℝ) * Real.pi * (n : ℝ) = (2 : ℝ) * (Real.pi * (n : ℝ)) by ring,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Real.pi * (n:ℝ) ≠ 0),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
  -- = Real.log ε - (1/2)·Real.log(2π) - (1/2)·Real.log n
  --   - (3/2)·Real.log s + 0.4/(ns) - ε²v_n(s)/(24n)
  -- Substituting s = 2ε/3 in the log s term:
  rw [show s = 2 * ε / 3 from hs_def,
      show (2 : ℝ) * ε / 3 = (2 : ℝ) * (ε / 3) by ring,
      Real.log_mul (by positivity : (2:ℝ) ≠ 0) (by positivity : (ε:ℝ) / 3 ≠ 0),
      Real.log_div (by positivity) (by norm_num : (3:ℝ) ≠ 0)]
  -- = Real.log ε - (1/2)·Real.log(2π) - (1/2)·Real.log n
  --   - (3/2)·(Real.log 2 - Real.log 3 + Real.log ε) + 0.4/(ns) - ε²v_n(s)/(24n)
  -- = Real.log ε - (1/2)·Real.log(2π) - (1/2)·Real.log n - (3/2)·Real.log 2
  --   + (3/2)·Real.log 3 - (3/2)·Real.log ε + 0.4/(ns) - ε²v_n(s)/(24n)
  -- = -(1/2)·Real.log ε - (1/2)·Real.log(2π) - (1/2)·Real.log n
  --   + (3/2)·Real.log 3 - (3/2)·Real.log 2 + 0.4/(ns) - ε²v_n(s)/(24n)
  -- = -(1/2)·Real.log(2πnε) + (3/2)·Real.log(3/2) + 0.4/(ns) - ε²v_n(s)/(24n)
  -- Now substitute 0.4/(ns) = 0.6/(nε) (using s = 2ε/3) and ε²v_n(s)/(24n) = 9X/(4(16X²-9)):
  -- We need to rewrite these two terms. The cleanest way: define a substitution variable.
  set X : ℝ := (n : ℝ) * ε with hXdef
  have hX2 : 2 ≤ X := hnε2
  have hXpos : 0 < X := by positivity
  -- Substitute 0.4/(n*(2ε/3)) = 0.6/X and ε²v_n(s)/(24n) = 9X/(4(16X²-9))
  have h04ns_eq : (0.4 : ℝ) / ((n : ℝ) * ((2 : ℝ) * ε / 3)) = 0.6 / X := by
    rw [hXdef]
    field_simp
    ring
  have hvexp_eq : ε ^ 2 * (1 / ((2 : ℝ) * ε / 3 * (((2 : ℝ) * ε / 3) ^ 2 - 1 / (4 * (n : ℝ) ^ 2))))
      / (24 * (n : ℝ)) = 9 * X / (4 * (16 * X ^ 2 - 9)) := by
    rw [hXdef]
    field_simp
    ring
  rw [show (0.4 : ℝ) / (↑n * (2 * (ε / 3))) = (0.4 : ℝ) / (↑n * (2 * ε / 3)) from by
        rw [show (2 : ℝ) * (ε / 3) = (2 : ℝ) * ε / 3 by ring],
      show (2 : ℝ) * (ε / 3) * (((2 : ℝ) * (ε / 3)) ^ 2 - 1 / (4 * ↑n ^ 2)) =
        (2 * ε / 3) * ((2 * ε / 3) ^ 2 - 1 / (4 * ↑n ^ 2)) from by ring,
      h04ns_eq, hvexp_eq]
  -- Goal: -X/4 ≤ log ε - (1/2)(log 2 + log π + log n) - (3/2)(log 2 + log ε - log 3)
  --              + 0.6/X - 9X/(4(16X²-9))
  -- Equivalently: 0 ≤ X/4 + log ε - (1/2)(log 2 + log π + log n) - (3/2)(log 2 + log ε - log 3)
  --                   + 0.6/X - 9X/(4(16X²-9))
  -- = F(X) = X/4 - (1/2) log X + 0.6/X - 9X/(4(16X²-9)) + (3/2) log(3/2) - (1/2) log(2π)
  -- Use linarith with hbridge_F_nonneg after showing the log-sum identity.
  have hF_nonneg := hbridge_F_nonneg X hnε2
  -- The LHS of the goal is `-X/4`, the RHS is `log_sum` (a log + rational sum).
  -- The reduced equality: log_part_sum = -X/4 + F(X), equivalently
  -- log_part_sum = -1/2 log X + (3/2) log(3/2) - 1/2 log(2π)
  -- (after -X/4 + X/4 cancellation and 1/2 log X = 1/2 log(nε) expansion).
  have hlog_id :
      Real.log ε - (1/2) * (Real.log 2 + Real.log Real.pi + Real.log (n : ℝ))
        - (3/2) * (Real.log 2 + Real.log ε - Real.log 3)
      = -(1/2) * Real.log X + (3/2) * Real.log (3/2) - (1/2) * Real.log (2 * Real.pi) := by
    rw [hXdef, log_2pi_eq, Real.log_mul (by positivity) (by positivity),
      show Real.log (3 / 2) = Real.log 3 - Real.log 2 from by
        rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]]
    ring
  -- The full goal: -X/4 ≤ log_part_sum + (3/5)/X - 9X/(4(16X²-9))
  -- = -X/4 + (-X/4 + F(X)) + (3/5)/X - 9X/(4(16X²-9)) (using hlog_id)
  -- Wait, hlog_id gives: log_part_sum = -1/2 log X + (3/2) log(3/2) - 1/2 log(2π)
  -- So the goal is -X/4 ≤ (-1/2 log X + (3/2) log(3/2) - 1/2 log(2π)) + (3/5)/X - 9X/(4(16X²-9))
  -- = -X/4 ≤ F(X) - X/4 (where F(X) = X/4 + (3/5)/X + (-1/2 log X) + (3/2 log(3/2))
  --   + (-1/2 log(2π)) - 9X/(4(16X²-9)))
  -- = 0 ≤ F(X) + 0  wait, -X/4 - (-X/4) = 0, so the goal is 0 ≤ F(X) = hF_nonneg.
  -- So we just need to add X/4 to both sides and use hF_nonneg.
  -- The goal at this point is:
  --   -X/4 ≤ Real.log ε - (1/2)·(log 2 + log π + log n) - (3/2)·(log 2 + log ε - log 3)
  --           + 0.6/X - 9X/(4(16X²-9))
  -- We need to show this is implied by hF_nonneg. Use the hlog_id equation
  -- and `linarith` with hF_nonneg.
  -- First, add X/4 to both sides to get a nonneg-of-F(X) statement.
  -- The goal `0 ≤ F(X)` follows from `hF_nonneg` once we substitute hlog_id.
  -- We use `linarith` which can do the linear arithmetic with the log terms
  -- treated as opaque constants (since the log identity is the only nonlinear
  -- constraint).
  have hlog_id :
      Real.log ε - (1/2) * (Real.log 2 + Real.log Real.pi + Real.log (n : ℝ))
        - (3/2) * (Real.log 2 + Real.log ε - Real.log 3)
      = -(1/2) * Real.log X + (3/2) * Real.log (3/2) - (1/2) * Real.log (2 * Real.pi) := by
    rw [hXdef, log_2pi_eq, Real.log_mul (by positivity) (by positivity),
      show Real.log (3 / 2) = Real.log 3 - Real.log 2 from by
        rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]]
    ring
  -- Apply hlog_id to substitute the log-sum.
  -- The goal: -X/4 ≤ log ε - (1/2)(log 2 + log π + log n) - (3/2)(log 2 + log ε - log 3) + ...
  -- Apply hlog_id to the LHS of the inequality (= 0.6/X - 9X/(4(16X²-9)) + log_sum)
  -- by `convert` or by `linarith` directly with the equality.
  -- Step 1: rewrite the goal to match the LHS of hlog_id using a `show` rewrite
  -- that converts the goal's form `(log 2 + (log π + log n)) / 2` to
  -- `1/2 * (log 2 + log π + log n)`, and `-(3/2 * (log 2 + (log ε - log 3)))`
  -- to `-(3/2) * (log 2 + log ε - log 3)`.
  rw [show ((Real.log 2 + (Real.log Real.pi + Real.log (n : ℝ))) / 2 : ℝ) =
          (1 / 2) * (Real.log 2 + Real.log Real.pi + Real.log (n : ℝ)) from by ring,
      show (-(3 / 2 * (Real.log 2 + (Real.log ε - Real.log 3))) : ℝ) =
          -(3 / 2) * (Real.log 2 + Real.log ε - Real.log 3) from by ring,
      show (Real.log ε - (1 / 2) * (Real.log 2 + Real.log Real.pi + Real.log (n : ℝ))
          + -(3 / 2) * (Real.log 2 + Real.log ε - Real.log 3) : ℝ) =
          Real.log ε - (1 / 2) * (Real.log 2 + Real.log Real.pi + Real.log (n : ℝ))
            - (3 / 2) * (Real.log 2 + Real.log ε - Real.log 3) from by ring]
  rw [hlog_id]
  -- Goal: -X/4 ≤ -1/2 log X + 3/2 log(3/2) - 1/2 log(2π) + 0.6/X - 9X/(4(16X²-9))
  -- Equivalently: 0 ≤ X/4 - 1/2 log X + 0.6/X - 9X/(4(16X²-9)) + 3/2 log(3/2) - 1/2 log(2π)
  -- = X/4 + (3/5)/X - 9X/(4(16X²-9)) - 1/2 log X + 3/2 log(3/2) - 1/2 log(2π)
  -- Note hF_nonneg's RHS is X/4 + (3/5)/X - 9X/(4(16X²-9)) - 1/2 log X + 3/2 log(3/2)
  --   - 1/2 log 2 - 1/2 log π
  -- Use the equivalence -1/2 log 2 - 1/2 log π = -1/2 log(2π) to rewrite hF_nonneg.
  have hF'_nonneg : (0 : ℝ) ≤ X / 4 + 3 / 5 / X - 9 * X / (4 * (16 * X ^ 2 - 9))
      - 1 / 2 * Real.log X + 3 / 2 * Real.log (3 / 2) - 1 / 2 * Real.log (2 * Real.pi) := by
    -- The two statements differ only in `-1/2 log 2 - 1/2 log π` vs `-1/2 log(2π)`.
    -- These are equal by Real.log_mul and ring.
    have hkey : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (Real.pi:ℝ) ≠ 0)]
    have hF_nonneg' := hF_nonneg
    -- Apply the key identity to rewrite -1/2 log(2π) in the goal
    nlinarith [hkey, sq_nonneg X]
  -- Now use linarith to conclude.
  linarith [hF'_nonneg]

/-- **The H-bridge**:
`exp(-nε²/(2ss') - nε/4) ≤ (1/n)·(1+2ε/(3s'))^{-1/2}·exp(0.4/(ns) - ε²v_n(s)/(24n))·f_λ(s)`. -/
theorem hbridge_full (n : ℕ) (hn2 : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hnε2 : 2 ≤ (n : ℝ) * ε)
    (s s' : ℝ) (hs_def : s = 2 * ε / 3) (hs'_def : s' = 1 - s) :
    Real.exp (-((n : ℝ) * ε ^ 2) / (2 * s * s') - (n : ℝ) * (ε / 4))
      ≤ (1 / (n : ℝ)) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
          * Real.exp (0.4 / ((n : ℝ) * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
          * massartFLambda n ε s := by
  -- Key observations:
  -- 1. massartFLambda n ε s = (ε√n/√(2π)) · (1/(s^(3/2)·√(1-s))) · exp(-nε²/(2s(1-s)))
  -- 2. At s = 2ε/3, s' = 1-s, we have (1+2ε/(3s'))·s' = 1, so
  --    (1+2ε/(3s'))^(-1/2)·(1/√(1-s)) = 1 (by one_plus_2eps_over_3sp_eq).
  -- 3. hbridge_exp_form gives: exp(-nε/4) ≤ (ε/√(2πn))·(1/s^(3/2))·exp(...)
  -- Combining: multiply hbridge_exp_form by exp(-nε²/(2ss')) (positive) and
  -- by (1+2ε/(3s'))^(-1/2)·(1/√(1-s)) = 1 to get the goal.
  have hspos : (0 : ℝ) < s := by rw [hs_def]; positivity
  have hs'pos : (0 : ℝ) < s' := by rw [hs'_def, hs_def]; linarith [hε1]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- hbridge_exp_form is the H-bridge without the (1-s)^(-1/2) and exp(-nε²/(2ss')) factors.
  have hbridge := hbridge_exp_form n hn2 ε hε hε1 hnε2 s s' hs_def hs'_def
  -- Key identity: (1+2ε/(3s'))^(-1/2)·(1/√(1-s)) = 1
  have hone_id := one_plus_2eps_over_3sp_eq ε s s' hs_def hs'_def hs'pos
  -- Step 1: combine the two exps on the LHS of the goal using exp_add.
  -- Goal LHS: rexp(-nε²/(2ss') - nε/4). Convert to rexp(-nε/4)·rexp(-nε²/(2ss')) using ← exp_add.
  have h1' : Real.exp (-↑n * (ε / 4)) * Real.exp (-(↑n * ε ^ 2) / (2 * s * s'))
           = Real.exp (-(↑n * ε ^ 2) / (2 * s * s') - ↑n * (ε / 4)) := by
    rw [← Real.exp_add]
    ring_nf
  -- Step 2: prove the multiplicative identity hone_mult using hone_id.
  -- By one_plus_2eps_over_3sp_eq, (1+2ε/(3s')) = 1/s'. Since (1-s) = s' too,
  --   (1+2ε/(3s'))^(-1/2) · (1-s)^(-1/2)
  --   = (1/s')^(-1/2) · s'^(-1/2)
  --   = s'^(1/2) · s'^(-1/2)
  --   = 1.
  have hone_mult : (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2) = 1 := by
    -- Convert from rpow form to sqrt form: x^(-1/2) = 1/√x = (√x)⁻¹.
    -- First substitute (1+2ε/(3s')) = 1/s' and (1-s) = s' (already proven).
    have h1ms : (1 - s : ℝ) = s' := hs'_def.symm
    have h12 : (1 + 2 * ε / (3 * s') : ℝ) = 1 / s' := hone_id
    rw [h1ms, h12]
    -- Goal: (1/s')^(-(1/2)) · s'^(-(1/2)) = 1
    -- Use Real.mul_rpow in reverse: x^z · y^z = (x*y)^z.
    -- (Note: Real.mul_rpow signature: 0 ≤ x → 0 ≤ y → (x*y)^z = x^z · y^z)
    have hsp : (0 : ℝ) ≤ s' := le_of_lt hs'pos
    have hone_div_nonneg : (0 : ℝ) ≤ 1 / s' := le_of_lt (one_div_pos.mpr hs'pos)
    rw [← Real.mul_rpow hone_div_nonneg hsp,
        show (1 / s' : ℝ) * s' = 1 from one_div_mul_cancel hs'pos.ne',
        Real.one_rpow]
  -- Step 3: rewrite the RHS of the goal so it matches hbridge (multiplied by rexp(-nε²/(2ss'))).
  -- hfl: (1/n)·(1+2ε/(3s'))^(-1/2)·exp(0.4/(ns) - ε²v/(24n))·massartFLambda
  --   = (ε/√(2πn))·(1/s^(3/2))·exp(0.4/(ns) - ε²v/(24n))·rexp(-nε²/(2ss'))
  -- hfl proof: rewrite (1-s) → s' and (2s(1-s)) → 2ss' throughout, then use field_simp
  -- to reduce to an algebraic identity, and use `linarith` to close via hone_mult.
  have hfl : (ε / Real.sqrt (2 * Real.pi * ↑n)) * (1 / s ^ (3 / 2 : ℝ))
        * Real.exp (0.4 / (↑n * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * ↑n ^ 2)))) / (24 * ↑n))
        * Real.exp (-(↑n * ε ^ 2) / (2 * s * s'))
      = (1 / ↑n) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
          * Real.exp (0.4 / (↑n * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * ↑n ^ 2)))) / (24 * ↑n))
          * massartFLambda n ε s := by
    -- Rewrite massartFLambda's `(1 - s)` occurrences to `s'` (so its exp factor
    -- matches the goal's `rexp(-(nε²)/(2ss'))` and its √(1-s) becomes √s' for hC).
    rw [massartFLambda, ← hs'_def]
    -- Sub-goal 2: (1/n) · (ε·√n/√(2π)) = ε/√(2πn)
    have hB : (1 / (n : ℝ)) * (ε * Real.sqrt n / Real.sqrt (2 * Real.pi))
        = ε / Real.sqrt (2 * Real.pi * n) := by
      -- Both sides equal ε / (√(2π) · √n). Rewrite RHS to expose the product,
      -- then close via field_simp (LHS becomes ε / (√n · √(2π)) automatically).
      rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi) (n : ℝ)]
      -- field_simp leaves a sub-goal √n^2 = n; close via Real.sq_sqrt + one_div_mul_cancel.
      field_simp
      exact Real.sq_sqrt (by positivity)
    -- Sub-goal 3: (1+2ε/(3s'))^(-1/2) · (1/√s') = 1 (which makes hC hold)
    have hC : (1 + 2 * ε / (3 * s') : ℝ) ^ (-(1 : ℝ) / 2) * (1 / Real.sqrt s') = 1 := by
      -- Convert 1/√s' to (1-s)^(-1/2) using s' = 1-s.
      rw [show (1 / Real.sqrt s' : ℝ) = (1 - s) ^ (-(1 : ℝ) / 2) from by
            rw [show (s' : ℝ) = (1 - s) from hs'_def,
                one_div, Real.sqrt_eq_rpow,
                ← Real.rpow_neg
                  (le_of_lt (by linarith [hε1, hs_def, hs'_def] : (0:ℝ) < 1 - s)) (1/2 : ℝ)]
            norm_num]
      -- Goal: (1+2ε/(3s'))^(-1/2) * (1-s)^(-1/2) = 1, which is hone_mult.
      exact hone_mult
    -- Direct proof: expose hB's and hC's LHS patterns by pure `ring` reassociation,
    -- rewrite them away, and close with `ring`. (The previous `field_simp`+`simp`
    -- finish mangled the rpow/exp atoms — the documented compound-fraction gotcha.)
    calc (ε / Real.sqrt (2 * Real.pi * ↑n)) * (1 / s ^ (3 / 2 : ℝ))
          * Real.exp (0.4 / (↑n * s)
              - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * ↑n ^ 2)))) / (24 * ↑n))
          * Real.exp (-(↑n * ε ^ 2) / (2 * s * s'))
        = ((1 / ↑n) * (ε * Real.sqrt ↑n / Real.sqrt (2 * Real.pi)))
            * ((1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2) * (1 / Real.sqrt s'))
            * (1 / s ^ (3 / 2 : ℝ))
            * Real.exp (0.4 / (↑n * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * ↑n ^ 2)))) / (24 * ↑n))
            * Real.exp (-(↑n * ε ^ 2) / (2 * s * s')) := by
          rw [hB, hC]; ring
      _ = (1 / ↑n) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
            * Real.exp (0.4 / (↑n * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * ↑n ^ 2)))) / (24 * ↑n))
            * ((ε * Real.sqrt ↑n / Real.sqrt (2 * Real.pi))
                * (1 / (s ^ (3 / 2 : ℝ) * Real.sqrt s'))
                * Real.exp (-(↑n * ε ^ 2) / (2 * s * s'))) := by ring
  --   hbridge : rexp(-nε/4) ≤ (ε/√(2πn))·(1/s^(3/2))·exp(0.4/(ns) - ε²v/(24n))
  --   h1'    : rexp(-nε/4)·rexp(-nε²/(2ss')) = rexp(-nε²/(2ss')-nε/4)
  --   hfl     : (ε/√(2πn))·(1/s^(3/2))·exp(0.4/(ns) - ε²v/(24n))·rexp(-nε²/(2ss'))
  --            = (1/n)·(1+2ε/(3s'))^(-1/2)·exp(0.4/(ns) - ε²v/(24n))·massartFLambda
  -- Apply: combine hbridge with h1' and hfl via ← h1' to get the goal.
  -- Strategy:
  -- 1. rw [← h1']: rewrite LHS from rexp(-nε²/(2ss') - nε/4) to rexp(-nε/4)·rexp(-nε²/(2ss'))
  -- 2. Multiply hbridge by rexp(-nε²/(2ss')) (which is positive) on the right.
  -- 3. rw [hfl]: convert the LHS to the goal's RHS.
  rw [← h1']
  have hrexp_pos : (0 : ℝ) < Real.exp (-(↑n * ε ^ 2) / (2 * s * s')) := Real.exp_pos _
  have hrexp_nonneg : (0 : ℝ) ≤ Real.exp (-(↑n * ε ^ 2) / (2 * s * s')) := le_of_lt hrexp_pos
  have hmul := mul_le_mul_of_nonneg_right hbridge hrexp_nonneg
  exact hmul.trans_eq hfl
/-- **Proposition 1.36, `j = 0` case, fully closed**: chains `massart_j0_core'` (step 1,
`(1-ε)^n ≤ exp(-nε²/(2ss') - nε/4)`), `hbridge_full` (step 2, the H-bridge), and
`massart_claim2` (step 3, converting `(1+2ε/(3s'))^{-1/2}` into the polynomial factor and
the `-ε²v_n(s')/(24n)` exponent term) into Dudley's target bound (1.113) at `j = 0`.

The hypothesis `hns'1 : 1 ≤ n·s'` is Claim 2's own `hnsp` requirement, stated explicitly
here in the same self-contained style as `MassartProp136Claim2.lean` (Dudley derives it
from Proposition 1.36's ambient context rather than stating it; it is NOT derivable from
the other hypotheses alone — e.g. `n = 2, ε = 0.9` gives `n·s' = 0.8 < 1`). -/
theorem massart_prop136_jeq0_full (n : ℕ) (hn2 : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hnε2 : 2 ≤ (n : ℝ) * ε) (s s' : ℝ) (hs_def : s = 2 * ε / 3) (hs'_def : s' = 1 - s)
    (hε3s' : ε ≤ 3 * s') (hns'1 : 1 ≤ (n : ℝ) * s') :
    massartPLambdaN0 n ε ≤ (1 / (n : ℝ)) * (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))
            - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 ≤ n := by omega
  have hspos : (0 : ℝ) < s := by rw [hs_def]; positivity
  have hs'pos : (0 : ℝ) < s' := by rw [hs'_def, hs_def]; linarith
  have h1s : (0 : ℝ) < 1 - s := by rw [hs_def]; linarith
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  -- Positivity of `massartFLambda n ε s` (needed to multiply Claim 2 through step 2's RHS).
  have hF_pos : (0 : ℝ) < massartFLambda n ε s := by
    rw [massartFLambda]
    have hnum : (0 : ℝ) < ε * Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) :=
      div_pos (mul_pos hε (Real.sqrt_pos.mpr hnR))
        (Real.sqrt_pos.mpr (by positivity))
    have hden : (0 : ℝ) < s ^ (3 / 2 : ℝ) * Real.sqrt (1 - s) :=
      mul_pos (Real.rpow_pos_of_pos hspos _) (Real.sqrt_pos.mpr h1s)
    exact mul_pos (mul_pos hnum (one_div_pos.mpr hden)) (Real.exp_pos _)
  -- **Step 1**: `(1-ε)^n ≤ exp(-nε²/(2ss') - nε/4)` via `massart_j0_core'`.
  have hstep1 : massartPLambdaN0 n ε
      ≤ Real.exp (-((n : ℝ) * ε ^ 2) / (2 * s * s') - (n : ℝ) * (ε / 4)) := by
    unfold massartPLambdaN0
    rw [show ((1 - ε) ^ n : ℝ) = Real.exp ((n : ℝ) * Real.log (1 - ε)) from by
          rw [← Real.log_pow, Real.exp_log (pow_pos h1ε n)],
        Real.exp_le_exp]
    have hcore := massart_j0_core' ε hε.le hε1
    -- Single-variable rearrangement first (pure linear), THEN multiply by `n`, THEN a
    -- pure `ring` equation — avoids `linarith`'s cross-monomial matching on the
    -- compound-denominator division atoms.
    have hlog : Real.log (1 - ε)
        ≤ -(ε ^ 2 / (2 * (2 * ε / 3) * (1 - 2 * ε / 3))) - ε / 4 := by
      linarith [hcore]
    have hmul := mul_le_mul_of_nonneg_left hlog hnR.le
    refine hmul.trans (le_of_eq ?_)
    rw [hs'_def, hs_def]; ring
  -- **Step 2**: the H-bridge, proved above in this file.
  have hstep2 := hbridge_full n hn2 ε hε hε1 hnε2 s s' hs_def hs'_def
  -- **Step 3**: Claim 2 at `sp := s'`, multiplied through step 2's RHS by the positive
  -- factors `1/n`, the exp factor, and `massartFLambda n ε s`.
  have hclaim2 := massart_claim2 n hn1 ε s' hs'pos hnε2 hns'1 hε3s'
  have hEs_nonneg : (0 : ℝ) ≤ Real.exp (0.4 / ((n : ℝ) * s)
      - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))) :=
    (Real.exp_pos _).le
  have hstep3 : (1 / (n : ℝ)) * (1 + 2 * ε / (3 * s')) ^ (-(1 : ℝ) / 2)
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s
      ≤ (1 / (n : ℝ)) * ((1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
            * Real.exp (-(ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2))))) / (24 * (n : ℝ))))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s := by
    have hmid := mul_le_mul_of_nonneg_left hclaim2
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmid hEs_nonneg) hF_pos.le
  -- **Final equality**: merge the two exp factors (`exp(a)·exp(b) = exp(a+b)`) and
  -- reassociate the product into the target's shape.
  have hfinal_eq : (1 / (n : ℝ)) * ((1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
            * Real.exp (-(ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2))))) / (24 * (n : ℝ))))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s
      = (1 / (n : ℝ)) * (1 - ε / (3 * s') + ε ^ 2 / (6 * s' ^ 2))
        * Real.exp (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))
            - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
        * massartFLambda n ε s := by
    rw [show (0.4 / ((n : ℝ) * s)
            - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ))
            - ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
          = (-(ε ^ 2 * (1 / (s' * (s' ^ 2 - 1 / (4 * (n : ℝ) ^ 2))))) / (24 * (n : ℝ)))
            + (0.4 / ((n : ℝ) * s)
                - ε ^ 2 * (1 / (s * (s ^ 2 - 1 / (4 * (n : ℝ) ^ 2)))) / (24 * (n : ℝ)))
          from by ring,
        Real.exp_add]
    ring
  exact hstep1.trans (hstep2.trans (hstep3.trans_eq hfinal_eq))

end SteinGate
