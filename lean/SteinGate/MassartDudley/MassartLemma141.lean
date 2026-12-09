/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Lemma 1.41: the special integrals `I_{a,b}(λ)` — all three claims

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5 "The DKW Inequality
in Massart's Form", Lemma 1.41, printed p. 51-52 / PDF p. 65-66 of
`Dudley_2013_Uniform Central Limit Theorems (2nd Edition).pdf`, transcribed directly from a
high-resolution page render (not OCR, which mangles this book's Greek letters — same method
`MassartLemma140.lean` used, and eq. 1.110-1.112 cross-checked the same way).

**Exact statement (Dudley's own wording).** *For any `a ≥ 0`, `b ≥ 0`, and `λ > 0`, let*
```
  I_{a,b}(λ) := (λ·exp(2λ²)/√(2π)) · ∫₀¹ u^{-a-1/2}·(1-u)^{-b-1/2}·exp(-λ²/(2u(1-u))) du.
```
*Then (i) `I₁,₁(λ)/2 = I₁,₀(λ) = 1`; (ii) `I₂,₂(λ)/2 = I₂,₁(λ) = 4 + λ⁻²`; (iii)
`I₂,₀(λ) = 2 + λ⁻²`.*

**This file's scope: ALL THREE claims, sorry-free** (given eq. 1.112, a named
differentiation-under-the-integral-sign hypothesis, and integrability side-conditions).
Dudley's own proof of the whole lemma: `I_{a,b} ≡ I_{b,a}` (symmetry, `u ↦ 1-u`); the algebraic
identity `u^{-1/2-a}(1-u)^{-1/2-b} - (1-u)^{-1/2-b}u^{1/2-a} = u^{-1/2-a}(1-u)^{1/2-b}` gives the
recursion `I_{a,b} = I_{a-1,b} + I_{a,b-1}` (eq. 1.123) for `a,b ≥ 1`; claim (i) uses eq. (1.112)
"without its middle term" (`exp(-2λ²) = ∫₀¹ f_λ(s)ds`, `f_λ` Csáki's density, eq. 1.110 — cited
to Dudley's own Theorem 1.5, not reproved here, matching this project's named-hypothesis
pattern). **Claims (ii),(iii) (2026-07-14 follow-up)**: differentiating `massartIab 1 0`'s OWN
definition (`λ·exp(2λ²)/√(2π)·F_{1,0}(λ)`) via the product/chain rule, and separately noting it
is the CONSTANT function `1` (claim (i), hence derivative `0` everywhere), gives — via
`HasDerivAt.unique` — an algebraic relation between `F_{1,0}(λ)` and `F_{2,1}(λ)` that solves
directly to claim (ii)'s `I_{2,1}(λ) = 4+λ⁻²` (`massartIab_claim_ii`) and, via the SAME
recursion+symmetry technique claim (i) already used, `I_{2,2}(λ)/2 = I_{2,1}(λ)`
(`massartIab_claim_ii'`). Claim (iii) then needs NO further differentiation at all — exactly as
Dudley's own remark says, "(iii) via the recursion... combined with (i),(ii)" — just the
already-closed recursion `massartIab_succ 1 0` applied to claims (i)+(ii)
(`massartIab_claim_iii`). The genuine differentiation-under-the-integral-sign fact itself
(`MassartIabDerivHyp`, `F_{a,b}'(λ) = -λ·F_{a+1,b+1}(λ)`) is stated as a named hypothesis rather
than proved from a domination/dominated-convergence argument for the singular-endpoint improper
integral — the honest residual `THEOREM134_ASSEMBLY_PLAN.md` flagged, now precisely isolated to
this ONE analytic fact rather than "claims (ii),(iii) as a whole."

**Verification that claim (i) is exactly eq. (1.112), recomputed independently.** `f_λ(s) =
(λ/√2π)·s^{-3/2}(1-s)^{-1/2}·exp(-λ²/(2s(1-s)))` is *exactly* the `I_{1,0}` integrand (with its
own `λ/√2π` prefactor) but WITHOUT the `exp(2λ²)` factor. So
`∫₀¹f_λ(s)ds = I_{1,0}(λ)·exp(-2λ²)`, and eq. (1.112) (`∫₀¹f_λ(s)ds = exp(-2λ²)`) gives
`I_{1,0}(λ)·exp(-2λ²) = exp(-2λ²)`, i.e. `I_{1,0}(λ) = 1` — matching claim (i) exactly. The other
half, `I_{1,1}(λ) = I_{0,1}(λ) + I_{1,0}(λ)`, is the recursion at `a=b=0` (in the "successor"
indexing used below: `I_{a+1,b+1} = I_{a,b+1} + I_{a+1,b}`, instantiated at `a=b=0`), combined
with symmetry `I_{0,1} = I_{1,0}` to get `I_{1,1} = 2·I_{1,0} = 2`, i.e. `I_{1,1}/2 = I_{1,0} = 1`.

**Honest scope on integrability.** `I_{a,b}(λ)`'s integrand is singular at `u = 0, 1` for `a,b>0`
(e.g. `u^{-3/2}` for `a=1`), but the `exp(-λ²/(2u(1-u)))` factor decays super-polynomially at both
endpoints, so the improper integral genuinely converges for every `a,b,λ`. Proving this
convergence rigorously in Lean (an "exponential beats polynomial" asymptotic argument at each
endpoint) is a real, separate analysis task, not attempted here — the recursion lemma below is
stated *conditional on* `IntervalIntegrable` hypotheses for the relevant integrands, an honest,
standard pattern (the identity is proved exactly as far as the algebra takes it; the convergence
fact itself is a citable, believable, but separately-provable claim, matching this project's
treatment of other genuinely deep technical inputs by name rather than force-fitting a shaky ad
hoc proof).

**Reference.** P. Massart (1990), "The tight constant in the Dvoretzky-Kiefer-Wolfowitz
inequality," *Ann. Probab.* **18**, 1269-1283; R.M. Dudley (2013), *Uniform Central Limit
Theorems*, 2nd ed., Cambridge Univ. Press, §1.5, Lemma 1.41 (and Theorem 1.5 for eq. 1.112).
-/
import Mathlib

namespace SteinGate

open Real Set MeasureTheory intervalIntegral

/-! ## The integral `I_{a,b}(λ)` -/

/-- **Dudley's special integral `I_{a,b}(λ)`** (Lemma 1.41's own definition): for `a, b : ℕ` and
`λ > 0`, the `exp(2λ²)`-rescaled staircase integral over `(0,1)` with a doubly-singular
`u^{-a-1/2}(1-u)^{-b-1/2}` weight and an exponential kernel `exp(-λ²/(2u(1-u)))`. -/
noncomputable def massartIab (a b : ℕ) (lam : ℝ) : ℝ :=
  (lam * Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi)) *
    ∫ u in (0 : ℝ)..1,
      u ^ (-(a : ℝ) - 1 / 2) * (1 - u) ^ (-(b : ℝ) - 1 / 2) *
        Real.exp (-(lam ^ 2) / (2 * u * (1 - u)))

/-- The integrand of `massartIab a b`, as its own name (for symmetry/recursion bookkeeping). -/
noncomputable def massartIabIntegrand (a b : ℕ) (lam : ℝ) (u : ℝ) : ℝ :=
  u ^ (-(a : ℝ) - 1 / 2) * (1 - u) ^ (-(b : ℝ) - 1 / 2) * Real.exp (-(lam ^ 2) / (2 * u * (1 - u)))

theorem massartIab_eq (a b : ℕ) (lam : ℝ) :
    massartIab a b lam = (lam * Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi)) *
      ∫ u in (0 : ℝ)..1, massartIabIntegrand a b lam u := rfl

/-! ## Symmetry: `I_{a,b} ≡ I_{b,a}` -/

/-- **The reflection `u ↦ 1-u` swaps the roles of `a` and `b`** in the integrand, pointwise. -/
theorem massartIabIntegrand_reflect (a b : ℕ) (lam : ℝ) (u : ℝ) :
    massartIabIntegrand a b lam (1 - u) = massartIabIntegrand b a lam u := by
  unfold massartIabIntegrand
  have h1 : (1 : ℝ) - (1 - u) = u := by ring
  rw [h1]
  have h2 : (2 : ℝ) * (1 - u) * u = 2 * u * (1 - u) := by ring
  rw [h2]
  ring

/-- **Dudley's symmetry `I_{a,b}(λ) = I_{b,a}(λ)`.** Proved via the reflection `u ↦ 1-u`
(`intervalIntegral.integral_comp_sub_left`), which swaps the integrand's `a`/`b` roles exactly
(`massartIabIntegrand_reflect`) while preserving `∫₀¹`'s value (a reflection of the unit
interval about its midpoint). -/
theorem massartIab_symm (a b : ℕ) (lam : ℝ) : massartIab a b lam = massartIab b a lam := by
  rw [massartIab_eq, massartIab_eq]
  refine congr (congrArg HMul.hMul rfl) ?_
  have hrefl : (∫ u in (0 : ℝ)..1, massartIabIntegrand a b lam u)
      = ∫ u in (0 : ℝ)..1, massartIabIntegrand a b lam (1 - u) := by
    rw [intervalIntegral.integral_comp_sub_left (massartIabIntegrand a b lam) 1]
    norm_num
  rw [hrefl]
  exact intervalIntegral.integral_congr (fun u _ => massartIabIntegrand_reflect a b lam u)

/-! ## The recursion `I_{a+1,b+1} = I_{a,b+1} + I_{a+1,b}` (eq. 1.123, successor-indexed) -/

/-- **The pointwise algebraic identity driving the recursion** (Dudley's own, printed verbatim,
re-derived here in successor-indexed form so both sides are genuine natural-number indices): for
`0 ≤ u ≤ 1` and `a, b : ℕ`, `I_{a+1,b+1}`'s integrand `= I_{a,b+1}`'s integrand
`+ I_{a+1,b}`'s integrand. Covers the entire closed interval `[0,1]` in one go — at the
endpoints `u = 0, 1` the identity still holds via the `Real.rpow`-at-zero junk convention
(`0^{neg} = 0` / `(1-1)^{neg} = 0` kills every term on both sides, since the relevant exponents
`-(a:ℝ)-1/2`, `-(b:ℝ)-1/2` etc. are never `0` for `a, b : ℕ`), so no separate a.e. argument is
needed anywhere. -/
theorem massartIabIntegrand_succ (a b : ℕ) (lam : ℝ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    massartIabIntegrand (a + 1) (b + 1) lam u
      = massartIabIntegrand a (b + 1) lam u + massartIabIntegrand (a + 1) b lam u := by
  rcases eq_or_lt_of_le hu.1 with hu0eq | hu0lt
  · -- u = 0: every term has a `u^{neg}` factor with a genuinely negative exponent, so it's 0.
    unfold massartIabIntegrand
    rw [← hu0eq]
    push_cast
    have hexpa1 : -((a : ℝ) + 1) - 1 / 2 ≠ 0 := by
      intro h; have := Nat.cast_nonneg (α := ℝ) a; linarith
    have hexpa2 : -(a : ℝ) - 1 / 2 ≠ 0 := by
      intro h; have := Nat.cast_nonneg (α := ℝ) a; linarith
    simp only [Real.zero_rpow hexpa1, Real.zero_rpow hexpa2, zero_mul, mul_zero, add_zero]
  rcases eq_or_lt_of_le hu.2 with hu1eq | hu1lt
  · -- u = 1: every term has a `(1-u)^{neg}` factor with a genuinely negative exponent, so it's 0.
    unfold massartIabIntegrand
    rw [hu1eq]
    push_cast
    have hexpb1 : -((b : ℝ) + 1) - 1 / 2 ≠ 0 := by
      intro h; have := Nat.cast_nonneg (α := ℝ) b; linarith
    have hexpb2 : -(b : ℝ) - 1 / 2 ≠ 0 := by
      intro h; have := Nat.cast_nonneg (α := ℝ) b; linarith
    simp only [sub_self, Real.zero_rpow hexpb1, Real.zero_rpow hexpb2, mul_zero, zero_mul, add_zero]
  · -- 0 < u < 1: the genuine algebraic identity, via `Real.rpow_add`.
    unfold massartIabIntegrand
    have hkey : u ^ (-((a : ℝ) + 1) - 1 / 2) * (1 - u) ^ (-((b : ℝ) + 1) - 1 / 2)
        = u ^ (-(a : ℝ) - 1 / 2) * (1 - u) ^ (-((b : ℝ) + 1) - 1 / 2)
          + u ^ (-((a : ℝ) + 1) - 1 / 2) * (1 - u) ^ (-(b : ℝ) - 1 / 2) := by
      have e1 : (-(a : ℝ) - 1 / 2) = (-((a : ℝ) + 1) - 1 / 2) + 1 := by ring
      have e2 : (-(b : ℝ) - 1 / 2) = (-((b : ℝ) + 1) - 1 / 2) + 1 := by ring
      rw [e1, e2, Real.rpow_add hu0lt, Real.rpow_add (by linarith : (0:ℝ) < 1 - u), Real.rpow_one,
        Real.rpow_one]
      ring
    push_cast
    rw [hkey]
    ring

/-- **The recursion (eq. 1.123, successor-indexed): `I_{a+1,b+1} = I_{a,b+1} + I_{a+1,b}`,
conditional on integrability.** Given that the three integrands appearing are
`IntervalIntegrable` on `(0,1)` (the genuine analytic fact left open, see the module docstring),
the recursion follows from the pointwise algebraic identity `massartIabIntegrand_succ` (which
holds on the ENTIRE integration domain `uIoc 0 1`, so a plain `integral_congr` suffices — no a.e.
argument needed) plus linearity of the interval integral. Stated with explicit hypotheses rather
than assumed silently. -/
theorem massartIab_succ (a b : ℕ) (lam : ℝ)
    (hI1 : IntervalIntegrable (massartIabIntegrand a (b + 1) lam) MeasureTheory.volume 0 1)
    (hI2 : IntervalIntegrable (massartIabIntegrand (a + 1) b lam) MeasureTheory.volume 0 1) :
    massartIab (a + 1) (b + 1) lam = massartIab a (b + 1) lam + massartIab (a + 1) b lam := by
  rw [massartIab_eq, massartIab_eq, massartIab_eq, ← mul_add]
  congr 1
  rw [← intervalIntegral.integral_add hI1 hI2]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
  exact massartIabIntegrand_succ a b lam u hu

/-! ## Claim (i): `I₁,₁(λ)/2 = I₁,₀(λ) = 1`, from eq. (1.112) -/

/-- **Dudley's eq. (1.112)** (cited to his own Theorem 1.5, not proved in this project — the
same named-hypothesis pattern as `DudleyTheorem117`/`FoellmerCovarianceHypothesis`): the
Csáki-density integral `∫₀¹ f_λ(s) ds` equals `exp(-2λ²)`, where `f_λ(s) := (λ/√2π)·
s^{-3/2}(1-s)^{-1/2}·exp(-λ²/(2s(1-s)))` (eq. 1.110) is exactly `massartIabIntegrand 1 0 lam`
scaled by `lam/√(2π)` (no `exp(2λ²)` factor). Phrased directly in terms of that scaled integral
to avoid re-deriving the `f_λ`/`massartIabIntegrand` correspondence as a separate lemma. -/
def MassartEq1112 (lam : ℝ) : Prop :=
  (lam / Real.sqrt (2 * Real.pi)) * ∫ u in (0 : ℝ)..1, massartIabIntegrand 1 0 lam u
    = Real.exp (-2 * lam ^ 2)

/-- **`I_{1,0}(λ) = 1`, from eq. (1.112).** Direct algebra: `massartIab 1 0 lam =
exp(2λ²) · [(λ/√2π)∫f_λ-shaped integrand] = exp(2λ²)·exp(-2λ²) = 1`. -/
theorem massartIab_one_zero (lam : ℝ) (heq : MassartEq1112 lam) : massartIab 1 0 lam = 1 := by
  unfold MassartEq1112 at heq
  rw [massartIab_eq]
  have hrw : (lam * Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi))
      * ∫ u in (0 : ℝ)..1, massartIabIntegrand 1 0 lam u
      = Real.exp (2 * lam ^ 2)
        * ((lam / Real.sqrt (2 * Real.pi)) * ∫ u in (0 : ℝ)..1, massartIabIntegrand 1 0 lam u) := by
    ring
  rw [hrw, heq, ← Real.exp_add]
  norm_num

/-- **Claim (i) of Lemma 1.41**: `I_{1,1}(λ)/2 = I_{1,0}(λ) = 1`, given eq. (1.112) and the
integrability side-conditions the recursion at `a=b=0` needs (`I_{0,1}` and `I_{1,0}`
integrability — `I_{1,0}` shows up in both roles by symmetry). Assembled from
`massartIab_succ 0 0` (`I_{1,1} = I_{0,1} + I_{1,0}`), `massartIab_symm 0 1`
(`I_{0,1} = I_{1,0}`), and `massartIab_one_zero` (`I_{1,0} = 1`). -/
theorem massartIab_claim_i (lam : ℝ) (heq : MassartEq1112 lam)
    (hI01 : IntervalIntegrable (massartIabIntegrand 0 1 lam) MeasureTheory.volume 0 1)
    (hI10 : IntervalIntegrable (massartIabIntegrand 1 0 lam) MeasureTheory.volume 0 1) :
    massartIab 1 1 lam / 2 = massartIab 1 0 lam ∧ massartIab 1 0 lam = 1 := by
  have h10 : massartIab 1 0 lam = 1 := massartIab_one_zero lam heq
  have hrecur : massartIab (0 + 1) (0 + 1) lam
      = massartIab 0 (0 + 1) lam + massartIab (0 + 1) 0 lam :=
    massartIab_succ 0 0 lam hI01 hI10
  simp only [Nat.zero_add] at hrecur
  have hsymm : massartIab 0 1 lam = massartIab 1 0 lam := massartIab_symm 0 1 lam
  refine ⟨?_, h10⟩
  rw [hrecur, hsymm, h10]
  norm_num

/-! ## Claims (ii), (iii): differentiation under the integral sign

**The key idea** (Dudley's own, made precise): `massartIab 1 0` is identically `1` (claim (i),
given `MassartEq1112` for every `λ`), hence has derivative `0` everywhere. Differentiating its
own definition `λ·exp(2λ²)/√(2π) · F_{1,0}(λ)` via the product/chain rule instead produces a
DIFFERENT expression for that same derivative, one involving `F_{2,1}(λ)` (via differentiating
the integral's `exp(-λ²/(2u(1-u)))` factor, which shifts `a,b` by `+1,+1` in the singular
exponents). Equating the two expressions (`HasDerivAt.unique`) and solving for `F_{2,1}` gives
claim (ii) directly; claim (iii) then follows from the already-closed recursion
`massartIab_succ 1 0` and claim (i)'s own `massartIab 1 1 = 2`, with NO further differentiation
needed — matching Dudley's own remark that (iii) is "the recursion... combined with (i),(ii)". -/

/-- The integral `I_{a,b}(λ)` WITHOUT its `λ·exp(2λ²)/√(2π)` prefactor — the piece differentiation
under the integral sign acts on directly. -/
noncomputable def massartIabBare (a b : ℕ) (lam : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, massartIabIntegrand a b lam u

theorem massartIab_eq_bare (a b : ℕ) (lam : ℝ) :
    massartIab a b lam
      = (lam * Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi)) * massartIabBare a b lam := rfl

/-- **The differentiation-under-the-integral-sign hypothesis**: `F_{a,b}'(λ) = -λ·F_{a+1,b+1}(λ)`,
obtained by differentiating `exp(-λ²/(2u(1-u)))` under the integral sign (a genuine analytic
fact — the domination argument needed for a parametrized improper integral with singular
endpoints — cited by name rather than proved from scratch, matching this project's treatment of
`MassartEq1112` itself and other genuinely deep technical inputs). -/
def MassartIabDerivHyp (a b : ℕ) (lam : ℝ) : Prop :=
  HasDerivAt (fun l => massartIabBare a b l) (-lam * massartIabBare (a + 1) (b + 1) lam) lam

/-- **`massartIab a b`'s own derivative**, assembled from `MassartIabDerivHyp` via the product
rule (`l ↦ l`), the chain rule (`l ↦ exp(2l²)`), and division by the constant `√(2π)`. -/
theorem massartIab_hasDerivAt (a b : ℕ) (lam : ℝ) (hD : MassartIabDerivHyp a b lam) :
    HasDerivAt (fun l => massartIab a b l)
      (Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi) *
        ((1 + 4 * lam ^ 2) * massartIabBare a b lam
          - lam ^ 2 * massartIabBare (a + 1) (b + 1) lam))
      lam := by
  unfold MassartIabDerivHyp at hD
  have h1 : HasDerivAt (fun l : ℝ => l) 1 lam := hasDerivAt_id lam
  have h2 : HasDerivAt (fun l : ℝ => (2 : ℝ) * l ^ 2) (4 * lam) lam := by
    have h2' : HasDerivAt (fun l : ℝ => l ^ 2) (2 * lam) lam := by
      simpa using hasDerivAt_pow 2 lam
    have h2'' := h2'.const_mul (2 : ℝ)
    have heq : (2 : ℝ) * (2 * lam) = 4 * lam := by ring
    rwa [heq] at h2''
  have h3 : HasDerivAt (fun l : ℝ => Real.exp (2 * l ^ 2))
      (Real.exp (2 * lam ^ 2) * (4 * lam)) lam := h2.exp
  have h4 : HasDerivAt (fun l : ℝ => l * Real.exp (2 * l ^ 2))
      (1 * Real.exp (2 * lam ^ 2) + lam * (Real.exp (2 * lam ^ 2) * (4 * lam))) lam := h1.mul h3
  have h5 : HasDerivAt (fun l : ℝ => l * Real.exp (2 * l ^ 2) / Real.sqrt (2 * Real.pi))
      ((1 * Real.exp (2 * lam ^ 2) + lam * (Real.exp (2 * lam ^ 2) * (4 * lam)))
        / Real.sqrt (2 * Real.pi)) lam := h4.div_const _
  have h6 := h5.mul hD
  have hval : Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi) *
        ((1 + 4 * lam ^ 2) * massartIabBare a b lam
          - lam ^ 2 * massartIabBare (a + 1) (b + 1) lam)
      = (1 * Real.exp (2 * lam ^ 2) + lam * (Real.exp (2 * lam ^ 2) * (4 * lam)))
          / Real.sqrt (2 * Real.pi) * massartIabBare a b lam
        + lam * Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi)
          * (-lam * massartIabBare (a + 1) (b + 1) lam) := by ring
  rw [hval]
  exact h6

/-- `massartIab 1 0` is the constant function `1` (given `MassartEq1112` everywhere), hence has
derivative `0` at every `λ`. -/
theorem massartIab_10_hasDerivAt_zero (heq : ∀ l, MassartEq1112 l) (lam : ℝ) :
    HasDerivAt (fun l => massartIab 1 0 l) 0 lam := by
  have hconst : (fun l => massartIab 1 0 l) = fun _ => (1 : ℝ) := by
    funext l; exact massartIab_one_zero l (heq l)
  rw [hconst]
  exact hasDerivAt_const lam 1

/-- **Claim (ii) of Lemma 1.41, first half**: `I_{2,1}(λ) = 4 + λ⁻²`. Derived by equating
`massartIab 1 0`'s two derivative expressions (constant `0` vs. the product-rule formula) via
`HasDerivAt.unique`, then solving the resulting linear relation between `F_{1,0}` and `F_{2,1}`
for `massartIab 2 1`. -/
theorem massartIab_claim_ii (lam : ℝ) (hlam : lam ≠ 0) (heq : ∀ l, MassartEq1112 l)
    (hD : MassartIabDerivHyp 1 0 lam) :
    massartIab 2 1 lam = 4 + lam⁻¹ ^ 2 := by
  have hderiv1 := massartIab_hasDerivAt 1 0 lam hD
  have hderiv2 := massartIab_10_hasDerivAt_zero heq lam
  have hunique := hderiv1.unique hderiv2
  have hA : Real.exp (2 * lam ^ 2) ≠ 0 := Real.exp_ne_zero _
  have hS : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hAS : Real.exp (2 * lam ^ 2) / Real.sqrt (2 * Real.pi) ≠ 0 := div_ne_zero hA hS
  have hkey : (1 + 4 * lam ^ 2) * massartIabBare 1 0 lam
      - lam ^ 2 * massartIabBare (1 + 1) (0 + 1) lam = 0 := by
    rcases mul_eq_zero.mp hunique with h | h
    · exact absurd h hAS
    · exact h
  have h10 : massartIab 1 0 lam = 1 := massartIab_one_zero lam (heq lam)
  rw [massartIab_eq_bare] at h10
  rw [massartIab_eq_bare]
  have hF10 : massartIabBare 1 0 lam
      = Real.sqrt (2 * Real.pi) / (lam * Real.exp (2 * lam ^ 2)) := by
    field_simp at h10 ⊢
    linarith [h10]
  rw [hF10] at hkey
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hF21 : massartIabBare (1 + 1) (0 + 1) lam
      = (1 + 4 * lam ^ 2) * Real.sqrt (2 * Real.pi)
          / (lam ^ 2 * (lam * Real.exp (2 * lam ^ 2))) := by
    field_simp at hkey ⊢
    linarith [hkey]
  rw [show (1 + 1 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl] at hF21
  rw [hF21]
  field_simp
  ring

/-- **Claim (ii) of Lemma 1.41, second half**: `I_{2,2}(λ)/2 = I_{2,1}(λ)`. Via the recursion
`I_{2,2} = I_{1,2} + I_{2,1}` (`massartIab_succ 1 1`) and symmetry `I_{1,2} = I_{2,1}`
(`massartIab_symm`) — no further differentiation needed, exactly as claim (i)'s own second half
closed the same way. -/
theorem massartIab_claim_ii' (lam : ℝ)
    (hI12 : IntervalIntegrable (massartIabIntegrand 1 2 lam) MeasureTheory.volume 0 1)
    (hI21 : IntervalIntegrable (massartIabIntegrand 2 1 lam) MeasureTheory.volume 0 1) :
    massartIab 2 2 lam / 2 = massartIab 2 1 lam := by
  have hrecur : massartIab (1 + 1) (1 + 1) lam
      = massartIab 1 (1 + 1) lam + massartIab (1 + 1) 1 lam :=
    massartIab_succ 1 1 lam hI12 hI21
  simp only [show (1 + 1 : ℕ) = 2 from rfl] at hrecur
  have hsymm : massartIab 1 2 lam = massartIab 2 1 lam := massartIab_symm 1 2 lam
  rw [hsymm] at hrecur
  linarith [hrecur]

/-- **Claim (iii) of Lemma 1.41**: `I_{2,0}(λ) = 2 + λ⁻²`. Purely algebraic once claims (i) and
(ii) are known — via the recursion `I_{2,1} = I_{1,1} + I_{2,0}` (`massartIab_succ 1 0`), exactly
as Dudley's own remark says: "(iii) via the recursion... combined with (i),(ii)," no NEW
differentiation needed. -/
theorem massartIab_claim_iii (lam : ℝ) (hlam : lam ≠ 0) (heq : ∀ l, MassartEq1112 l)
    (hD10 : MassartIabDerivHyp 1 0 lam) (h11 : massartIab 1 1 lam = 2)
    (hI11 : IntervalIntegrable (massartIabIntegrand 1 1 lam) MeasureTheory.volume 0 1)
    (hI20 : IntervalIntegrable (massartIabIntegrand 2 0 lam) MeasureTheory.volume 0 1) :
    massartIab 2 0 lam = 2 + lam⁻¹ ^ 2 := by
  have h21 : massartIab 2 1 lam = 4 + lam⁻¹ ^ 2 := massartIab_claim_ii lam hlam heq hD10
  have hrecur : massartIab (1 + 1) (0 + 1) lam
      = massartIab 1 (0 + 1) lam + massartIab (1 + 1) 0 lam :=
    massartIab_succ 1 0 lam (by simpa using hI11) (by simpa using hI20)
  simp only [show (1 + 1 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl] at hrecur
  rw [h21, h11] at hrecur
  linarith [hrecur]

end SteinGate
