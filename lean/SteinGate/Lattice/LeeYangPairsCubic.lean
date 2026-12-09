/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, Layer C for dependent fields — sharp-rate capstone for conjugate-pair laws

`lean/SteinGate/LeeYangCubic.lean` proved the drifted cubic center envelope (LPRS
Lemma 3.11) and the sharp `|F|⁻¹` capstone for the iid Bernoulli /
real-nonnegative-root case. This file extends obligation #7 to **genuinely
dependent** fields — Lee–Yang laws whose root factorization is entirely
**conjugate pairs** `λ = a + bi` (`a ≥ 0`), the case `LeeYangPairs.lean` left
open . The capstone is **`dependentPairs_sharp_lclt`**, conditional on a
bounded variance/magnitude ratio `V_total ≤ M·W_total` (see below for why that
hypothesis is needed); real Lee–Yang roots are not treated here since a
real-root factor is definitionally iid Bernoulli occupancy (`λ = (1-p)/p`),
already covered by `LeeYangIID`/`LeeYangCubic`, and combining pairs with real
roots is a routine mechanical extension of the same telescoping technique.

## The rate-constant mismatch and its resolution

A conjugate pair's true variance `V = 2a/D + 4b²/D²` (`D = |λ+1|²`) strictly
exceeds its Lee–Yang magnitude constant `W = 2a/D`
(`leeYang_pairs_charFun_magnitude_le`'s quantity) whenever `b ≠ 0` — they
coincide only for real roots (`b = 0`). The comparison Gaussian's variance is
forced to be the TRUE `V` (else the center envelope isn't even cubic near
`t = 0`), while the telescoping "recover full envelope" argument's
exponential *decay rate* is forced to be the *magnitude* `W` (the only rate
Layer A's `hmag` can prove). This makes the drifted cubic envelope's prefactor
(`V_total`) and decay rate (`W_total`) genuinely different constants for a
mixture of non-real pairs — `V_total ≥ W_total` always, with equality iff
every pair is degenerate (`b = 0`). The capstone assumes a user-supplied
bound `V_total ≤ M·W_total` (`M ≥ 1`) to weaken the cubic prefactor down to
`M·W_total`, restoring the matching-`W` shape `leeYang_center_gaussian_integral_le`
needs and giving the sharp `O(M/W_total) = O(|F|⁻¹)` rate. `M = 1` recovers
the iid rate exactly (real-root-only case, `V_total = W_total`).

## The per-pair three-point law

The paired factor `(λ+e^{it})(λ̄+e^{it})/((λ+1)(λ̄+1))` is the characteristic
function of a three-point law `Y ∈ {0,1,2}` with weights `q₀ = (a²+b²)/D`,
`q₁ = 2a/D`, `q₂ = 1/D` (`D = (a+1)²+b²`). Its mean and variance are
`μ = q₁+2q₂` and `V = q₁+4q₂-μ²`; both are needed for the comparison Gaussian
`ĝ(t) = exp(iμt - Vt²/2)` (the TRUE variance, not the smaller Lee–Yang
magnitude constant `2a/D` of `leeYang_pairs_charFun_magnitude_le` — those two
constants coincide for real roots but not for genuine complex pairs, since
`V = 2a/D + 4b²/D² ≥ 2a/D`).

The cubic remainder bound below is proved by the **same centered-bracket
technique** as the Bernoulli case (`norm_bernoulliFactor_sub_gaussFactor_le`),
generalized from two support points to three: `leeYangPairFactor - pairGaussFactor =
e^{iμt}·B`, `B = Σ_k q_k·e^{i(k-μ)t} - e^{-Vt²/2}`, and every term of `B`
carries a factor of `V` because `Σ_k q_k(k-μ) = 0` and `Σ_k q_k(k-μ)² = V` by
construction (a general "Edgeworth cubic remainder" argument for a bounded,
mean-zero, variance-`V` random variable, rather than the Bernoulli proof's
sharper, hand-tuned third-moment cancellation).

**Reference.** Lebowitz, Pittel, Ruelle, Speer (2016), *J. Combin. Theory A*
**141**, 147–183, Lemma 3.11.
-/
import Mathlib
import SteinGate.Lattice.LeeYangPairs
import SteinGate.Lattice.LeeYangCubic

namespace SteinGate

open Real MeasureTheory
open scoped ComplexConjugate

/-! ## The per-pair three-point law: definitions -/

/-- `D = (a+1)² + b²` — the common denominator `|λ+1|²` for `λ = a+bi`. -/
noncomputable def pairD (a b : ℝ) : ℝ := (a + 1) ^ 2 + b ^ 2

theorem pairD_pos (a b : ℝ) (ha : 0 ≤ a) : 0 < pairD a b := by
  unfold pairD; positivity

/-- `q₀ = (a²+b²)/D` — the weight at `Y = 0`. -/
noncomputable def pairQ0 (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) / pairD a b

/-- `q₁ = 2a/D` — the weight at `Y = 1`. -/
noncomputable def pairQ1 (a b : ℝ) : ℝ := 2 * a / pairD a b

/-- `q₂ = 1/D` — the weight at `Y = 2`. -/
noncomputable def pairQ2 (a b : ℝ) : ℝ := 1 / pairD a b

theorem pairQ0_nonneg (a b : ℝ) (ha : 0 ≤ a) : 0 ≤ pairQ0 a b :=
  div_nonneg (by positivity) (pairD_pos a b ha).le

theorem pairQ1_nonneg (a b : ℝ) (ha : 0 ≤ a) : 0 ≤ pairQ1 a b :=
  div_nonneg (by positivity) (pairD_pos a b ha).le

theorem pairQ2_nonneg (a b : ℝ) (ha : 0 ≤ a) : 0 ≤ pairQ2 a b :=
  div_nonneg (by positivity) (pairD_pos a b ha).le

/-- The three weights sum to `1`: `q₀+q₁+q₂ = ((a+1)²+b²)/D = 1`. -/
theorem pairQ_sum (a b : ℝ) (ha : 0 ≤ a) :
    pairQ0 a b + pairQ1 a b + pairQ2 a b = 1 := by
  unfold pairQ0 pairQ1 pairQ2 pairD
  have hD : (0:ℝ) < (a + 1) ^ 2 + b ^ 2 := pairD_pos a b ha
  field_simp
  ring

/-- `μ = q₁ + 2q₂` — the mean of the three-point law. -/
noncomputable def pairMean (a b : ℝ) : ℝ := pairQ1 a b + 2 * pairQ2 a b

/-- `V = q₁ + 4q₂ - μ²` — the variance of the three-point law. -/
noncomputable def pairVar (a b : ℝ) : ℝ := pairQ1 a b + 4 * pairQ2 a b - (pairMean a b) ^ 2

theorem pairVar_nonneg (a b : ℝ) (ha : 0 ≤ a) : 0 ≤ pairVar a b := by
  -- V = E[Y²] - E[Y]² ≥ 0, the standard variance-nonnegativity fact for a
  -- three-point law: q₀·(0-μ)² + q₁·(1-μ)² + q₂·(2-μ)² = V (expand and use
  -- q₀+q₁+q₂=1), and each summand is a nonnegative weight times a square.
  have hsum := pairQ_sum a b ha
  have hq0 := pairQ0_nonneg a b ha
  have hq1 := pairQ1_nonneg a b ha
  have hq2 := pairQ2_nonneg a b ha
  unfold pairVar pairMean
  nlinarith [sq_nonneg (pairQ0 a b * (0 - (pairQ1 a b + 2 * pairQ2 a b))),
    mul_nonneg hq0 (sq_nonneg (0 - (pairQ1 a b + 2 * pairQ2 a b))),
    mul_nonneg hq1 (sq_nonneg (1 - (pairQ1 a b + 2 * pairQ2 a b))),
    mul_nonneg hq2 (sq_nonneg (2 - (pairQ1 a b + 2 * pairQ2 a b))), hsum]

/-- **Popoviciu bound.** *`V ≤ 1`* — any random variable supported on `[0,2]`
has variance at most `(2-0)²/4 = 1`. -/
theorem pairVar_le_one (a b : ℝ) (ha : 0 ≤ a) : pairVar a b ≤ 1 := by
  have hsum := pairQ_sum a b ha
  have hq0 := pairQ0_nonneg a b ha
  have hq1 := pairQ1_nonneg a b ha
  have hq2 := pairQ2_nonneg a b ha
  unfold pairVar pairMean
  nlinarith [mul_nonneg hq0 hq2, mul_nonneg hq0 hq1, mul_nonneg hq1 hq2,
    sq_nonneg (pairQ0 a b - pairQ2 a b), sq_nonneg (pairQ1 a b - 1),
    mul_nonneg (mul_nonneg hq0 hq1) hq2]

/-! ## The per-pair characteristic function and Gaussian target -/

/-- **Per-pair CF factor**, in three-point form: `leeYangPairFactor a b t = q₀ + q₁·e^{it} + q₂·e^{2it}`.
Equals the original Lee–Yang ratio `(λ+e^{it})(λ̄+e^{it})/((λ+1)(λ̄+1))` for `λ = a+bi`
(`pairFactor_eq_ratio` below). -/
noncomputable def leeYangPairFactor (a b t : ℝ) : ℂ :=
  (pairQ0 a b : ℂ) + (pairQ1 a b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    + (pairQ2 a b : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)

/-- **Per-pair drifted-Gaussian factor** `g(t) = exp(iμt − Vt²/2)`, using the pair's TRUE mean
`μ = pairMean a b` and TRUE variance `V = pairVar a b` (not the smaller Lee–Yang magnitude
constant `2a/D`). -/
noncomputable def pairGaussFactor (a b t : ℝ) : ℂ :=
  Complex.exp ((pairMean a b : ℂ) * (t : ℂ) * Complex.I - (pairVar a b : ℂ) * (t : ℂ) ^ 2 / 2)

/-- `‖pairGaussFactor a b t‖ = exp(−V·t²/2)` (the drift is unimodular). -/
theorem norm_pairGaussFactor (a b t : ℝ) :
    ‖pairGaussFactor a b t‖ = Real.exp (-(pairVar a b) * t ^ 2 / 2) := by
  rw [pairGaussFactor, Complex.norm_exp]
  congr 1
  rw [show (pairMean a b : ℂ) * (t : ℂ) * Complex.I - (pairVar a b : ℂ) * (t : ℂ) ^ 2 / 2
      = ((pairMean a b * t : ℝ) : ℂ) * Complex.I
        + (((-(pairVar a b) * t ^ 2 / 2 : ℝ)) : ℂ) by push_cast; ring]
  rw [Complex.add_re, Complex.ofReal_re]
  simp

/-- **The three-point form matches the original Lee–Yang ratio.** *For `λ = a+bi`, `a ≥ 0`:*
`leeYangPairFactor a b t = (λ+e^{it})(λ̄+e^{it}) / ((λ+1)(λ̄+1))`. -/
theorem pairFactor_eq_ratio (a b t : ℝ) (ha : 0 ≤ a) :
    leeYangPairFactor a b t
      = (((a : ℂ) + (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I))
          * ((a : ℂ) - (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I)))
        / (((a : ℂ) + (b : ℂ) * Complex.I + 1) * ((a : ℂ) - (b : ℂ) * Complex.I + 1)) := by
  have hD : (pairD a b : ℂ) ≠ 0 := by
    exact_mod_cast (pairD_pos a b ha).ne'
  have hden : ((a : ℂ) + (b : ℂ) * Complex.I + 1) * ((a : ℂ) - (b : ℂ) * Complex.I + 1)
      = (pairD a b : ℂ) := by
    rw [pairD]; push_cast
    linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
  rw [hden, leeYangPairFactor, pairQ0, pairQ1, pairQ2]
  have hexp2 : Complex.exp (2 * (t : ℂ) * Complex.I)
      = Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; ring_nf
  have hnum : ((a : ℂ) + (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I))
      * ((a : ℂ) - (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I))
      = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((2 * a : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
        + Complex.exp (2 * (t : ℂ) * Complex.I) := by
    rw [hexp2]
    push_cast
    linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
  rw [hnum]
  push_cast
  field_simp

/-! ## The per-pair cubic remainder estimate (the analytic crux) -/

theorem pairMean_mem_Icc (a b : ℝ) (ha : 0 ≤ a) : pairMean a b ∈ Set.Icc (0 : ℝ) 2 := by
  have hsum := pairQ_sum a b ha
  have hq1 := pairQ1_nonneg a b ha
  have hq2 := pairQ2_nonneg a b ha
  have hq0 := pairQ0_nonneg a b ha
  constructor
  · unfold pairMean; linarith
  · unfold pairMean; linarith

/-- **Variance-sum identity.** *`q₀·μ² + q₁·(1-μ)² + q₂·(2-μ)² = V`* — the second-moment
expansion of the variance about the three support points `0,1,2`, using `q₀+q₁+q₂=1`. -/
theorem pairQ_sq_shift_sum (a b : ℝ) (ha : 0 ≤ a) :
    pairQ0 a b * (pairMean a b) ^ 2 + pairQ1 a b * (1 - pairMean a b) ^ 2
      + pairQ2 a b * (2 - pairMean a b) ^ 2 = pairVar a b := by
  have hsum := pairQ_sum a b ha
  unfold pairVar pairMean
  nlinarith [hsum]

set_option maxHeartbeats 1200000 in
-- the per-pair cubic estimate's algebraic rewrites over the complex pair factor are expensive
/-- **Per-pair cubic remainder estimate.** *For `λ = a+bi` (`a ≥ 0`) and `|t| ≤ 1`,*
`‖leeYangPairFactor a b t − pairGaussFactor a b t‖ ≤ V·|t|³`, *where `V = pairVar a b` is the TRUE
variance of the pair's three-point law.* This is the pair analogue of
`norm_bernoulliFactor_sub_gaussFactor_le`, proved by the same centered-bracket technique
generalized from two support points to three: `leeYangPairFactor − pairGaussFactor = e^{iμt}·B` with
`B = Σ_{k=0}^{2} q_k·e^{i(k−μ)t} − e^{−Vt²/2}`; every term of `B` carries a factor of `V` because
`Σ_k q_k(k−μ) = 0` and `Σ_k q_k(k−μ)² = V` (`pairQ_sq_shift_sum`), a general Edgeworth-type cubic
remainder for a bounded (support `⊆ [0,2]`), mean-zero-after-centering, variance-`V` law — looser
than the Bernoulli proof's hand-tuned sharp coefficient, but uniform in `(a,b)`. -/
theorem norm_pairFactor_sub_pairGaussFactor_le (a b t : ℝ) (ha : 0 ≤ a) (ht : |t| ≤ 1) :
    ‖leeYangPairFactor a b t - pairGaussFactor a b t‖ ≤ pairVar a b * |t| ^ 3 := by
  have htnn : (0 : ℝ) ≤ |t| := abs_nonneg t
  set q0 := pairQ0 a b with hq0d
  set q1 := pairQ1 a b with hq1d
  set q2 := pairQ2 a b with hq2d
  set μ := pairMean a b with hμd
  set V := pairVar a b with hVd
  have hq0 : 0 ≤ q0 := pairQ0_nonneg a b ha
  have hq1 : 0 ≤ q1 := pairQ1_nonneg a b ha
  have hq2 : 0 ≤ q2 := pairQ2_nonneg a b ha
  have hsum : q0 + q1 + q2 = 1 := pairQ_sum a b ha
  have hVnn : 0 ≤ V := pairVar_nonneg a b ha
  have hVle1 : V ≤ 1 := pairVar_le_one a b ha
  have hμ0 : 0 ≤ μ := (pairMean_mem_Icc a b ha).1
  have hμ2 : μ ≤ 2 := (pairMean_mem_Icc a b ha).2
  have hVeq : q0 * μ ^ 2 + q1 * (1 - μ) ^ 2 + q2 * (2 - μ) ^ 2 = V := pairQ_sq_shift_sum a b ha
  have hμeq : μ = q1 + 2 * q2 := rfl
  -- shift bounds |shift_k| ≤ 2
  have hs0 : |(-μ)| ≤ 2 := by rw [abs_neg, abs_of_nonneg hμ0]; linarith
  have hs1 : |(1 - μ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hs2 : |(2 - μ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  -- (1) factorization: leeYangPairFactor - pairGaussFactor = e^{iμt}·B
  set B : ℂ := (q0 : ℂ) * Complex.exp ((↑(-μ) : ℂ) * (t : ℂ) * Complex.I)
      + (q1 : ℂ) * Complex.exp ((↑(1 - μ) : ℂ) * (t : ℂ) * Complex.I)
      + (q2 : ℂ) * Complex.exp ((↑(2 - μ) : ℂ) * (t : ℂ) * Complex.I)
      - (↑(Real.exp (-V * t ^ 2 / 2)) : ℂ) with hBd
  have he0 : Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
      * Complex.exp ((↑(-μ) : ℂ) * (t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add,
      show (μ : ℂ) * (t : ℂ) * Complex.I + (↑(-μ) : ℂ) * (t : ℂ) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
  have he1 : Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
      * Complex.exp ((↑(1 - μ) : ℂ) * (t : ℂ) * Complex.I)
      = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
      * Complex.exp ((↑(2 - μ) : ℂ) * (t : ℂ) * Complex.I)
      = Complex.exp (2 * (t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heE : Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
      * (↑(Real.exp (-V * t ^ 2 / 2)) : ℂ) = pairGaussFactor a b t := by
    rw [pairGaussFactor, ← hμd, ← hVd, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfact : leeYangPairFactor a b t - pairGaussFactor a b t
      = Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I) * B := by
    rw [hBd, mul_sub, mul_add, mul_add,
      show Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I) * ((q0 : ℂ)
            * Complex.exp ((↑(-μ) : ℂ) * (t : ℂ) * Complex.I))
          = (q0 : ℂ) * (Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
            * Complex.exp ((↑(-μ) : ℂ) * (t : ℂ) * Complex.I)) by ring,
      show Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I) * ((q1 : ℂ)
            * Complex.exp ((↑(1 - μ) : ℂ) * (t : ℂ) * Complex.I))
          = (q1 : ℂ) * (Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
            * Complex.exp ((↑(1 - μ) : ℂ) * (t : ℂ) * Complex.I)) by ring,
      show Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I) * ((q2 : ℂ)
            * Complex.exp ((↑(2 - μ) : ℂ) * (t : ℂ) * Complex.I))
          = (q2 : ℂ) * (Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)
            * Complex.exp ((↑(2 - μ) : ℂ) * (t : ℂ) * Complex.I)) by ring,
      he0, he1, he2, heE, leeYangPairFactor, hq0d, hq1d, hq2d]
    ring
  have hnormμ : ‖Complex.exp ((μ : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
    rw [show (μ : ℂ) * (t : ℂ) * Complex.I = ((μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hfact, norm_mul, hnormμ, one_mul]
  -- (2) centered-bracket decomposition of B
  have hBre : B = (q0 : ℂ) * (Complex.exp (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
        - (1 + ((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
            + (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
      + (q1 : ℂ) * (Complex.exp (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
        - (1 + ((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
            + (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
      + (q2 : ℂ) * (Complex.exp (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
        - (1 + ((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
            + (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
      - ((((Real.exp (-V * t ^ 2 / 2) - 1 + V * t ^ 2 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hBd]
    have hlinR : q0 * (-μ) + q1 * (1 - μ) + q2 * (2 - μ) = 0 := by
      rw [hμeq]; nlinarith [hsum]
    have hlin : (q0 : ℂ) * (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
        + (q1 : ℂ) * (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
        + (q2 : ℂ) * (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) = 0 := by
      rw [show (q0 : ℂ) * (((-μ : ℝ) : ℂ) * (t:ℂ) * Complex.I)
            + (q1:ℂ) * (((1-μ:ℝ):ℂ) * (t:ℂ) * Complex.I)
            + (q2:ℂ) * (((2-μ:ℝ):ℂ) * (t:ℂ) * Complex.I)
          = ((q0 * (-μ) + q1 * (1-μ) + q2 * (2-μ) : ℝ) : ℂ) * (t:ℂ) * Complex.I by
          push_cast; ring]
      rw [hlinR]; push_cast; ring
    have hquad : (q0 : ℂ) * (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
        + (q1 : ℂ) * (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
        + (q2 : ℂ) * (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
        = ((-V * t ^ 2 : ℝ) : ℂ) := by
      have hsq : (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
          = ((μ ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1) := by
        rw [show (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
            = (((-μ * t) ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 by push_cast; ring,
          Complex.I_sq]
        push_cast; ring
      have hsq1 : (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
          = (((1 - μ) ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1) := by
        rw [show (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
            = ((((1 - μ) * t) ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 by push_cast; ring,
          Complex.I_sq]
        push_cast; ring
      have hsq2 : (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
          = (((2 - μ) ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1) := by
        rw [show (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2
            = ((((2 - μ) * t) ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 by push_cast; ring,
          Complex.I_sq]
        push_cast; ring
      rw [hsq, hsq1, hsq2]
      have hVsum : q0 * (μ ^ 2 * t ^ 2) + q1 * ((1 - μ) ^ 2 * t ^ 2) + q2 * ((2 - μ) ^ 2 * t ^ 2)
          = V * t ^ 2 := by nlinarith [hVeq]
      rw [show (q0 : ℂ) * (((μ ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1))
            + (q1 : ℂ) * ((((1 - μ) ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1))
            + (q2 : ℂ) * ((((2 - μ) ^ 2 * t ^ 2 : ℝ) : ℂ) * (-1))
          = -((q0 * (μ ^ 2 * t ^ 2) + q1 * ((1 - μ) ^ 2 * t ^ 2)
              + q2 * ((2 - μ) ^ 2 * t ^ 2) : ℝ) : ℂ) by push_cast; ring]
      rw [hVsum]; push_cast; ring
    have hexpsum : (q0 : ℂ) + (q1 : ℂ) + (q2 : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, hsum]; norm_num
    linear_combination (norm := (push_cast; ring)) hexpsum + hlin + hquad / 2
  rw [hBre]
  -- (3) per-shift cubic remainder bound (Complex.exp_bound', n = 3)
  have hrem : ∀ s : ℝ, |s| ≤ 2 →
      ‖Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I)
          - (1 + (s : ℂ) * (t : ℂ) * Complex.I + ((s : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2)‖
        ≤ |s| ^ 3 * |t| ^ 3 / 3 := by
    intro s hs
    have hxn : ‖(s : ℂ) * (t : ℂ) * Complex.I‖ = |s| * |t| := by
      rw [show (s : ℂ) * (t : ℂ) * Complex.I = ((s * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hle : ‖(s : ℂ) * (t : ℂ) * Complex.I‖ / ((3 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [hxn, show ((3 : ℕ).succ : ℝ) = 4 by norm_num,
        div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hs, ht, abs_nonneg s, abs_nonneg t]
    have h := Complex.exp_bound' (x := (s : ℂ) * (t : ℂ) * Complex.I) (n := 3) hle
    rw [sum_range_three_div_factorial] at h
    refine h.trans (le_of_eq ?_)
    rw [hxn, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
    ring
  have hrem0 := hrem (-μ) hs0
  have hrem1 := hrem (1 - μ) hs1
  have hrem2 := hrem (2 - μ) hs2
  -- (4) triangle inequality over the three-term sum
  have hstep1 : ‖(q0 : ℂ) * (Complex.exp (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q1 : ℂ) * (Complex.exp (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q2 : ℂ) * (Complex.exp (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))‖
      ≤ q0 * (|(-μ)| ^ 3 * |t| ^ 3 / 3) + q1 * (|(1 - μ)| ^ 3 * |t| ^ 3 / 3)
        + q2 * (|(2 - μ)| ^ 3 * |t| ^ 3 / 3) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_left hrem0 hq0
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq1]
      exact mul_le_mul_of_nonneg_left hrem1 hq1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq2]
      exact mul_le_mul_of_nonneg_left hrem2 hq2
  -- (5) the quadratic-form bound collapses to 2V (each |shift| ≤ 2)
  have hquadform : q0 * (|(-μ)| ^ 3 * |t| ^ 3 / 3) + q1 * (|(1 - μ)| ^ 3 * |t| ^ 3 / 3)
      + q2 * (|(2 - μ)| ^ 3 * |t| ^ 3 / 3) ≤ 2 * V * |t| ^ 3 / 3 := by
    have habscube : ∀ x : ℝ, |x| ≤ 2 → |x| ^ 3 ≤ 2 * x ^ 2 := by
      intro x hx
      rw [show |x| ^ 3 = x ^ 2 * |x| by rw [← sq_abs]; ring]
      nlinarith [hx, sq_nonneg x]
    have hb0 : |(-μ)| ^ 3 ≤ 2 * μ ^ 2 := by
      have := habscube (-μ) hs0; rwa [neg_sq] at this
    have hb1 : |(1 - μ)| ^ 3 ≤ 2 * (1 - μ) ^ 2 := habscube (1 - μ) hs1
    have hb2 : |(2 - μ)| ^ 3 ≤ 2 * (2 - μ) ^ 2 := habscube (2 - μ) hs2
    have ht3 : (0 : ℝ) ≤ |t| ^ 3 := by positivity
    calc q0 * (|(-μ)| ^ 3 * |t| ^ 3 / 3) + q1 * (|(1 - μ)| ^ 3 * |t| ^ 3 / 3)
          + q2 * (|(2 - μ)| ^ 3 * |t| ^ 3 / 3)
        ≤ q0 * (2 * μ ^ 2 * |t| ^ 3 / 3) + q1 * (2 * (1 - μ) ^ 2 * |t| ^ 3 / 3)
          + q2 * (2 * (2 - μ) ^ 2 * |t| ^ 3 / 3) := by
          gcongr
      _ = 2 * (q0 * μ ^ 2 + q1 * (1 - μ) ^ 2 + q2 * (2 - μ) ^ 2) * |t| ^ 3 / 3 := by ring
      _ = 2 * V * |t| ^ 3 / 3 := by rw [hVeq]
  -- (6) the second-order Gaussian remainder is O(V·|t|³) too
  have hExpTail : |Real.exp (-V * t ^ 2 / 2) - 1 + V * t ^ 2 / 2| ≤ 3 * V * |t| ^ 3 / 16 := by
    have hVt2 : |(-V * t ^ 2 / 2)| ≤ 1 := by
      rw [show (-V * t ^ 2 / 2 : ℝ) = -(V * t ^ 2 / 2) by ring, abs_neg,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ V * t ^ 2 / 2)]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht, abs_nonneg t, sq_abs t]
      nlinarith [hVle1, ht2, hVnn]
    have h := Real.exp_bound hVt2 (n := 2) (by norm_num)
    have hsum2 : ∑ m ∈ Finset.range 2, (-V * t ^ 2 / 2) ^ m / (m.factorial : ℝ)
        = 1 - V * t ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one]; ring
    rw [hsum2] at h
    have heq : Real.exp (-V * t ^ 2 / 2) - (1 - V * t ^ 2 / 2)
        = Real.exp (-V * t ^ 2 / 2) - 1 + V * t ^ 2 / 2 := by ring
    rw [heq] at h
    refine h.trans ?_
    have ht4 : t ^ 4 ≤ |t| ^ 3 := by
      have h1 : |t| ^ 4 ≤ |t| ^ 3 := by
        have hh : |t| ^ 3 * |t| ≤ |t| ^ 3 * 1 := by
          apply mul_le_mul_of_nonneg_left ht (by positivity)
        calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
          _ ≤ |t| ^ 3 * 1 := hh
          _ = |t| ^ 3 := by ring
      have ht4eq : t ^ 4 = |t| ^ 4 := by
        have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (|t| ^ 2) ^ 2 := by rw [h2]
          _ = |t| ^ 4 := by ring
      rw [ht4eq]; exact h1
    have hnn3 : (0:ℝ) ≤ |t| ^ 3 := by positivity
    calc |(-V * t ^ 2 / 2)| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * 2 : ℝ))
        = (3 / 4) * (V * t ^ 2 / 2) ^ 2 := by
          rw [show (-V * t ^ 2 / 2 : ℝ) = -(V * t ^ 2 / 2) by ring, abs_neg,
            abs_of_nonneg (by positivity : (0:ℝ) ≤ V * t ^ 2 / 2)]
          norm_num [Nat.factorial]; ring
      _ = 3 * V ^ 2 * t ^ 4 / 16 := by ring
      _ ≤ 3 * V * t ^ 4 / 16 := by
          nlinarith [hVle1, hVnn, sq_nonneg (t ^ 2),
            mul_nonneg (mul_nonneg hVnn (by linarith : (0:ℝ) ≤ 1 - V)) (sq_nonneg (t ^ 2))]
      _ ≤ 3 * V * |t| ^ 3 / 16 := by nlinarith [ht4, hVnn]
  -- (7) assemble
  calc ‖(q0 : ℂ) * (Complex.exp (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q1 : ℂ) * (Complex.exp (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q2 : ℂ) * (Complex.exp (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        - ((((Real.exp (-V * t ^ 2 / 2) - 1 + V * t ^ 2 / 2 : ℝ)) : ℝ) : ℂ)‖
      ≤ ‖(q0 : ℂ) * (Complex.exp (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((-μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q1 : ℂ) * (Complex.exp (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((1 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))
        + (q2 : ℂ) * (Complex.exp (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)
          - (1 + ((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I
              + (((2 - μ : ℝ) : ℂ) * (t : ℂ) * Complex.I) ^ 2 / 2))‖
        + ‖((((Real.exp (-V * t ^ 2 / 2) - 1 + V * t ^ 2 / 2 : ℝ)) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ (2 * V * |t| ^ 3 / 3) + 3 * V * |t| ^ 3 / 16 := by
        gcongr
        · exact hstep1.trans (le_of_eq rfl) |>.trans hquadform
        · rw [Complex.norm_real, Real.norm_eq_abs]; exact hExpTail
    _ ≤ V * |t| ^ 3 := by
        have ht3' : (0 : ℝ) ≤ |t| ^ 3 := by positivity
        nlinarith [hVnn, ht3']

/-! ## Assembly: the mixed telescoping envelope for a finite family of pairs

`W_pair = 2a/D` (`leeYang_pairs_charFun_magnitude_le`'s constant) and `V = pairVar a b`
(the true variance, used above) satisfy `W_pair ≤ V`, with equality only when `b = 0`
(a degenerate, not genuinely complex, pair). The telescoping "recover the full envelope"
argument of `LeeYangCubic.lean` goes through unchanged with this gap: the one-sided
magnitude product (`∏_{i<k}‖A_i‖`) uses `W_pair`, the one-sided Gaussian product
(`∏_{i>k}‖G_i‖`) uses the true `V` (since that IS `‖G_i‖`'s exponent), and
`W_pair ≤ V` plus `2/π² ≤ 1/2` makes the tail-side substitution `(2/π²)Σw ≤ (1/2)Σv`
valid — so the assembled envelope's *cubic prefactor* is `Σ V_k` (true total variance)
while its *exponential decay rate* is `Σ W_k` (Lee–Yang magnitude constant), genuinely
different constants for a mixture of non-real pairs. -/

/-- **`W` for a single pair.** `2a/D` — the Lee–Yang magnitude-bound constant
(`leeYang_pairs_charFun_magnitude_le`'s per-pair contribution), as opposed to `pairVar a b`
(the true variance). -/
noncomputable def pairW (a b : ℝ) : ℝ := 2 * a / pairD a b

theorem pairW_nonneg (a b : ℝ) (ha : 0 ≤ a) : 0 ≤ pairW a b :=
  div_nonneg (by positivity) (pairD_pos a b ha).le

/-- **`W_pair ≤ 1/2`.** *The magnitude constant of a single pair is at most `1/2`* (maximized
at `a = 1, b = 0`, the real-root boundary case). -/
theorem pairW_le_half (a b : ℝ) (ha : 0 ≤ a) : pairW a b ≤ 1 / 2 := by
  unfold pairW
  rw [div_le_iff₀ (pairD_pos a b ha)]
  unfold pairD
  nlinarith [sq_nonneg (a - 1), sq_nonneg b]

/-- **`W_pair ≤ V` (true variance).** *The Lee–Yang magnitude constant never exceeds the
pair's true variance*, with equality iff `b = 0`. -/
theorem pairW_le_pairVar (a b : ℝ) (ha : 0 ≤ a) : pairW a b ≤ pairVar a b := by
  have hD := pairD_pos a b ha
  have hDne : (a + 1) ^ 2 + b ^ 2 ≠ 0 := by unfold pairD at hD; exact hD.ne'
  have hid : pairVar a b - pairW a b = 4 * b ^ 2 / (pairD a b) ^ 2 := by
    unfold pairVar pairMean pairQ1 pairQ2 pairW pairD
    field_simp
    ring
  have hrhs : (0:ℝ) ≤ 4 * b ^ 2 / (pairD a b) ^ 2 := by positivity
  linarith [hid, hrhs]

/-- **Per-pair magnitude bound.** *`‖leeYangPairFactor a b t‖ ≤ exp(−(2/π²)·pairW a b·t²)` on `[−π,π]`.*
Restates `leeYang_pair_magSq_core` (via `pairFactor_eq_ratio`) as a single-pair magnitude
bound in the `leeYangPairFactor`/`pairW` vocabulary. -/
theorem norm_pairFactor_le (a b t : ℝ) (ha : 0 ≤ a) (ht : |t| ≤ π) :
    ‖leeYangPairFactor a b t‖ ≤ Real.exp (-(2 / π ^ 2) * pairW a b * t ^ 2) := by
  rw [pairFactor_eq_ratio a b t ha]
  have hcore := leeYang_pair_magSq_core a b t ha ht
  have hDnn : (0:ℝ) < pairD a b := pairD_pos a b ha
  set R := Real.exp (-(2 / π ^ 2) * pairW a b * t ^ 2) with hR
  have hRpos : 0 < R := Real.exp_pos _
  have hsq : ‖(((a : ℂ) + (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I))
        * ((a : ℂ) - (b : ℂ) * Complex.I + Complex.exp ((t : ℂ) * Complex.I)))
        / (((a : ℂ) + (b : ℂ) * Complex.I + 1) * ((a : ℂ) - (b : ℂ) * Complex.I + 1))‖ ^ 2
      ≤ R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul]
    rw [normSq_add_exp a b t, normSq_conj_add_exp a b t, normSq_add_one a b,
      normSq_conj_add_one a b]
    rw [hR, ← Real.exp_nat_mul]
    have : ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
          * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t))
        / (((a + 1) ^ 2 + b ^ 2) * ((a + 1) ^ 2 + b ^ 2))
        = ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
          * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t))
          / ((a + 1) ^ 2 + b ^ 2) ^ 2 := by
      rw [show ((a+1)^2+b^2)*((a+1)^2+b^2) = ((a+1)^2+b^2)^2 by ring]
    rw [this]
    calc ((a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t + 2 * b * Real.sin t)
          * (a ^ 2 + b ^ 2 + 1 + 2 * a * Real.cos t - 2 * b * Real.sin t))
          / ((a + 1) ^ 2 + b ^ 2) ^ 2
        ≤ Real.exp (-(4 / π ^ 2) * t ^ 2 * (2 * a / ((a + 1) ^ 2 + b ^ 2))) := hcore
      _ = Real.exp ((2:ℕ) * (-(2 / π ^ 2) * pairW a b * t ^ 2)) := by
          rw [pairW, pairD]; congr 1; push_cast; ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hRpos.le] at h1

set_option maxHeartbeats 1600000 in
-- assembling the telescoping product bound over the finite pair family elaborates several
-- nested `calc` chains
/-- **Assembled cubic envelope over a finite family of pairs.** *For pair parameters
`A k ≥ 0`, `B k` (`k < n`) and `|t| ≤ 1`,*
`‖∏_{k<n} leeYangPairFactor (A k) (B k) t − ∏_{k<n} pairGaussFactor (A k) (B k) t‖
  ≤ e^{1/2}·(∑_{k<n} pairVar (A k) (B k))·|t|³·e^{−(2/π²)·(∑_{k<n} pairW (A k) (B k))·t²}`.

The pair analogue of `prod_bernoulli_sub_prod_gauss_le`: the cubic *prefactor* is the total
TRUE variance `∑ pairVar` (from `norm_pairFactor_sub_pairGaussFactor_le`), while the
exponential *decay rate* is the total Lee–Yang magnitude constant `∑ pairW` (from
`norm_pairFactor_le`) — genuinely different sums for pairs with `B k ≠ 0`. The "recover the
full envelope" step still closes because `pairW ≤ pairVar` pointwise (`pairW_le_pairVar`) and
`2/π² ≤ 1/2`, so the tail-side substitution `(2/π²)·Σw ≤ (1/2)·Σv` is valid. -/
lemma prod_pair_sub_prod_gauss_le (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k)
    (t : ℝ) (ht : |t| ≤ 1) (n : ℕ) :
    ‖(∏ k ∈ Finset.range n, leeYangPairFactor (A k) (B k) t)
        - ∏ k ∈ Finset.range n, pairGaussFactor (A k) (B k) t‖
      ≤ Real.exp (1 / 2) * (∑ k ∈ Finset.range n, pairVar (A k) (B k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2) * (∑ k ∈ Finset.range n, pairW (A k) (B k)) * t ^ 2) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have htpi : |t| ≤ π := le_trans ht (by nlinarith [Real.pi_gt_three])
  have ht2nn : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have ht2le1 : t ^ 2 ≤ 1 := by nlinarith [ht, abs_nonneg t, sq_abs t]
  have hWnn : ∀ k, 0 ≤ pairW (A k) (B k) := fun k => pairW_nonneg (A k) (B k) (hA0 k)
  have hWhalf : ∀ k, pairW (A k) (B k) ≤ 1 / 2 := fun k => pairW_le_half (A k) (B k) (hA0 k)
  have hVnn : ∀ k, 0 ≤ pairVar (A k) (B k) := fun k => pairVar_nonneg (A k) (B k) (hA0 k)
  have hWV : ∀ k, pairW (A k) (B k) ≤ pairVar (A k) (B k) :=
    fun k => pairW_le_pairVar (A k) (B k) (hA0 k)
  set W := ∑ k ∈ Finset.range n, pairW (A k) (B k) with hW
  set V := ∑ k ∈ Finset.range n, pairVar (A k) (B k) with hV
  set E := Real.exp (-(2 / π ^ 2) * W * t ^ 2) with hE
  refine (norm_prod_sub_prod_weighted _ _ n).trans ?_
  have key : ∀ k ∈ Finset.range n,
      (∏ i ∈ Finset.range k, ‖leeYangPairFactor (A i) (B i) t‖)
          * ‖leeYangPairFactor (A k) (B k) t - pairGaussFactor (A k) (B k) t‖
          * (∏ i ∈ Finset.Ico (k + 1) n, ‖pairGaussFactor (A i) (B i) t‖)
        ≤ (Real.exp (1 / 2) * |t| ^ 3 * E) * pairVar (A k) (B k) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have ha : (∏ i ∈ Finset.range k, ‖leeYangPairFactor (A i) (B i) t‖)
        ≤ Real.exp (-(2 / π ^ 2) * (∑ i ∈ Finset.range k, pairW (A i) (B i)) * t ^ 2) := by
      rw [show -(2 / π ^ 2) * (∑ i ∈ Finset.range k, pairW (A i) (B i)) * t ^ 2
            = ∑ i ∈ Finset.range k, (-(2 / π ^ 2) * (pairW (A i) (B i)) * t ^ 2) from by
            rw [Finset.mul_sum, Finset.sum_mul], Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      exact norm_pairFactor_le (A i) (B i) t (hA0 i) htpi
    have hg : (∏ i ∈ Finset.Ico (k + 1) n, ‖pairGaussFactor (A i) (B i) t‖)
        = Real.exp (-(1 / 2) * (∑ i ∈ Finset.Ico (k + 1) n, pairVar (A i) (B i)) * t ^ 2) := by
      simp only [norm_pairGaussFactor]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    set Sl := ∑ i ∈ Finset.range k, pairW (A i) (B i) with hSl
    set Sr := ∑ i ∈ Finset.Ico (k + 1) n, pairVar (A i) (B i) with hSr
    set Srw := ∑ i ∈ Finset.Ico (k + 1) n, pairW (A i) (B i) with hSrw
    have hSlnn : 0 ≤ Sl := Finset.sum_nonneg fun i _ => hWnn i
    have hSrnn : 0 ≤ Sr := Finset.sum_nonneg fun i _ => hVnn i
    have hSrwnn : 0 ≤ Srw := Finset.sum_nonneg fun i _ => hWnn i
    have hSrwSr : Srw ≤ Sr := Finset.sum_le_sum fun i _ => hWV i
    have hsplit : W = Sl + pairW (A k) (B k) + Srw := by
      rw [hW, hSl, hSrw, ← Finset.sum_range_add_sum_Ico _ (le_of_lt hkn),
        Finset.sum_eq_sum_Ico_succ_bot hkn]
      ring
    have henv : Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * Real.exp (-(1 / 2) * Sr * t ^ 2)
        ≤ Real.exp (1 / 2) * E := by
      rw [← Real.exp_add, hE, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef : (2 / π ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
      have h1 : (2 / π ^ 2) * (pairW (A k) (B k)) * t ^ 2 ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]
        nlinarith [mul_le_mul_of_nonneg_right (hWhalf k) ht2nn, ht2le1, h4, hWnn k, ht2nn]
      have h2 : (2 / π ^ 2) * Srw * t ^ 2 ≤ (1 / 2) * Sr * t ^ 2 := by
        have h2a : (2 / π ^ 2) * Srw * t ^ 2 ≤ (2 / π ^ 2) * Sr * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSrwSr (by positivity)) ht2nn
        have h2b : (2 / π ^ 2) * Sr * t ^ 2 ≤ (1 / 2) * Sr * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hSrnn) ht2nn
        linarith [h2a, h2b]
      have hexp : (2 / π ^ 2) * W * t ^ 2
          = (2 / π ^ 2) * Sl * t ^ 2 + (2 / π ^ 2) * (pairW (A k) (B k)) * t ^ 2
            + (2 / π ^ 2) * Srw * t ^ 2 := by rw [hsplit]; ring
      have hbig : -(2 / π ^ 2) * Sl * t ^ 2 + -(1 / 2) * Sr * t ^ 2
          ≤ 1 / 2 + -(2 / π ^ 2) * W * t ^ 2 := by linarith [h1, h2, hexp]
      linarith [hbig]
    calc (∏ i ∈ Finset.range k, ‖leeYangPairFactor (A i) (B i) t‖)
            * ‖leeYangPairFactor (A k) (B k) t - pairGaussFactor (A k) (B k) t‖
            * (∏ i ∈ Finset.Ico (k + 1) n, ‖pairGaussFactor (A i) (B i) t‖)
        ≤ Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * (pairVar (A k) (B k) * |t| ^ 3)
            * Real.exp (-(1 / 2) * Sr * t ^ 2) := by
          rw [hg]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul ha
            (norm_pairFactor_sub_pairGaussFactor_le (A k) (B k) t (hA0 k) ht)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = (pairVar (A k) (B k) * |t| ^ 3)
            * (Real.exp (-(2 / π ^ 2) * Sl * t ^ 2) * Real.exp (-(1 / 2) * Sr * t ^ 2)) := by ring
      _ ≤ (pairVar (A k) (B k) * |t| ^ 3) * (Real.exp (1 / 2) * E) := by
          gcongr
          exact mul_nonneg (hVnn k) (pow_nonneg (abs_nonneg t) 3)
      _ = (Real.exp (1 / 2) * |t| ^ 3 * E) * pairVar (A k) (B k) := by ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

/-! ## Capstone — sharp rate for a genuinely dependent (conjugate-pair) Lee–Yang law

Real Lee–Yang roots add no new generality beyond `LeeYangIID`/`LeeYangCubic` (a real-root
factor `(μ+e^{it})/(μ+1)` is, by construction, the CF of `Bernoulli(1/(μ+1))`), so the capstone
below is scoped to a law whose Lee–Yang factorization is **entirely conjugate pairs** — the
genuinely dependent case. Combining with real roots on top (a mixed `LeeYangPairProperty` with
`nr > 0`) is a routine extension of the same telescoping technique, not new mathematics. -/

/-- `charFun` of a pairs-only Lee–Yang law as a `range n` product (`A B : ℕ → ℝ` restricted to
`Fin n` via `.val`, matching the `iidOccupancyLaw (fun i : Fin n => P i.val)` convention of
`LeeYangCubic.lean`). -/
lemma charFun_pairsFin_eq_prod_range (A B : ℕ → ℝ) (n : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t
      = ∏ i : Fin n, leeYangPairFactor (A i.val) (B i.val) t) (t : ℝ) :
    charFun ν t = ∏ k ∈ Finset.range n, leeYangPairFactor (A k) (B k) t := by
  rw [hfact]; exact Fin.prod_univ_eq_prod_range (fun k => leeYangPairFactor (A k) (B k) t) n

/-- The comparison drifted Gaussian (`μ = ∑ pairMean`, `σ² = ∑ pairVar`) as a `range n` product
of the per-pair Gaussian factors. -/
lemma driftedGaussianCharFun_pairsFin (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k) (n : ℕ) (t : ℝ) :
    driftedGaussianCharFun (∑ k ∈ Finset.range n, pairMean (A k) (B k))
        (Real.sqrt (∑ k ∈ Finset.range n, pairVar (A k) (B k))) t
      = ∏ k ∈ Finset.range n, pairGaussFactor (A k) (B k) t := by
  have hVnn : 0 ≤ ∑ k ∈ Finset.range n, pairVar (A k) (B k) :=
    Finset.sum_nonneg fun k _ => pairVar_nonneg (A k) (B k) (hA0 k)
  rw [driftedGaussianCharFun]
  simp only [pairGaussFactor]
  rw [← Complex.exp_sum]
  congr 1
  rw [show ((Real.sqrt (∑ k ∈ Finset.range n, pairVar (A k) (B k)) : ℝ) : ℂ) ^ 2
      = ((∑ k ∈ Finset.range n, pairVar (A k) (B k) : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hVnn]]
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]

/-- **Magnitude bound for a pairs-only Lee–Yang law (full product).** *`‖charFun ν t‖ ≤
exp(−(2/π²)·t²·W_total)` on `[−π,π]`, where `W_total = ∑ pairW`.* -/
theorem pairsFin_hmag (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k) (n : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t = ∏ i : Fin n, leeYangPairFactor (A i.val) (B i.val) t)
    (t : ℝ) (ht : |t| ≤ π) :
    ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2
        * ∑ k ∈ Finset.range n, pairW (A k) (B k)) := by
  rw [charFun_pairsFin_eq_prod_range A B n ν hfact t,
    show -(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range n, pairW (A k) (B k)
      = ∑ k ∈ Finset.range n, (-(2 / π ^ 2) * pairW (A k) (B k) * t ^ 2) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, Real.exp_sum]
  rw [show ‖∏ k ∈ Finset.range n, leeYangPairFactor (A k) (B k) t‖
      = ∏ k ∈ Finset.range n, ‖leeYangPairFactor (A k) (B k) t‖ from norm_prod _ _]
  exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
    (fun k _ => norm_pairFactor_le (A k) (B k) t (hA0 k) ht)

/-- **The drifted cubic center envelope for a pairs-only Lee–Yang law.** *`‖charFun ν t −
ĝ_{μ,σ}(t)‖ ≤ e^{1/2}·V_total·|t|³·e^{−(2/π²)·W_total·t²}` for `|t| ≤ 1`,* combining
`prod_pair_sub_prod_gauss_le` with `charFun_pairsFin_eq_prod_range` /
`driftedGaussianCharFun_pairsFin`. -/
theorem henv_pairsFin (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k) (n : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t = ∏ i : Fin n, leeYangPairFactor (A i.val) (B i.val) t)
    (t : ℝ) (ht : |t| ≤ 1) :
    ‖charFun ν t - driftedGaussianCharFun (∑ k ∈ Finset.range n, pairMean (A k) (B k))
        (Real.sqrt (∑ k ∈ Finset.range n, pairVar (A k) (B k))) t‖
      ≤ Real.exp (1 / 2) * (∑ k ∈ Finset.range n, pairVar (A k) (B k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2) * (∑ k ∈ Finset.range n, pairW (A k) (B k)) * t ^ 2) := by
  rw [charFun_pairsFin_eq_prod_range A B n ν hfact t, driftedGaussianCharFun_pairsFin A B hA0 n t]
  exact prod_pair_sub_prod_gauss_le A B hA0 t ht n

set_option maxHeartbeats 1600000 in
-- the capstone chains the pair-family envelope through the half-line integral and rate bound
/-- **Sharp rate for a genuinely dependent (conjugate-pair) Lee–Yang law, under a bounded
variance/magnitude ratio.** *For pair parameters `A k ≥ 0` (`k < n`), a law `ν` with Lee–Yang
factorization `charFun ν t = ∏_{i<n} leeYangPairFactor (A i)(B i) t`, integer support
(`IsLatticeMeasure`), positive total magnitude `W_total = ∑ pairW (A k)(B k) > 0`, and a
constant `M ≥ 1` with `V_total = ∑ pairVar (A k)(B k) ≤ M·W_total`, the occupation count `X`
(law `ν`) satisfies, for every integer `m`,*
```
  |ν{m} − V_total^{−1/2}(2π)^{−1/2}e^{−(m−μ)²/(2V_total)}|
    ≤ (1/π)·(e^{1/2}·M/(2(2/π²)²) + (π−1)π²)/W_total + (V_totalπ²)⁻¹e^{−V_totalπ²/2},
```
`μ = ∑ pairMean (A k)(B k)`. The right side is `O(M/W_total) = O(|F|⁻¹)` once `M` is fixed —
the genuinely dependent (non-real-root) counterpart of `iidOccupancy_sharp_lclt`, at the price
of the extra hypothesis `V_total ≤ M·W_total` (automatic with `M = 1` when every pair is a
degenerate real root, i.e. `B k = 0` for all `k`, recovering the iid rate exactly). The
boundary/tail Gaussian term uses the TRUE variance `V_total` (it comes from the base
drifted-Gaussian M5e endpoint, which decays at the actual variance rate), unlike the leading
term which is `O(1/W_total)` via the Lee–Yang magnitude constant. -/
theorem dependentPairs_sharp_lclt (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k) (n : ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hfact : ∀ t : ℝ, charFun ν t = ∏ i : Fin n, leeYangPairFactor (A i.val) (B i.val) t)
    (hlat : IsLatticeMeasure ν)
    (hWpos : 0 < ∑ k ∈ Finset.range n, pairW (A k) (B k))
    (M : ℝ) (hM1 : 1 ≤ M)
    (hMW : (∑ k ∈ Finset.range n, pairVar (A k) (B k))
      ≤ M * ∑ k ∈ Finset.range n, pairW (A k) (B k))
    (m : ℤ) :
    |ν.real {(m : ℝ)}
        - (Real.sqrt (∑ k ∈ Finset.range n, pairVar (A k) (B k)))⁻¹ * (Real.sqrt (2 * π))⁻¹
          * Real.exp (-((m : ℝ) - ∑ k ∈ Finset.range n, pairMean (A k) (B k)) ^ 2
              / (2 * ∑ k ∈ Finset.range n, pairVar (A k) (B k)))|
      ≤ (1 / π) * ((Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2)
            / ∑ k ∈ Finset.range n, pairW (A k) (B k))
        + (1 / ((∑ k ∈ Finset.range n, pairVar (A k) (B k)) * π ^ 2))
          * Real.exp (-((∑ k ∈ Finset.range n, pairVar (A k) (B k)) * π ^ 2) / 2) := by
  set μ := ∑ k ∈ Finset.range n, pairMean (A k) (B k) with hμdef
  set W := ∑ k ∈ Finset.range n, pairW (A k) (B k) with hWdef
  set V := ∑ k ∈ Finset.range n, pairVar (A k) (B k) with hVdef
  set σ := Real.sqrt V with hσdef
  have hπ : 0 < π := Real.pi_pos
  have hπ1 : (1 : ℝ) ≤ π := by nlinarith [Real.pi_gt_three]
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun k _ => pairVar_nonneg (A k) (B k) (hA0 k)
  have hWV : W ≤ V := by
    rw [hVdef, hWdef]
    exact Finset.sum_le_sum fun k _ => pairW_le_pairVar (A k) (B k) (hA0 k)
  have hVpos : 0 < V := lt_of_lt_of_le hWpos hWV
  have hσ2 : σ ^ 2 = V := by rw [hσdef]; exact Real.sq_sqrt hVnn
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.mpr hVpos
  have hcpos : (0 : ℝ) < 2 / π ^ 2 := by positivity
  have hc12 : (2 : ℝ) / π ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
  -- (a) magnitude hypothesis on (0,π]
  have hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W) := by
    intro t ht; exact pairsFin_hmag A B hA0 n ν hfact t (by rw [abs_of_pos ht.1]; exact ht.2)
  -- (b) drifted cubic center envelope on (0,1], weakened via the M-bound to match κ·W·t³·e^{-cWt²}
  have henv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖charFun ν t - driftedGaussianCharFun μ σ t‖
        ≤ Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-((2 / π ^ 2) * W) * t ^ 2) := by
    intro t ht
    have htabs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have h := henv_pairsFin A B hA0 n ν hfact t htabs
    rw [← hμdef, ← hVdef, ← hWdef, ← hσdef, abs_of_pos ht.1] at h
    have ht3nn : (0:ℝ) ≤ t ^ 3 := pow_nonneg ht.1.le 3
    have hexpnn : (0:ℝ) ≤ Real.exp (-(2 / π ^ 2) * W * t ^ 2) := Real.exp_nonneg _
    have hhalfnn : (0:ℝ) ≤ Real.exp (1 / 2) := Real.exp_nonneg _
    have hcore : Real.exp (1 / 2) * V ≤ Real.exp (1 / 2) * (M * W) :=
      mul_le_mul_of_nonneg_left hMW hhalfnn
    have hstep : Real.exp (1 / 2) * V * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2)
        ≤ Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-((2 / π ^ 2) * W) * t ^ 2) := by
      rw [show (-((2 / π ^ 2) * W) : ℝ) = -(2 / π ^ 2) * W from by ring]
      calc Real.exp (1 / 2) * V * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2)
          ≤ Real.exp (1 / 2) * (M * W) * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hexpnn
            apply mul_le_mul_of_nonneg_right hcore ht3nn
        _ = Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2) := by ring
    exact h.trans hstep
  -- (c) half-line inversion-distance bound, then T-optimization to O(M/W)
  have hhalf := leeYang_sharp_halfline_integral_drift_le_charFun ν μ
    (Real.exp (1 / 2) * M) (2 / π ^ 2) W σ 1 hcpos hWpos
    (by positivity : (0:ℝ) ≤ Real.exp (1 / 2) * M) hσpos.le (by norm_num) hπ1 hmag henv
  have hrate := leeYang_sharp_rate_bound (Real.exp (1 / 2) * M) (2 / π ^ 2) W (σ ^ 2 / 2) 1
    hcpos hWpos (by positivity : (0:ℝ) ≤ Real.exp (1 / 2) * M)
    (by rw [hσ2]; nlinarith [mul_le_mul_of_nonneg_right hc12 hWpos.le, hVpos, hWpos, hWV])
    (by norm_num) hπ1
  have hhalf' : (∫ t in Set.Ioc (0 : ℝ) π, ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
      ≤ (Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    refine (hhalf.trans hrate).trans_eq ?_
    norm_num
  have hBnn : (0 : ℝ) ≤ (Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    apply div_nonneg _ hWpos.le
    have : (0:ℝ) ≤ (π - 1) * π ^ 2 := by nlinarith [hπ1, hπ]
    positivity
  -- (d) recentered pointwise endpoint
  have hlclt := leeYang_lclt_pointwise_drift_le ν hlat μ hσpos _ hBnn hhalf' m
  rwa [hσ2] at hlclt

end SteinGate
