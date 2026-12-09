/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The local punctured-box lemma at the exceptional point (independent route)

Target (paper 19, Theorem `thm:kappa`, part 1, local lemma).  Let `a0` be any real root in
`(0,1)` of the octic in `a0^2`,
`octic(s) = s^8 + 2s^7 - 2s^6 + 26s^5 - 48s^4 + 30s^3 - 2s^2 - 2s - 1`.
Then for every `a y : ℝ` with
`a0 ≤ a ≤ a0 + 10^(-6)`, `|y - 1| ≤ 10^(-6)`, `(a,y) ≠ (a0,1)`,
and every `L ≥ 1`, `Qleft (a : ℂ) (I * y) L ≠ 0`.

## The rectangle and its endpoint conventions

The box is the closed rectangle `[a0, a0 + 10^(-6)] × [1 - 10^(-6), 1 + 10^(-6)]` in the
`(a,y)` plane with the single point `(a0,1)` removed.  Both edges `a = a0` (with `y ≠ 1`)
and `y = 1` (with `a > a0`) are included, as are `a = a0 + 10^(-6)` and `y = 1 ± 10^(-6)`.
The width runs over `L : ℕ` with `1 ≤ L`.

## What this file proves (all sorry-free, standard axioms only)

* `three_term_ne_zero_le` : the abstract non-vanishing criterion for
  `c₁λ₁ⁿ + c₂λ₂ⁿ + c₃λ₃ⁿ` under `|λ₂| ≤ |λ₁|`, `|λ₃| ≤ |λ₁|`, `|c₂|+|c₃| < |c₁|`.
  Note that **no spectral gap `ρ < 1` is needed** — this is what makes the criterion usable
  at a coalescence point, where `|λ₂|/|λ₁| → 1`.
* `LocalCert` : the complete list of numerical facts at a parameter point `(a,y)` — a third
  root `l₃` of the cubic, `P'(l₃) ≠ 0`, the explicit enclosures of `μ`, `e`, `l₃`, `c₃`
  required by `LocalAlg.final_ineq`, and a square root `d` of the deflated discriminant `δ` in
  the sector `3(Re d)² ≤ 5(Im d)²`, `Im d ≥ 0`, `|d| ≤ 1/50`.
* `LocalCert.Qleft_ne_zero` : **the complete reduction**
  `LocalCert a y → ∀ L ≥ 1, Qleft a (I*y) L ≠ 0`.  The coefficient identities
  `c₁ d = (1-c₃)(e+d/2)`, `c₂ d = (1-c₃)(d/2-e)` are derived from the two linear relations
  produced by `LocalAlg.decomp`, and `LocalAlg.final_ineq` supplies the three inequalities
  `|λ₂| < |λ₁|`, `|l₃| ≤ |λ₁|`, `|c₂| + |c₃| < |c₁|`.
* `a0_mem`, `octic_strictMonoOn`, `octic_sq_nonneg` : every critical coupling lies in
  `[0.863785, 0.863786]`, and `octic (a²) ≥ 0` for `a ≥ a0` (proved without calculus, via the
  explicit difference quotient `octicQ` whose coefficients in `x-0.746, y-0.746` are all
  positive).
* The kernel-checked rational-ball enclosures (`Ex.chk`, `decide +kernel`, no `native_decide`)
  and their sound extraction lemmas: `P_bound`, `Pd_bound`, `G_bound`, `c3_bound`, `e_bound`,
  `R_bound`, `delta_bound`.  In particular
  `|Re R(a²,y)| ≤ 1/5 · Im R(a²,y)` with `Im R > 0` on the box, where `R` is the cofactor of
  `LocalAlg.disc_id`.
* `Qleft_ne_zero_local_punctured_of_cert` : the target statement, reduced to
  `Nonempty (LocalCert a y)`.

## The structural route (why no spectral gap is needed)

The two dominant roots `λ₁, λ₂` of the cubic coalesce at `(a0,1)`, so `|λ₂|/|λ₁| → 1`: no
argument based on a geometric gap can work, and neither can an invariant-disc test.  Instead
`LocalAlg.decomp` writes `Qleft (n+1) = c₁λ₁ⁿ + c₂λ₂ⁿ + c₃λ₃ⁿ` with `λ₃` the small third root,
and the exact coefficient identities
`c₁ d = (1-c₃)(e + d/2)`, `c₂ d = (1-c₃)(d/2 - e)` (`d = λ₁-λ₂`, `e = m - μ`) turn
`|c₁| > |c₂| + |c₃|` into `‖e - d/2‖ + ‖c₃‖/‖1-c₃‖·‖d‖ < ‖e + d/2‖`, which is the third
conclusion of `LocalAlg.final_ineq`.  The criterion `three_term_ne_zero_le` then only needs
`|λ₂| ≤ |λ₁|`, `|λ₃| ≤ |λ₁|`.

The direction of `d` is controlled by `LocalAlg.delta_sector`: with
`H = 4·octic(a²) + (y-1)·R(a²,y)` and `c₀ = -(y(1-a²))² < 0`, the exact identities
`LocalAlg.disc_root` and `LocalAlg.disc_id` give `δ·G² = c₀·H` (`G = P'(l₃)`), and the
verified enclosures (`|Re R| ≤ 10⁻²`, `Im R ≥ 7.853`, `octic(a²) ≥ 0`) give
`H.re ≥ -|H.im|/10`; `G` is bounded away from both axes by `|G + 0.3675| ≤ 10⁻³`.  This
yields `δ ≠ 0` and `δ.re ≤ ‖δ‖/4`, hence `d` in the sector `3(Re d)² ≤ 5(Im d)²` via
`LocalAlg.sector`.  The puncture `(a,y) ≠ (a0,1)` is used exactly once: to prove `H ≠ 0`
(if `y = 1` then `H = 4·octic(a²) > 0` because `a > a0` and `octic` is strictly increasing;
if `y ≠ 1` then `H.im = (y-1)·Im R ≠ 0`).

Everything is sorry-free.  The main theorem is

`Qleft_ne_zero_local_punctured : IsACritical a0 → a0 ≤ a → a ≤ a0 + 10⁻⁶ → |y-1| ≤ 10⁻⁶ →
 (a,y) ≠ (a0,1) → 1 ≤ L → Qleft (a:ℂ) (I*y) L ≠ 0`.

## Trust base

`propext`, `Classical.choice`, `Quot.sound`; kernel-checked rational arithmetic
(`decide +kernel`, no `native_decide`) for the numerical certificates; the quoted lemmas
`LocalAlg.disc_id`, `LocalAlg.disc_root`, `LocalAlg.delta_sector`, `LocalAlg.exists_root_near`,
`LocalAlg.decomp`, `LocalAlg.final_ineq`, `LocalAlg.sector` and `LocalBall.bev_sound`.
-/
import SteinGate.LeeYang.LeeYangFixedEndLocalAlgebra
import SteinGate.LeeYang.LeeYangFixedEndLocalBall
import SteinGate.LeeYang.LeeYangFixedEndExceptionalPoint

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SteinGate
namespace FixedEndCylinder
namespace LocalIndep

open Complex
open LocalBall

/-! ### Small rational-ball conveniences -/

@[simp] lemma gc_rat (x : ℚ) : gc (x, (0 : ℚ)) = (x : ℂ) := by
  apply Complex.ext <;> simp [gc]
@[simp] lemma gc_rat_i (y : ℚ) : gc ((0 : ℚ), y) = (y : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [gc]

instance : Add Ex := ⟨Ex.add⟩
instance : Mul Ex := ⟨Ex.mul⟩
instance : Neg Ex := ⟨Ex.neg⟩
instance : Inv Ex := ⟨Ex.inv⟩

/-- Build a constant expression. -/
def k (x y : ℚ) : Ex := .const (x, y)
/-- First real variable. -/
def v0 : Ex := .var 0
/-- Second real variable. -/
def v1 : Ex := .var 1
/-- Third (complex) variable. -/
def v2 : Ex := .var 2
/-- The imaginary unit as an expression. -/
def Ic : Ex := k 0 1

/-- The two-variable environment `(a, y) ↦ (a, y)`. -/
def env2 (a y : ℂ) : ℕ → ℂ := fun i => if i = 0 then a else if i = 1 then y else 0
/-- The three-variable environment `(a, y, l) ↦ (a, y, l)`. -/
def env3 (a y l : ℂ) : ℕ → ℂ := fun i => if i = 0 then a else if i = 1 then y else l

@[simp] lemma env2_0 (a y : ℂ) : env2 a y 0 = a := by simp [env2]
@[simp] lemma env2_1 (a y : ℂ) : env2 a y 1 = y := by simp [env2]
@[simp] lemma env3_0 (a y l : ℂ) : env3 a y l 0 = a := by simp [env3]
@[simp] lemma env3_1 (a y l : ℂ) : env3 a y l 1 = y := by simp [env3]
@[simp] lemma env3_2 (a y l : ℂ) : env3 a y l 2 = l := by simp [env3]

/-! ## Part 1: abstract non-vanishing with `|λ₂| ≤ |λ₁|`, `|λ₃| ≤ |λ₁|` -/

/-- If `|λ₂| ≤ |λ₁|`, `|λ₃| ≤ |λ₁|` and `|c₂| + |c₃| < |c₁|`, then
`c₁λ₁ⁿ + c₂λ₂ⁿ + c₃λ₃ⁿ ≠ 0`.  (No `ρ < 1` is required, only `ρ ≤ 1`.) -/
theorem three_term_ne_zero_le {c1 c2 c3 l1 l2 l3 : ℂ} {n : ℕ}
    (h2 : ‖l2‖ ≤ ‖l1‖) (h3 : ‖l3‖ ≤ ‖l1‖) (hc : ‖c2‖ + ‖c3‖ < ‖c1‖)
    (hl1 : l1 ≠ 0) :
    c1 * l1 ^ n + c2 * l2 ^ n + c3 * l3 ^ n ≠ 0 := by
  intro h0
  have hpow : 0 < ‖l1‖ ^ n := by
    have : 0 < ‖l1‖ := norm_pos_iff.2 hl1
    positivity
  have e2 : ‖c2 * l2 ^ n‖ ≤ ‖c2‖ * ‖l1‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 n) (norm_nonneg _)
  have e3 : ‖c3 * l3 ^ n‖ ≤ ‖c3‖ * ‖l1‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 n) (norm_nonneg _)
  have key : ‖c1 * l1 ^ n‖ = ‖c2 * l2 ^ n + c3 * l3 ^ n‖ := by
    have h1 : c1 * l1 ^ n = -(c2 * l2 ^ n + c3 * l3 ^ n) := by linear_combination h0
    rw [h1, norm_neg]
  have hle : ‖c2 * l2 ^ n + c3 * l3 ^ n‖ ≤ (‖c2‖ + ‖c3‖) * ‖l1‖ ^ n := by
    refine (norm_add_le _ _).trans ?_
    calc ‖c2 * l2 ^ n‖ + ‖c3 * l3 ^ n‖ ≤ ‖c2‖ * ‖l1‖ ^ n + ‖c3‖ * ‖l1‖ ^ n := add_le_add e2 e3
      _ = (‖c2‖ + ‖c3‖) * ‖l1‖ ^ n := by ring
  rw [← key, norm_mul, norm_pow] at hle
  nlinarith

/-! ## Part 2: the local certificate and its reduction -/

/-- The cubic derivative `P'(l) = 3l² - 2E₁l + E₂`. -/
noncomputable def Gfun (a y : ℝ) (l : ℂ) : ℂ :=
  3 * l ^ 2 - 2 * E1 (a : ℂ) (I * y) * l + E2 (a : ℂ) (I * y)

/-- The exceptional coefficient `c₃ = (l₃² + S_c l₃ + T₀)/P'(l₃)`. -/
noncomputable def c3fun (a y : ℝ) (l : ℂ) : ℂ :=
  (l ^ 2 + Sc (a : ℂ) (I * y) * l + T0 (a : ℂ) (I * y)) / Gfun a y l

/-- `μ = (E₁ - l₃)/2`, the centre of the two dominant roots. -/
noncomputable def mufun (a y : ℝ) (l : ℂ) : ℂ := (E1 (a : ℂ) (I * y) - l) / 2

/-- `m = (u₁ - c₃l₃)/(1 - c₃)`, the effective first moment of the dominant pair. -/
noncomputable def mfun (a y : ℝ) (l : ℂ) : ℂ :=
  ((E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y)) - c3fun a y l * l) / (1 - c3fun a y l)

/-- `e = m - μ`. -/
noncomputable def efun (a y : ℝ) (l : ℂ) : ℂ := mfun a y l - mufun a y l

/-- The deflated discriminant `δ = (E₁-l₃)² - 4(l₃² - E₁l₃ + E₂)`. -/
noncomputable def deltafun (a y : ℝ) (l : ℂ) : ℂ :=
  (E1 (a : ℂ) (I * y) - l) ^ 2 - 4 * (l ^ 2 - E1 (a : ℂ) (I * y) * l + E2 (a : ℂ) (I * y))

/-- The numerical certificate at a parameter point `(a,y)`: a third root `l₃`, the
three-term data, and the explicit numerical enclosures needed by `LocalAlg.final_ineq`,
together with a square root `d` of `δ` in the sector `3 (Re d)² ≤ 5 (Im d)²` with `Im d ≥ 0`. -/
structure LocalCert (a y : ℝ) where
  /-- the small root -/
  l3 : ℂ
  /-- `l₃` is a root of the cubic `λ³ - E₁λ² + E₂λ - E₃` -/
  root : l3 ^ 3 - E1 (a : ℂ) (I * y) * l3 ^ 2 + E2 (a : ℂ) (I * y) * l3
    - E3 (a : ℂ) (I * y) = 0
  /-- `P'(l₃) ≠ 0` -/
  Gne : Gfun a y l3 ≠ 0
  /-- `|Re μ| ≤ 1/1000` -/
  mu_re : |(mufun a y l3).re| ≤ 1 / 1000
  /-- `Im μ ≥ 635/1000` -/
  mu_im : 635 / 1000 ≤ (mufun a y l3).im
  /-- `267/1000 ≤ Re e` -/
  e_re_lo : 267 / 1000 ≤ (efun a y l3).re
  /-- `Re e ≤ 270/1000` -/
  e_re_hi : (efun a y l3).re ≤ 270 / 1000
  /-- `650/1000 ≤ Im e` -/
  e_im_lo : 650 / 1000 ≤ (efun a y l3).im
  /-- `Im e ≤ 653/1000` -/
  e_im_hi : (efun a y l3).im ≤ 653 / 1000
  /-- `|l₃| ≤ 31/1000` -/
  l3_ub : ‖l3‖ ≤ 31 / 1000
  /-- `|c₃| ≤ 1/50` -/
  c3_ub : ‖c3fun a y l3‖ ≤ 1 / 50
  /-- a square root of the deflated discriminant -/
  d : ℂ
  /-- `d² = δ` -/
  d_sq : d ^ 2 = deltafun a y l3
  /-- `d ≠ 0` -/
  d_ne : d ≠ 0
  /-- `Im d ≥ 0` -/
  d_im : 0 ≤ d.im
  /-- `d` lies in the sector `3 (Re d)² ≤ 5 (Im d)²` -/
  d_sector : 3 * d.re ^ 2 ≤ 5 * d.im ^ 2
  /-- `|d| ≤ 1/50` -/
  d_ub : ‖d‖ ≤ 1 / 50

namespace LocalCert

/-- **Reduction.**  Any `LocalCert a y` makes `Qleft (a) (I*y) L` nonzero at every width. -/
theorem Qleft_ne_zero {a y : ℝ} (h : LocalCert a y) :
    ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨l3, hroot, hGne, hmu_re, hmu_im, here1, here2, him1, him2, hl3ub, hc3ub,
    d, hd, hdne, hdim, hdsec, hdub⟩ := h
  -- the numerical inequality package
  obtain ⟨hord, hl3le, hK⟩ :=
    LocalAlg.final_ineq (mu := mufun a y l3) (e := efun a y l3) (l3 := l3)
      (c3 := c3fun a y l3) (d := d) hmu_re hmu_im here1 here2 him1 him2 hl3ub hc3ub
      hdne hdim hdsec hdub
  -- the three-term decomposition
  have hrec : ∀ n : ℕ, Qleft (a : ℂ) (I * y) (n + 1 + 3) =
      E1 (a : ℂ) (I * y) * Qleft (a : ℂ) (I * y) (n + 1 + 2)
      - E2 (a : ℂ) (I * y) * Qleft (a : ℂ) (I * y) (n + 1 + 1)
      + E3 (a : ℂ) (I * y) * Qleft (a : ℂ) (I * y) (n + 1) := by
    intro n
    exact Qleft_rec (a : ℂ) (I * y) n
  have hu1 : Qleft (a : ℂ) (I * y) (1 + 1)
      = E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y) := Qleft_two' _ _
  have hu2 : Qleft (a : ℂ) (I * y) (2 + 1)
      = E1 (a : ℂ) (I * y) * Qleft (a : ℂ) (I * y) (1 + 1)
        - E2 (a : ℂ) (I * y) + T0 (a : ℂ) (I * y) := Qleft_three _ _
  have hdec := LocalAlg.decomp (E1 := E1 (a : ℂ) (I * y)) (E2 := E2 (a : ℂ) (I * y))
    (E3 := E3 (a : ℂ) (I * y)) (Sc := Sc (a : ℂ) (I * y)) (T0 := T0 (a : ℂ) (I * y))
    (l3 := l3) (d := d) (u := fun n => Qleft (a : ℂ) (I * y) (n + 1))
    hrec (Qleft_one _ _) hu1 hu2 (by simpa using hroot) (by simpa [deltafun] using hd)
    hdne (by simpa [Gfun] using hGne)
  obtain ⟨c1, c2, hseq, hsum, hmom⟩ := hdec
  -- abbreviations
  have hS : c1 + c2 = 1 - c3fun a y l3 := by
    have h := hsum
    simp only [c3fun, Gfun] at h ⊢
    linear_combination h
  have hP : c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2)
      = E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y) - c3fun a y l3 * l3 := by
    have h := hmom
    simp only [c3fun, Gfun, mufun] at h ⊢
    linear_combination h
  -- `1 - c₃ ≠ 0`
  have hSpos : 0 < ‖1 - c3fun a y l3‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖c3fun a y l3‖ ≤ ‖1 - c3fun a y l3‖ := norm_sub_norm_le _ _
    rw [norm_one] at h1
    linarith
  have hSne : (1 : ℂ) - c3fun a y l3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hSpos; exact lt_irrefl _ hSpos
  have hmul : (1 - c3fun a y l3) * mfun a y l3
      = (E1 (a : ℂ) (I * y) + Sc (a : ℂ) (I * y)) - c3fun a y l3 * l3 := by
    unfold mfun
    field_simp
  -- the two coefficient identities
  have hc1 : c1 * d = (1 - c3fun a y l3) * (efun a y l3 + d / 2) := by
    have key : c1 * d = (c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2))
        - (mufun a y l3 - d / 2) * (c1 + c2) := by ring
    rw [key, hP, hS, ← hmul]
    unfold efun
    ring
  have hc2 : c2 * d = (1 - c3fun a y l3) * (d / 2 - efun a y l3) := by
    have key : c2 * d = (mufun a y l3 + d / 2) * (c1 + c2)
        - (c1 * (mufun a y l3 + d / 2) + c2 * (mufun a y l3 - d / 2)) := by ring
    rw [key, hP, hS, ← hmul]
    unfold efun
    ring
  have hn1 : ‖c1‖ * ‖d‖ = ‖1 - c3fun a y l3‖ * ‖efun a y l3 + d / 2‖ := by
    rw [← norm_mul, hc1, norm_mul]
  have hn2 : ‖c2‖ * ‖d‖ = ‖1 - c3fun a y l3‖ * ‖efun a y l3 - d / 2‖ := by
    rw [← norm_mul, hc2, norm_mul,
      show d / 2 - efun a y l3 = -(efun a y l3 - d / 2) from by ring, norm_neg]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hdne
  -- the `|c₁| > |c₂| + |c₃|` conclusion
  have hc : ‖c2‖ + ‖c3fun a y l3‖ < ‖c1‖ := by
    have hc1eq : ‖c1‖ = ‖1 - c3fun a y l3‖ / ‖d‖ * ‖efun a y l3 + d / 2‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hdpos)]
      exact hn1
    have hc2eq : ‖c2‖ = ‖1 - c3fun a y l3‖ / ‖d‖ * ‖efun a y l3 - d / 2‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hdpos)]
      exact hn2
    rw [hc1eq, hc2eq]
    have hstep : ‖1 - c3fun a y l3‖ / ‖d‖ *
        (‖efun a y l3 - d / 2‖ + ‖c3fun a y l3‖ / ‖1 - c3fun a y l3‖ * ‖d‖)
        < ‖1 - c3fun a y l3‖ / ‖d‖ * ‖efun a y l3 + d / 2‖ := by
      apply mul_lt_mul_of_pos_left hK
      positivity
    have e : ‖1 - c3fun a y l3‖ / ‖d‖ *
        (‖efun a y l3 - d / 2‖ + ‖c3fun a y l3‖ / ‖1 - c3fun a y l3‖ * ‖d‖)
        = ‖1 - c3fun a y l3‖ / ‖d‖ * ‖efun a y l3 - d / 2‖ + ‖c3fun a y l3‖ := by
      field_simp
      try ring
    rw [e] at hstep
    linarith
  -- `l₁ ≠ 0`
  have hl1ne : mufun a y l3 + d / 2 ≠ 0 := by
    intro h0
    have hnorm : ‖mufun a y l3‖ ≤ ‖d / 2‖ := by
      have h1 := norm_sub_le (mufun a y l3 + d / 2) (d / 2)
      rw [show mufun a y l3 + d / 2 - d / 2 = mufun a y l3 by ring, h0, norm_zero,
        zero_add] at h1
      exact h1
    have him : 635 / 1000 ≤ ‖mufun a y l3‖ :=
      le_trans hmu_im (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
    have hd2 : ‖d / 2‖ ≤ 1 / 100 := by
      rw [norm_div]; norm_num; linarith
    linarith
  intro L hL
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hval : Qleft (a : ℂ) (I * y) (n + 1)
      = c1 * (mufun a y l3 + d / 2) ^ n + c2 * (mufun a y l3 - d / 2) ^ n
        + c3fun a y l3 * l3 ^ n := by
    have h := hseq n
    simp only [c3fun, Gfun, mufun]
    exact h
  rw [hval]
  refine three_term_ne_zero_le ?_ ?_ hc hl1ne
  · exact le_of_lt hord
  · exact hl3le

end LocalCert

/-! ## Part 3: the numerical certificate on the box -/

section Numeric

/-- `pw e n` is the expression `e^n`. -/
def pw (e : Ex) : ℕ → Ex
  | 0 => k 1 0
  | n + 1 => pw e n * e

lemma pw_eval (e : Ex) (env : ℕ → ℂ) : ∀ n, (pw e n).eval env = e.eval env ^ n
  | 0 => by simp [pw, k, Ex.eval]
  | n + 1 => by rw [pw, pow_succ, ← pw_eval e env n]; rfl

/-- The cofactor `R(a²,y)` of `LocalAlg.disc_id`, as an expression in `(a,y)`. -/
def Rx : Ex :=
  Ic*k (32) 0*(pw (v0*v0) 6)*(pw v1 4) + Ic*k (32) 0*(pw (v0*v0) 6)*(pw v1 3) + Ic*k (-6) 0*(pw (v0*v0) 4)*(pw v1 6) + Ic*k (-6) 0*(pw (v0*v0) 4)*(pw v1 5) + Ic*k (20) 0*(pw (v0*v0) 4)*(pw v1 4) + Ic*k (20) 0*(pw (v0*v0) 4)*(pw v1 3) + Ic*k (-6) 0*(pw (v0*v0) 4)*(pw v1 2) + Ic*k (-6) 0*(pw (v0*v0) 4)*v1 + Ic*k (2) 0*(pw (v0*v0) 3)*(pw v1 6) + Ic*k (2) 0*(pw (v0*v0) 3)*(pw v1 5) + Ic*k (4) 0*(pw (v0*v0) 3)*(pw v1 4) + Ic*k (4) 0*(pw (v0*v0) 3)*(pw v1 3) + Ic*k (2) 0*(pw (v0*v0) 3)*(pw v1 2) + Ic*k (2) 0*(pw (v0*v0) 3)*v1 + Ic*k (-6) 0*(pw (v0*v0) 2)*(pw v1 6) + Ic*k (-6) 0*(pw (v0*v0) 2)*(pw v1 5) + Ic*k (-12) 0*(pw (v0*v0) 2)*(pw v1 4) + Ic*k (-12) 0*(pw (v0*v0) 2)*(pw v1 3) + Ic*k (-6) 0*(pw (v0*v0) 2)*(pw v1 2) + Ic*k (-6) 0*(pw (v0*v0) 2)*v1 + Ic*k (2) 0*(v0*v0)*(pw v1 6) + Ic*k (2) 0*(v0*v0)*(pw v1 5) + Ic*k (4) 0*(v0*v0)*(pw v1 4) + Ic*k (4) 0*(v0*v0)*(pw v1 3) + Ic*k (2) 0*(v0*v0)*(pw v1 2) + Ic*k (2) 0*(v0*v0)*v1 + k (4) 0*(pw (v0*v0) 8)*(pw v1 3) + k (4) 0*(pw (v0*v0) 8)*(pw v1 2) + k (4) 0*(pw (v0*v0) 8)*v1 + k (4) 0*(pw (v0*v0) 8) + k (8) 0*(pw (v0*v0) 7)*(pw v1 3) + k (8) 0*(pw (v0*v0) 7)*(pw v1 2) + k (8) 0*(pw (v0*v0) 7)*v1 + k (8) 0*(pw (v0*v0) 7) + k (-1) 0*(pw (v0*v0) 6)*(pw v1 5) + k (-1) 0*(pw (v0*v0) 6)*(pw v1 4) + k (-7) 0*(pw (v0*v0) 6)*(pw v1 3) + k (-7) 0*(pw (v0*v0) 6)*(pw v1 2) + k (-8) 0*(pw (v0*v0) 6)*v1 + k (-8) 0*(pw (v0*v0) 6) + k (-2) 0*(pw (v0*v0) 5)*(pw v1 5) + k (-2) 0*(pw (v0*v0) 5)*(pw v1 4) + k (106) 0*(pw (v0*v0) 5)*(pw v1 3) + k (106) 0*(pw (v0*v0) 5)*(pw v1 2) + k (104) 0*(pw (v0*v0) 5)*v1 + k (104) 0*(pw (v0*v0) 5) + k (-47) 0*(pw (v0*v0) 4)*(pw v1 5) + k (-47) 0*(pw (v0*v0) 4)*(pw v1 4) + k (-145) 0*(pw (v0*v0) 4)*(pw v1 3) + k (-145) 0*(pw (v0*v0) 4)*(pw v1 2) + k (-192) 0*(pw (v0*v0) 4)*v1 + k (-192) 0*(pw (v0*v0) 4) + k (28) 0*(pw (v0*v0) 3)*(pw v1 5) + k (28) 0*(pw (v0*v0) 3)*(pw v1 4) + k (92) 0*(pw (v0*v0) 3)*(pw v1 3) + k (92) 0*(pw (v0*v0) 3)*(pw v1 2) + k (120) 0*(pw (v0*v0) 3)*v1 + k (120) 0*(pw (v0*v0) 3) + k (1) 0*(pw (v0*v0) 2)*(pw v1 7) + k (1) 0*(pw (v0*v0) 2)*(pw v1 6) + k (-2) 0*(pw (v0*v0) 2)*(pw v1 5) + k (-2) 0*(pw (v0*v0) 2)*(pw v1 4) + k (-6) 0*(pw (v0*v0) 2)*(pw v1 3) + k (-6) 0*(pw (v0*v0) 2)*(pw v1 2) + k (-9) 0*(pw (v0*v0) 2)*v1 + k (-9) 0*(pw (v0*v0) 2) + k (-2) 0*(v0*v0)*(pw v1 5) + k (-2) 0*(v0*v0)*(pw v1 4) + k (-6) 0*(v0*v0)*(pw v1 3) + k (-6) 0*(v0*v0)*(pw v1 2) + k (-8) 0*(v0*v0)*v1 + k (-8) 0*(v0*v0) + k (-1) 0*(pw v1 5) + k (-1) 0*(pw v1 4) + k (-3) 0*(pw v1 3) + k (-3) 0*(pw v1 2) + k (-4) 0*v1 + k (-4) 0

lemma Rx_eval (a y : ℂ) : Rx.eval (env2 a y) = LocalAlg.Rp (a*a) y := by
  simp only [Rx, pw_eval, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, LocalAlg.Rp,
    gc_rat, gc_rat_i]
  ring

/-! ### The ball environments -/

/-- `a ∈ [863785/10⁶, 863787/10⁶]` as a disc. -/
def bA : Ball := ⟨((863786 : ℚ) / 1000000, 0), 1 / 1000000⟩
/-- `y ∈ [1 - 10⁻⁶, 1 + 10⁻⁶]` as a disc. -/
def bY : Ball := ⟨((1 : ℚ), 0), 1 / 1000000⟩
/-- `l ∈ D(301507·10⁻⁷ i, 10⁻⁵)`. -/
def bL : Ball := ⟨((0 : ℚ), (301507 : ℚ) / 10000000), 1 / 100000⟩
/-- The point ball `0`. -/
def bE : Ball := ⟨((0 : ℚ), (0 : ℚ)), 0⟩

/-- Two-variable ball environment `(a,y)`. -/
def benv2 : ℕ → Ball := fun i => if i = 0 then bA else if i = 1 then bY else bE
/-- Three-variable ball environment `(a,y,l₃)`. -/
def benv3 : ℕ → Ball := fun i => if i = 0 then bA else if i = 1 then bY else bL

lemma mem_bA {a : ℝ} (h1 : (863785 : ℝ) / 1000000 ≤ a)
    (h2 : a ≤ (863787 : ℝ) / 1000000) : bA.Mem (a : ℂ) := by
  have e : gc (((863786 : ℚ) / 1000000 : ℚ), (0 : ℚ))
      = ((863786 : ℝ) / 1000000 : ℂ) := by
    apply Complex.ext <;> simp [gc]
  have h : ‖(a : ℂ) - gc ((863786 : ℚ) / 1000000, 0)‖ = |a - (863786 : ℝ) / 1000000| := by
    rw [e, show (a : ℂ) - ((863786 : ℝ) / 1000000 : ℂ)
        = ((a - (863786 : ℝ) / 1000000 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _
  show ‖(a : ℂ) - gc ((863786 : ℚ) / 1000000, 0)‖ ≤ ((1 / 1000000 : ℚ) : ℝ)
  rw [h]
  have : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by norm_num
  rw [this, abs_le]
  constructor <;> linarith

lemma mem_bY {y : ℝ} (h : |y - 1| ≤ (1 : ℝ) / 1000000) : bY.Mem (y : ℂ) := by
  have e : gc ((1 : ℚ), (0 : ℚ)) = (1 : ℂ) := by
    apply Complex.ext <;> simp [gc]
  have h' : ‖(y : ℂ) - gc ((1 : ℚ), (0 : ℚ))‖ = |y - 1| := by
    rw [e, show (y : ℂ) - (1 : ℂ) = ((y - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _
  show ‖(y : ℂ) - gc ((1 : ℚ), (0 : ℚ))‖ ≤ ((1 / 1000000 : ℚ) : ℝ)
  rw [h']
  have : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by norm_num
  rw [this]
  exact h

lemma mem_bL {l : ℂ} (h : ‖l - Complex.I * ((301507 : ℝ) / 10000000)‖ ≤ (1 : ℝ) / 100000) :
    bL.Mem l := by
  have e : gc ((0 : ℚ), (301507 : ℚ) / 10000000) = Complex.I * ((301507 : ℝ) / 10000000) := by
    apply Complex.ext <;> simp [gc]
  show ‖l - gc ((0 : ℚ), (301507 : ℚ) / 10000000)‖ ≤ ((1 / 100000 : ℚ) : ℝ)
  rw [e]
  have : ((1 / 100000 : ℚ) : ℝ) = 1 / 100000 := by norm_num
  rw [this]
  exact h

lemma mem_benv2 {a y : ℂ} {ar yr : ℝ} (ha : ar = a) (hy : yr = y)
    (h1 : (863785 : ℝ) / 1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ) / 1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ) / 1000000) :
    ∀ i, (benv2 i).Mem ((env2 a y) i) := by
  intro i
  by_cases h0 : i = 0
  · have : ar = a := ha
    subst h0
    simp only [benv2, env2, ite_true]
    rw [← ha]
    exact mem_bA h1 h2
  · by_cases h1' : i = 1
    · subst h1'
      simp only [benv2, env2, ite_true, ite_false]
      rw [← hy]
      exact mem_bY h3
    · have hb : benv2 i = bE := by simp [benv2, h0, h1']
      have he : env2 a y i = 0 := by simp [env2, h0, h1']
      rw [hb, he]
      have hz : gc ((0 : ℚ), (0 : ℚ)) = (0 : ℂ) := by apply Complex.ext <;> simp [gc]
      show ‖(0 : ℂ) - gc ((0 : ℚ), (0 : ℚ))‖ ≤ ((0 : ℚ) : ℝ)
      rw [hz]
      simp

lemma mem_benv3 {a y l : ℂ} {ar yr : ℝ}  (ha : ar = a) (hy : yr = y)
    (h1 : (863785 : ℝ) / 1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ) / 1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ) / 1000000)
    (hl : ‖l - Complex.I * ((301507 : ℝ) / 10000000)‖ ≤ (1 : ℝ) / 100000) :
    ∀ i, (benv3 i).Mem ((env3 a y l) i) := by
  intro i
  by_cases h0 : i = 0
  · subst h0
    simp only [benv3, env3, ite_true]
    rw [← ha]
    exact mem_bA h1 h2
  · by_cases h1' : i = 1
    · subst h1'
      simp only [benv3, env3, ite_true, ite_false]
      rw [← hy]
      exact mem_bY h3
    · have hb : benv3 i = bL := by simp [benv3, h0, h1']
      have he : env3 a y l i = l := by simp [env3, h0, h1']
      rw [hb, he]
      exact mem_bL hl

/-! ### The expressions entering the certificate -/

def E1x : Ex := k 1 0 + (v0*v0)*(k 1 0 + v0*v0)*(Ic*v1) + (Ic*v1)*(Ic*v1)

lemma E1x_eval (a y : ℂ) : E1x.eval (env2 a y) = E1 a (I*y) := by
  simp only [E1x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, E1, gc_rat, gc_rat_i]
  ring

def E2x : Ex := (Ic*v1)*(k 1 0 + -(v0*v0))*((v0*v0)*((Ic*v1)*(Ic*v1) + Ic*v1 + k 1 0) + Ic*v1)

lemma E2x_eval (a y : ℂ) : E2x.eval (env2 a y) = E2 a (I*y) := by
  simp only [E2x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, E2, gc_rat, gc_rat_i]
  ring

def E3x : Ex := (v0*v0)*(Ic*v1)*(Ic*v1)*(Ic*v1)*(k 1 0 + -(v0*v0))*(k 1 0 + -(v0*v0))*(k 1 0 + -(v0*v0))

lemma E3x_eval (a y : ℂ) : E3x.eval (env2 a y) = E3 a (I*y) := by
  simp only [E3x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, E3, gc_rat, gc_rat_i]
  ring

def Scx : Ex := -((Ic*v1)*(k 1 0 + -(v0))*((k 1 0 + v0)*(Ic*v1) + (v0*v0)*(k 1 0 + -(v0))))

lemma Scx_eval (a y : ℂ) : Scx.eval (env2 a y) = Sc a (I*y) := by
  simp only [Scx, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, Sc, gc_rat, gc_rat_i]
  ring

def T0x : Ex := (v0*v0)*(Ic*v1)*(Ic*v1)*(Ic*v1)*(k 1 0 + -(v0))*(k 1 0 + -(v0))*(k 1 0 + -(v0))*(k 1 0 + v0)

lemma T0x_eval (a y : ℂ) : T0x.eval (env2 a y) = T0 a (I*y) := by
  simp only [T0x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, T0, gc_rat, gc_rat_i]
  ring

/-- `x₀ = i·301507/10⁷`, the approximate small root. -/
def x0x : Ex := Ic * k ((301507 : ℚ) / 10000000) 0

/-- `P(x₀) = x₀³ - E₁x₀² + E₂x₀ - E₃`. -/
def Px : Ex := x0x*x0x*x0x + -(E1x*x0x*x0x) + E2x*x0x + -(E3x)

lemma Px_eval (a y : ℂ) :
    Px.eval (env2 a y) = (I * ((301507 : ℂ) / 10000000))^3
      - E1 a (I*y) * (I * ((301507 : ℂ) / 10000000))^2
      + E2 a (I*y) * (I * ((301507 : ℂ) / 10000000)) - E3 a (I*y) := by
  simp only [Px, x0x, E1x, E2x, E3x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : E2 a (I*y) = (I*y)*(1-a^2)*(a^2*((I*y)^2 + (I*y) + 1) + (I*y)) := rfl
  have h3 : E3 a (I*y) = a^2*(I*y)^3*(1-a^2)^3 := rfl
  rw [h1, h2, h3]
  ring

/-- `P'(x₀) = 3x₀² - 2E₁x₀ + E₂`. -/
def Pdx : Ex := k 3 0*x0x*x0x + -(k 2 0*E1x*x0x) + E2x

lemma Pdx_eval (a y : ℂ) :
    Pdx.eval (env2 a y) = 3*(I * ((301507 : ℂ) / 10000000))^2
      - 2 * E1 a (I*y) * (I * ((301507 : ℂ) / 10000000)) + E2 a (I*y) := by
  simp only [Pdx, x0x, E1x, E2x, k, v0, v1, Ic, Ex.eval, env2_0, env2_1, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : E2 a (I*y) = (I*y)*(1-a^2)*(a^2*((I*y)^2 + (I*y) + 1) + (I*y)) := rfl
  rw [h1, h2]
  ring

/-- `G = 3l² - 2E₁l + E₂` at `l = l₃`. -/
def Gx : Ex := k 3 0*v2*v2 + -(k 2 0*E1x*v2) + E2x

lemma Gx_eval (a y l : ℂ) :
    Gx.eval (env3 a y l) = 3*l^2 - 2*E1 a (I*y)*l + E2 a (I*y) := by
  simp only [Gx, E1x, E2x, k, v0, v1, v2, Ic, Ex.eval, env3_0, env3_1, env3_2,
    gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : E2 a (I*y) = (I*y)*(1-a^2)*(a^2*((I*y)^2 + (I*y) + 1) + (I*y)) := rfl
  rw [h1, h2]
  ring

/-- `u₁ = E₁ + S_c`. -/
def u1x : Ex := E1x + Scx

lemma u1x_eval (a y : ℂ) : u1x.eval (env3 a y 0) = E1 a (I*y) + Sc a (I*y) := by
  simp only [u1x, E1x, Scx, k, v0, v1, Ic, Ex.eval, env3_0, env3_1, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : Sc a (I*y) = -((I*y)*(1-a)*((1+a)*(I*y) + a^2*(1-a))) := rfl
  rw [h1, h2]
  ring

/-- `c₃ = (l² + S_c l + T₀)/G`. -/
def c3x : Ex := (v2*v2 + Scx*v2 + T0x) * Gx⁻¹

lemma c3x_eval (a y l : ℂ) :
    c3x.eval (env3 a y l) = (l^2 + Sc a (I*y)*l + T0 a (I*y))
      * (3*l^2 - 2*E1 a (I*y)*l + E2 a (I*y))⁻¹ := by
  simp only [c3x, Gx, Scx, T0x, E1x, E2x, k, v0, v1, v2, Ic, Ex.eval,
    env3_0, env3_1, env3_2, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : E2 a (I*y) = (I*y)*(1-a^2)*(a^2*((I*y)^2 + (I*y) + 1) + (I*y)) := rfl
  have h3 : Sc a (I*y) = -((I*y)*(1-a)*((1+a)*(I*y) + a^2*(1-a))) := rfl
  have h4 : T0 a (I*y) = a^2*(I*y)^3*(1-a)^3*(1+a) := rfl
  rw [h1, h2, h3, h4]
  ring

/-- `μ = (E₁ - l₃)/2`. -/
def mux : Ex := (E1x + -(v2)) * (k 2 0)⁻¹

lemma mux_eval (a y l : ℂ) : mux.eval (env3 a y l) = (E1 a (I*y) - l) / 2 := by
  simp only [mux, E1x, k, v0, v1, v2, Ic, Ex.eval, env3_0, env3_1, env3_2, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  rw [h1]
  ring

/-- `e = m - μ`. -/
def ex : Ex := (u1x + -(c3x*v2)) * (k 1 0 + -(c3x))⁻¹ + -(mux)

lemma ex_eval (a y l : ℂ) :
    ex.eval (env3 a y l) = ((E1 a (I*y) + Sc a (I*y)) - c3x.eval (env3 a y l) * l)
      * (1 - c3x.eval (env3 a y l))⁻¹ - (E1 a (I*y) - l)/2 := by
  simp only [ex, mux, u1x, E1x, Scx, k, v0, v1, v2, Ic, Ex.eval, env3_0, env3_1,
    env3_2, gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : Sc a (I*y) = -((I*y)*(1-a)*((1+a)*(I*y) + a^2*(1-a))) := rfl
  rw [h1, h2]
  ring

/-! ### Reading off real/imaginary bounds from a ball enclosure -/

lemma re_bounds {z : ℂ} {c : GQ} {ρ : ℝ} (h : ‖z - gc c‖ ≤ ρ) :
    (c.1 : ℝ) - ρ ≤ z.re ∧ z.re ≤ (c.1 : ℝ) + ρ := by
  have h1 : |z.re - (c.1 : ℝ)| ≤ ‖z - gc c‖ := by
    have := Complex.abs_re_le_norm (z - gc c)
    simpa [Complex.sub_re, gc] using this
  have h2 := le_trans h1 h
  rw [abs_le] at h2
  constructor <;> linarith

lemma im_bounds {z : ℂ} {c : GQ} {ρ : ℝ} (h : ‖z - gc c‖ ≤ ρ) :
    (c.2 : ℝ) - ρ ≤ z.im ∧ z.im ≤ (c.2 : ℝ) + ρ := by
  have h1 : |z.im - (c.2 : ℝ)| ≤ ‖z - gc c‖ := by
    have := Complex.abs_im_le_norm (z - gc c)
    simpa [Complex.sub_im, gc] using this
  have h2 := le_trans h1 h
  rw [abs_le] at h2
  constructor <;> linarith

lemma norm_le_of_mem {z : ℂ} {c : GQ} {ρ : ℝ} (h : ‖z - gc c‖ ≤ ρ) :
    ‖z‖ ≤ (gnb c : ℝ) + ρ := by
  calc ‖z‖ = ‖gc c + (z - gc c)‖ := by ring_nf
    _ ≤ ‖gc c‖ + ‖z - gc c‖ := norm_add_le _ _
    _ ≤ (gnb c : ℝ) + ρ := by
        have := norm_gc_le c
        linarith

/-! ### The kernel-checked enclosures -/

/-- `R(a²,y)` lies within `10⁻²` of `7.863 i`. -/
lemma chk_R : Rx.chk benv2 ((0 : ℚ), (7863 : ℚ) / 1000) (1 / 100) = true := by
  decide +kernel

/-- `P(i·301507/10⁷)` lies within `10⁻⁶` of `0`. -/
lemma chk_P : Px.chk benv2 ((0 : ℚ), (0 : ℚ)) (1 / 1000000) = true := by
  decide +kernel

/-- `P'(i·301507/10⁷)` lies within `10⁻³` of `-0.3675`. -/
lemma chk_Pd : Pdx.chk benv2 ((-3675 : ℚ) / 10000, (0 : ℚ)) (1 / 1000) = true := by
  decide +kernel

/-- `G` lies within `10⁻³` of `-0.3675`. -/
lemma chk_G : Gx.chk benv3 ((-3675 : ℚ) / 10000, (0 : ℚ)) (1 / 1000) = true := by
  decide +kernel

/-- `c₃` lies within `10⁻³` of `0.001338 - 0.011266 i`. -/
lemma chk_c3 : c3x.chk benv3 ((1338 : ℚ) / 1000000, (-11266 : ℚ) / 1000000) (1 / 1000) = true := by
  decide +kernel

/-- `e` lies within `10⁻³` of `0.2684 + 0.6513 i`. -/
lemma chk_e : ex.chk benv3 ((2684 : ℚ) / 10000, (6513 : ℚ) / 10000) (1 / 1000) = true := by
  decide +kernel

/-! ## Part 4: the location of `a0` and the sign of `octic (a²)` -/

section Location

/-- The difference quotient of `octic` at `0.746`, as a polynomial in `u = x - 0.746`,
`v = y - 0.746`; all of its coefficients are positive. -/
noncomputable def octicQ (u v : ℝ) : ℝ :=
  (771848144542387359/122070312500000000) + (70483632950969073/3906250000000000)*v + (70483632950969073/3906250000000000)*u + (96628660218013/1953125000000)*v^2 + (96628660218013/1953125000000)*u*v + (96628660218013/1953125000000)*u^2 + (518909309987/6250000000)*v^3 + (518909309987/6250000000)*u*v^2 + (518909309987/6250000000)*u^2*v + (518909309987/6250000000)*u^3 + (248713611/3906250)*v^4 + (248713611/3906250)*u*v^3 + (248713611/3906250)*u^2*v^2 + (248713611/3906250)*u^3*v + (248713611/3906250)*u^4 + (1501653/62500)*v^5 + (1501653/62500)*u*v^4 + (1501653/62500)*u^2*v^3 + (1501653/62500)*u^3*v^2 + (1501653/62500)*u^4*v + (1501653/62500)*u^5 + (996/125)*v^6 + (996/125)*u*v^5 + (996/125)*u^2*v^4 + (996/125)*u^3*v^3 + (996/125)*u^4*v^2 + (996/125)*u^5*v + (996/125)*u^6 + (1)*v^7 + (1)*u*v^6 + (1)*u^2*v^5 + (1)*u^3*v^4 + (1)*u^4*v^3 + (1)*u^5*v^2 + (1)*u^6*v + (1)*u^7

lemma octicQ_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 < octicQ u v := by
  unfold octicQ
  positivity

lemma octic_lt_of_lt {x y : ℝ} (hx : (0.746 : ℝ) ≤ x) (hxy : x < y) (hy : y ≤ 0.747) :
    octic x < octic y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = 0.746 + u := ⟨x - 0.746, by linarith, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ y = 0.746 + v := ⟨y - 0.746, by linarith, by ring⟩
  have h : octic (0.746 + v) - octic (0.746 + u) = (v - u) * octicQ u v := by
    unfold octic octicQ
    ring
  have hq := octicQ_pos hu hv
  have huv : 0 < v - u := by linarith
  nlinarith

lemma octic_strictMonoOn : StrictMonoOn octic (Set.Icc (0.746 : ℝ) 0.747) := by
  intro x hx y hy hxy
  exact octic_lt_of_lt hx.1 hxy hy.2

/-- Every critical coupling lies in `[0.863785, 0.863786]`. -/
lemma a0_mem {a0 : ℝ} (h : IsACritical a0) :
    (863785 : ℝ)/1000000 ≤ a0 ∧ a0 ≤ (863786 : ℝ)/1000000 := by
  obtain ⟨h0, h1, ho⟩ := h
  obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0^2) (by positivity) ho
  have hs : a0^2 ∈ Set.Icc (0.746 : ℝ) 0.747 := ⟨by linarith, by linarith⟩
  have hα : octic ((863785/1000000 : ℝ)^2) < 0 := by unfold octic; norm_num
  have hβ : 0 < octic ((863786/1000000 : ℝ)^2) := by unfold octic; norm_num
  have hαm : (863785/1000000 : ℝ)^2 ∈ Set.Icc (0.746 : ℝ) 0.747 := by
    constructor <;> norm_num
  have hβm : (863786/1000000 : ℝ)^2 ∈ Set.Icc (0.746 : ℝ) 0.747 := by
    constructor <;> norm_num
  constructor
  · by_contra hc
    push Not at hc
    have hlt : a0^2 < (863785/1000000 : ℝ)^2 := pow_lt_pow_left₀ hc (le_of_lt h0) (by norm_num)
    have := octic_strictMonoOn hs hαm hlt
    rw [ho] at this
    linarith
  · by_contra hc
    push Not at hc
    have hlt : (863786/1000000 : ℝ)^2 < a0^2 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have := octic_strictMonoOn hβm hs hlt
    rw [ho] at this
    linarith

/-- `octic (a²) ≥ 0` on the box, for `a ≥ a0`. -/
lemma octic_sq_nonneg {a0 a : ℝ} (h : IsACritical a0) (ha : a0 ≤ a)
    (ha2 : a ≤ a0 + 1/1000000) : 0 ≤ octic (a^2) := by
  have h0 : 0 < a0 := h.1
  have ho : octic (a0^2) = 0 := h.2.2
  obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0^2) (by positivity) ho
  have hs : a0^2 ∈ Set.Icc (0.746 : ℝ) 0.747 := ⟨by linarith, by linarith⟩
  have ha0 : a0 ≤ (863786 : ℝ)/1000000 := (a0_mem h).2
  have hs2 : a^2 ∈ Set.Icc (0.746 : ℝ) 0.747 := by
    constructor
    · nlinarith [a0_mem h |>.1, h0]
    · nlinarith
  have hle : a0^2 ≤ a^2 := by nlinarith
  have := (octic_strictMonoOn).le_iff_le hs hs2 |>.2 hle
  rw [ho] at this
  exact this

end Location

/-! ## Part 5: reading the certificate off the box -/

section Extraction

variable {ar yr : ℝ} {l : ℂ}

lemma P_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) :
    ‖(Complex.I * ((301507 : ℂ)/10000000))^3
      - E1 (ar : ℂ) (I*yr) * (Complex.I * ((301507 : ℂ)/10000000))^2
      + E2 (ar : ℂ) (I*yr) * (Complex.I * ((301507 : ℂ)/10000000)) - E3 (ar : ℂ) (I*yr)‖
      ≤ 1/1000000 := by
  have hmem := mem_benv2 (a := (ar:ℂ)) (y := (yr:ℂ)) rfl rfl h1 h2 h3
  have := Ex.chk_sound (env2 (ar:ℂ) (yr:ℂ)) benv2 hmem Px ((0:ℚ),(0:ℚ)) (1/1000000) chk_P
  rw [Px_eval] at this
  have hr : ((1/1000000 : ℚ) : ℝ) = 1/1000000 := by norm_num
  rw [hr] at this
  have hzero : gc ((0:ℚ),(0:ℚ)) = (0:ℂ) := by apply Complex.ext <;> simp [gc]
  rw [hzero, sub_zero] at this
  exact this

lemma Pd_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) :
    ‖3*(Complex.I * ((301507 : ℂ)/10000000))^2
      - 2 * E1 (ar : ℂ) (I*yr) * (Complex.I * ((301507 : ℂ)/10000000)) + E2 (ar : ℂ) (I*yr)
      - gc (((-3675 : ℚ)/10000), (0:ℚ))‖ ≤ 1/1000 := by
  have hmem := mem_benv2 (a := (ar:ℂ)) (y := (yr:ℂ)) rfl rfl h1 h2 h3
  have := Ex.chk_sound (env2 (ar:ℂ) (yr:ℂ)) benv2 hmem Pdx (((-3675 : ℚ)/10000), (0:ℚ)) (1/1000) chk_Pd
  rw [Pdx_eval] at this
  have hr : ((1/1000 : ℚ) : ℝ) = 1/1000 := by norm_num
  rwa [hr] at this

end Extraction

section Extraction2

variable {ar yr : ℝ} {l : ℂ}

lemma G_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖(3*l^2 - 2*E1 (ar:ℂ) (I*yr)*l + E2 (ar:ℂ) (I*yr)) - gc (((-3675:ℚ)/10000), (0:ℚ))‖
      ≤ 1/1000 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem Gx (((-3675:ℚ)/10000), (0:ℚ)) (1/1000) chk_G
  rw [Gx_eval] at this
  have hr : ((1/1000 : ℚ) : ℝ) = 1/1000 := by norm_num
  rwa [hr] at this

lemma c3_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖(l^2 + Sc (ar:ℂ) (I*yr)*l + T0 (ar:ℂ) (I*yr))
        * (3*l^2 - 2*E1 (ar:ℂ) (I*yr)*l + E2 (ar:ℂ) (I*yr))⁻¹
      - gc (((1338:ℚ)/1000000), ((-11266:ℚ)/1000000))‖ ≤ 1/1000 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem c3x
    (((1338:ℚ)/1000000), ((-11266:ℚ)/1000000)) (1/1000) chk_c3
  rw [c3x_eval] at this
  have hr : ((1/1000 : ℚ) : ℝ) = 1/1000 := by norm_num
  rwa [hr] at this

lemma e_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖((E1 (ar:ℂ) (I*yr) + Sc (ar:ℂ) (I*yr))
        - ((l^2 + Sc (ar:ℂ) (I*yr)*l + T0 (ar:ℂ) (I*yr))
            * (3*l^2 - 2*E1 (ar:ℂ) (I*yr)*l + E2 (ar:ℂ) (I*yr))⁻¹) * l)
        * (1 - (l^2 + Sc (ar:ℂ) (I*yr)*l + T0 (ar:ℂ) (I*yr))
            * (3*l^2 - 2*E1 (ar:ℂ) (I*yr)*l + E2 (ar:ℂ) (I*yr))⁻¹)⁻¹
      - (E1 (ar:ℂ) (I*yr) - l)/2
      - gc (((2684:ℚ)/10000), ((6513:ℚ)/10000))‖ ≤ 1/1000 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem ex
    (((2684:ℚ)/10000), ((6513:ℚ)/10000)) (1/1000) chk_e
  rw [ex_eval, c3x_eval] at this
  have hr : ((1/1000 : ℚ) : ℝ) = 1/1000 := by norm_num
  rwa [hr] at this

lemma R_bound (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) :
    ‖LocalAlg.Rp ((ar:ℂ)^2) (yr:ℂ) - gc ((0:ℚ), ((7863:ℚ)/1000))‖ ≤ 1/100 := by
  have hmem := mem_benv2 (a := (ar:ℂ)) (y := (yr:ℂ)) rfl rfl h1 h2 h3
  have := Ex.chk_sound (env2 (ar:ℂ) (yr:ℂ)) benv2 hmem Rx ((0:ℚ), ((7863:ℚ)/1000)) (1/100) chk_R
  rw [Rx_eval] at this
  have hr : ((1/100 : ℚ) : ℝ) = 1/100 := by norm_num
  rw [hr] at this
  simpa [pow_two] using this

lemma E1_I_eq (a y : ℝ) :
    E1 (a:ℂ) (I*y) = ((1 - y^2 : ℝ) : ℂ) + ((a^2*(1+a^2)*y : ℝ) : ℂ) * I := by
  have h1 : ((a:ℂ)^2 * (1 + (a:ℂ)^2) : ℂ) = ((a^2*(1+a^2) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (I * (y:ℂ))^2 = ((-(y^2) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; ring
  unfold E1
  rw [h1, h2]
  push_cast
  ring

lemma E1_re (a y : ℝ) : (E1 (a:ℂ) (I*y)).re = 1 - y^2 := by
  rw [E1_I_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

lemma E1_im (a y : ℝ) : (E1 (a:ℂ) (I*y)).im = a^2*(1+a^2)*y := by
  rw [E1_I_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
  ring

end Extraction2

/-- The deflated discriminant `δ` as an expression. -/
def deltax : Ex := (E1x + -(v2))*(E1x + -(v2)) + (k (-4) 0)*((v2*v2) + -(E1x*v2) + E2x)

lemma deltax_eval (a y l : ℂ) :
    deltax.eval (env3 a y l) = (E1 a (I*y) - l)^2 - 4*(l^2 - E1 a (I*y)*l + E2 a (I*y)) := by
  simp only [deltax, E1x, E2x, k, v0, v1, v2, Ic, Ex.eval, env3_0, env3_1, env3_2,
    gc_rat, gc_rat_i]
  have h1 : E1 a (I*y) = 1 + a^2*(1+a^2)*(I*y) + (I*y)^2 := rfl
  have h2 : E2 a (I*y) = (I*y)*(1-a^2)*(a^2*((I*y)^2 + (I*y) + 1) + (I*y)) := rfl
  rw [h1, h2]
  ring

/-- `|δ| ≤ 1/2500` on the ball. -/
lemma chk_delta : deltax.chk benv3 ((0 : ℚ), (0 : ℚ)) (1 / 2500) = true := by
  decide +kernel

lemma delta_bound {ar yr : ℝ} {l : ℂ} (h1 : (863785 : ℝ)/1000000 ≤ ar) (h2 : ar ≤ (863787 : ℝ)/1000000)
    (h3 : |yr - 1| ≤ (1 : ℝ)/1000000) (hl : ‖l - I*((301507:ℝ)/10000000)‖ ≤ 1/100000) :
    ‖(E1 (ar:ℂ) (I*yr) - l)^2 - 4*(l^2 - E1 (ar:ℂ) (I*yr)*l + E2 (ar:ℂ) (I*yr))‖
      ≤ 1/2500 := by
  have hmem := mem_benv3 (a := (ar:ℂ)) (y := (yr:ℂ)) (l := l) (ar := ar) (yr := yr) rfl rfl h1 h2 h3 hl
  have := Ex.chk_sound (env3 (ar:ℂ) (yr:ℂ) l) benv3 hmem deltax ((0:ℚ),(0:ℚ)) (1/2500) chk_delta
  rw [deltax_eval] at this
  have hr : ((1/2500 : ℚ) : ℝ) = 1/2500 := by norm_num
  rw [hr] at this
  have hz : gc ((0:ℚ),(0:ℚ)) = (0:ℂ) := by apply Complex.ext <;> simp [gc]
  rw [hz, sub_zero] at this
  exact this

/-! ## Part 7: the construction of the certificate on the punctured box -/

/-- `Re H = 4·octic(a²) + (y-1)·Re R`. -/
lemma re_H (o dy : ℝ) (R : ℂ) :
    ((((4:ℝ):ℂ)*(o:ℂ) + ((dy:ℝ):ℂ)*R)).re = 4*o + dy*R.re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

/-- `Im H = (y-1)·Im R`. -/
lemma im_H (o dy : ℝ) (R : ℂ) :
    ((((4:ℝ):ℂ)*(o:ℂ) + ((dy:ℝ):ℂ)*R)).im = dy*R.im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  ring

lemma octC_eq (a : ℝ) : LocalAlg.octC ((a:ℂ)^2) = ((octic (a^2) : ℝ) : ℂ) := by
  unfold LocalAlg.octC octic
  push_cast
  ring

/-- `H = 4·octic(a²) + (y-1)·R(a²,y)`, in the form used for the real/imaginary calculus. -/
noncomputable def Hfun (a y : ℝ) : ℂ :=
  ((4:ℝ):ℂ)*((octic (a^2)):ℂ) + ((y-1:ℝ):ℂ) * LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)

lemma H_eq (a y : ℝ) :
    4 * LocalAlg.octC ((a:ℂ)^2) + ((y:ℂ) - 1) * LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)
      = Hfun a y := by
  unfold Hfun
  rw [octC_eq]
  push_cast
  ring

/-- The exact form of the discriminant identity used by `LocalAlg.delta_sector`. -/
lemma delta_eq (a y : ℝ) {l3 : ℂ}
    (hroot : l3^3 - E1 (a:ℂ) (I*y)*l3^2 + E2 (a:ℂ) (I*y)*l3 - E3 (a:ℂ) (I*y) = 0) :
    deltafun a y l3 * (Gfun a y l3)^2 = ((-(y^2*(1-a^2)^2) : ℝ) : ℂ) * Hfun a y := by
  have h1 : deltafun a y l3 * (Gfun a y l3)^2
      = LocalAlg.discC (E1 (a:ℂ) (I*y)) (E2 (a:ℂ) (I*y)) (E3 (a:ℂ) (I*y)) := by
    unfold deltafun Gfun
    exact LocalAlg.disc_root _ _ _ l3 hroot
  have hc0 : -(y * (1 - (a:ℂ)^2))^2 = ((-(y^2*(1-a^2)^2) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, LocalAlg.disc_id, hc0, H_eq]

/-- **The certificate exists on the punctured box.** -/
theorem LocalCert.of_box {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha2 : a ≤ a0 + 1/1000000) (hy : |y - 1| ≤ 1/1000000)
    (hne : (a, y) ≠ (a0, 1)) : Nonempty (LocalCert a y) := by
  obtain ⟨ha0lo, ha0hi⟩ := a0_mem hcrit
  have hlo : (863785:ℝ)/1000000 ≤ a := le_trans ha0lo ha
  have hhi : a ≤ (863787:ℝ)/1000000 := by linarith
  have hoctic : 0 ≤ octic (a^2) := octic_sq_nonneg hcrit ha ha2
  have h0a : 0 < a := lt_of_lt_of_le hcrit.1 ha
  have ha1 : a < 1 := by linarith
  have hypos : 0 < y := by rw [abs_le] at hy; linarith
  -- the small root
  have hP := P_bound (ar := a) (yr := y) hlo hhi hy
  have hPd := Pd_bound (ar := a) (yr := y) hlo hhi hy
  have hPdn : (1/3 : ℝ) ≤ ‖3*(I * ((301507 : ℂ)/10000000))^2
      - 2 * E1 (a:ℂ) (I*y) * (I * ((301507 : ℂ)/10000000)) + E2 (a:ℂ) (I*y)‖ := by
    have hgc : ‖gc (((-3675 : ℚ)/10000), (0:ℚ))‖ = 3675/10000 := by
      rw [show gc (((-3675:ℚ)/10000), (0:ℚ)) = ((-(3675/10000) : ℝ) : ℂ) by
        apply Complex.ext <;> simp [gc] <;> norm_num]
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have h1 := norm_sub_norm_le (gc (((-3675 : ℚ)/10000), (0:ℚ)))
      (3*(I * ((301507 : ℂ)/10000000))^2 - 2 * E1 (a:ℂ) (I*y) * (I * ((301507 : ℂ)/10000000))
        + E2 (a:ℂ) (I*y))
    rw [norm_sub_rev] at h1
    linarith [hPd, h1, hgc]
  obtain ⟨l3, hroot, hclose⟩ := LocalAlg.exists_root_near (E1 (a:ℂ) (I*y)) (E2 (a:ℂ) (I*y))
    (E3 (a:ℂ) (I*y)) (I * ((301507 : ℂ)/10000000)) (ε := 1/1000000) (m := 1/3)
    (by norm_num) (by norm_num) hP hPdn
  have hclose' : ‖l3 - I*((301507:ℝ)/10000000)‖ ≤ 1/100000 := by
    refine le_trans hclose ?_
    have h : (3:ℝ) * (1/1000000) / (1/3) = 9/1000000 := by norm_num
    rw [h]
    norm_num
  have hl3n : ‖l3‖ ≤ 31/1000 := by
    have hx : ‖I*((301507:ℝ)/10000000)‖ ≤ 301507/10000000 := by
      rw [norm_mul]
      have hI : ‖(I : ℂ)‖ = 1 := by simp
      rw [hI, one_mul]
      have h : ((301507:ℝ)/10000000 : ℂ) = ((301507/10000000 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc ‖l3‖ ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ + ‖I*((301507:ℝ)/10000000)‖ := by
          have := norm_add_le (l3 - I*((301507:ℝ)/10000000)) (I*((301507:ℝ)/10000000))
          simpa using this
      _ ≤ 1/100000 + 301507/10000000 := by linarith
      _ ≤ 31/1000 := by norm_num
  -- `H` and the sector condition
  have hR := R_bound (ar := a) (yr := y) hlo hhi hy
  obtain ⟨hRr1, hRr2⟩ := re_bounds hR
  obtain ⟨hRi1, hRi2⟩ := im_bounds hR
  have hRr1' : -(1/100) ≤ (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re := by simpa using hRr1
  have hRr2' : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re ≤ 1/100 := by simpa using hRr2
  have hRi1' : 7863/1000 - 1/100 ≤ (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im := by simpa using hRi1
  have hRi2' : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im ≤ 7863/1000 + 1/100 := by simpa using hRi2
  have hHre : -( |(Hfun a y).im| )/10 ≤ (Hfun a y).re := by
    rw [Hfun, re_H, im_H]
    have h4 : |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re| ≤ 1/100 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| ≤ 7873/1000 := by
      rw [abs_le]; constructor <;> linarith
    have h5 : (y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re ≥ -(|y-1| * (1/100)) := by
      have h6 : (y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re
          ≥ -(|(y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re|) := neg_abs_le _
      rw [abs_mul] at h6
      have h7 : |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).re| ≤ |y-1| * (1/100) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      linarith
    have h6 : |y-1| * (7853/1000) ≤ |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith [hRi1'])]
      linarith
    have h7 : |(y-1) * (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| = |y-1| * |(LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im| :=
      abs_mul _ _
    rw [h7]
    nlinarith [h3, h5, h6, abs_nonneg (y-1), hoctic]
  have hHne : Hfun a y ≠ 0 := by
    by_cases hy1 : y = 1
    · -- `y = 1`: `H = 4·octic(a²)·1` and `a ≠ a0`
      have hane : a ≠ a0 := by
        intro h; exact hne (by simp [h, hy1])
      have hlt : a0 < a := lt_of_le_of_ne ha (Ne.symm hane)
      have hmem0 : a0^2 ∈ Set.Icc (0.746:ℝ) 0.747 := by
        obtain ⟨hb1, hb2⟩ := octic_root_bounds (s := a0^2) (by positivity) hcrit.2.2
        constructor <;> linarith
      have hmem1 : a^2 ∈ Set.Icc (0.746:ℝ) 0.747 := by
        constructor
        · nlinarith [ha0lo, hcrit.1]
        · nlinarith
      have hsq : a0^2 < a^2 := by nlinarith
      have hlt2 := octic_strictMonoOn hmem0 hmem1 hsq
      rw [hcrit.2.2] at hlt2
      -- H = ↑(4*octic(a²)), nonzero
      have hHval : Hfun a y = ((4 * octic (a^2) : ℝ) : ℂ) := by
        unfold Hfun
        rw [hy1]
        push_cast
        ring
      rw [hHval]
      simp only [Ne, Complex.ofReal_eq_zero]
      linarith
    · -- `y ≠ 1`: `Im H = (y-1)·Im R ≠ 0`
      intro h0
      have h1 : (Hfun a y).im = 0 := by rw [h0]; simp
      rw [Hfun, im_H] at h1
      have h2 : (LocalAlg.Rp ((a:ℂ)^2) (y:ℂ)).im ≠ 0 := by linarith [hRi1']
      have h3 : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      exact mul_ne_zero h3 h2 h1
  -- `G` bounds
  have hG := G_bound (ar := a) (yr := y) (l := l3) hlo hhi hy hclose'
  obtain ⟨hGr1, hGr2⟩ := re_bounds hG
  obtain ⟨hGi1, hGi2⟩ := im_bounds hG
  have hGr1' : -(3675/10000) - 1/1000 ≤ (Gfun a y l3).re := by
    have e : (Gfun a y l3).re = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).re := rfl
    rw [e]; linarith [hGr1]
  have hGr2' : (Gfun a y l3).re ≤ -(3675/10000) + 1/1000 := by
    have e : (Gfun a y l3).re = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).re := rfl
    rw [e]; linarith [hGr2]
  have hGi1' : -(1/1000) ≤ (Gfun a y l3).im := by
    have e : (Gfun a y l3).im = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).im := rfl
    rw [e]; linarith [hGi1]
  have hGi2' : (Gfun a y l3).im ≤ 1/1000 := by
    have e : (Gfun a y l3).im = (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)).im := rfl
    rw [e]; linarith [hGi2]
  have hGre : (Gfun a y l3).re < 0 := by linarith
  have hGim : |(Gfun a y l3).im| ≤ |(Gfun a y l3).re| / 100 := by
    have h1 : |(Gfun a y l3).re| = -(Gfun a y l3).re := abs_of_neg hGre
    rw [h1]
    have h2 : |(Gfun a y l3).im| ≤ 1/1000 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  -- `delta_sector`
  have hc0neg : (-(y^2*(1-a^2)^2) : ℝ) < 0 := by
    have h1 : 0 < 1 - a^2 := by nlinarith
    have hy2 : 0 < y^2 := pow_pos hypos 2
    have h12 : 0 < (1 - a^2)^2 := pow_pos h1 2
    have := mul_pos hy2 h12
    linarith
  obtain ⟨hδne, hδre⟩ := LocalAlg.delta_sector (δ := deltafun a y l3) (G := Gfun a y l3)
    (H := Hfun a y) (c0 := -(y^2*(1-a^2)^2)) hc0neg (delta_eq a y hroot) hGre hGim hHre hHne
  -- a square root of `δ` in the sector
  obtain ⟨d0, hd0⟩ := IsAlgClosed.exists_pow_nat_eq (deltafun a y l3) (n := 2) (by norm_num)
  obtain ⟨d, hdsq, hdim, hdsec, hdn⟩ := LocalAlg.sector hd0 hδre
  have hδb := delta_bound (ar := a) (yr := y) (l := l3) hlo hhi hy hclose'
  have hdn' : ‖d‖^2 ≤ 1/2500 := by rw [hdn]; simpa [deltafun] using hδb
  have hdub : ‖d‖ ≤ 1/50 := by
    have h : (‖d‖)^2 ≤ (1/50)^2 := by
      have : ((1:ℝ)/50)^2 = 1/2500 := by norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h
  -- `μ` bounds
  have hmu_re : |(mufun a y l3).re| ≤ 1/1000 := by
    have he : (mufun a y l3).re = ((1 - y^2) - l3.re)/2 := by
      unfold mufun
      rw [Complex.div_ofNat_re, Complex.sub_re, E1_re]
    have hlr : |l3.re| ≤ 1/100000 := by
      have h1 : |l3.re - 0| ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ := by
        have := Complex.abs_re_le_norm (l3 - I*((301507:ℝ)/10000000))
        simpa using this
      simpa using le_trans h1 hclose'
    have hyb : |1 - y^2| ≤ 21/10000000 := by
      rw [abs_le] at hy ⊢
      constructor <;> nlinarith
    rw [he, abs_div]
    have h2 : |(1 - y^2) - l3.re| ≤ 21/10000000 + 1/100000 := by
      have := abs_sub (1 - y^2) l3.re
      linarith [abs_sub (1 - y^2) l3.re, hyb, hlr]
    have : |(1 - y^2) - l3.re| / 2 ≤ 1/1000 := by linarith
    simpa using this
  have hmu_im : 635/1000 ≤ (mufun a y l3).im := by
    have he : (mufun a y l3).im = (a^2*(1+a^2)*y - l3.im)/2 := by
      unfold mufun
      rw [Complex.div_ofNat_im, Complex.sub_im, E1_im]
    have hlr : l3.im ≤ 301507/10000000 + 1/100000 := by
      have h1 : |l3.im - (301507/10000000 : ℝ)| ≤ ‖l3 - I*((301507:ℝ)/10000000)‖ := by
        have := Complex.abs_im_le_norm (l3 - I*((301507:ℝ)/10000000))
        simpa using this
      have h2 : l3.im - 301507/10000000 ≤ 1/100000 := le_trans (le_abs_self _) (le_trans h1 hclose')
      linarith
    rw [he]
    have ha2 : (0.7461 : ℝ) ≤ a^2 := by nlinarith [ha0lo, hcrit.1]
    have hy99 : (0.999999 : ℝ) ≤ y := by rw [abs_le] at hy; linarith
    have h1 : (1.7461 : ℝ) ≤ 1 + a^2 := by linarith
    have h2 : (0.7461 * 1.7461 : ℝ) ≤ a^2*(1+a^2) :=
      mul_le_mul ha2 h1 (by norm_num) (by positivity)
    have h3 : (0.7461 * 1.7461 * 0.999999 : ℝ) ≤ a^2*(1+a^2)*y := by
      calc (0.7461 * 1.7461 * 0.999999 : ℝ) = (0.7461 * 1.7461) * 0.999999 := by ring
        _ ≤ a^2*(1+a^2) * y := mul_le_mul h2 hy99 (by norm_num) (by positivity)
    have h4 : (0.635:ℝ) * 2 ≤ a^2*(1+a^2)*y - l3.im := by linarith
    linarith
  -- `e` bounds
  have hee := e_bound (ar := a) (yr := y) (l := l3) hlo hhi hy hclose'
  have heeq : efun a y l3 = ((E1 (a:ℂ) (I*y) + Sc (a:ℂ) (I*y))
      - ((l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
          * (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y))⁻¹) * l3)
      * (1 - (l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
          * (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y))⁻¹)⁻¹
    - (E1 (a:ℂ) (I*y) - l3)/2 := by
    have h1 : efun a y l3 = ((E1 (a:ℂ) (I*y) + Sc (a:ℂ) (I*y))
        - ((l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
            / (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y))) * l3)
        / (1 - (l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
            / (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)))
      - (E1 (a:ℂ) (I*y) - l3)/2 := rfl
    rw [h1]
    simp only [div_eq_mul_inv]
  have hEr := re_bounds hee
  have hEi := im_bounds hee
  -- `c₃` bound
  have hc3n : ‖c3fun a y l3‖ ≤ 1/50 := by
    have h1 := c3_bound (ar := a) (yr := y) (l := l3) hlo hhi hy hclose'
    have hc3eq : c3fun a y l3 = (l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
        * (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y))⁻¹ := by
      have h1 : c3fun a y l3 = (l3^2 + Sc (a:ℂ) (I*y)*l3 + T0 (a:ℂ) (I*y))
          / (3*l3^2 - 2*E1 (a:ℂ) (I*y)*l3 + E2 (a:ℂ) (I*y)) := rfl
      rw [h1]
      simp only [div_eq_mul_inv]
    rw [hc3eq]
    have h5 : (gnb (((1338:ℚ)/1000000), ((-11266:ℚ)/1000000)) : ℝ)
        = 1338/1000000 + 11266/1000000 := by
      simp [gnb]
      norm_num
    have h4 := norm_le_of_mem h1
    rw [h5] at h4
    linarith
  have hdne : d ≠ 0 := by
    intro h0
    apply hδne
    rw [← hdsq, h0]
    simp
  have hGne : Gfun a y l3 ≠ 0 := by
    intro h0
    rw [h0] at hGre
    simp at hGre
  exact ⟨⟨l3, hroot, hGne, hmu_re, hmu_im,
    by rw [heeq]; linarith [hEr.1], by rw [heeq]; linarith [hEr.2],
    by rw [heeq]; linarith [hEi.1], by rw [heeq]; linarith [hEi.2],
    hl3n, hc3n, d, hdsq, hdne, hdim, hdsec, hdub⟩⟩


/-- **The local punctured-box lemma at the exceptional point** (unconditional).

Let `a0` be any real root in `(0,1)` of the octic in `a0^2`.  Then for every `a y : ℝ` with
`a0 ≤ a ≤ a0 + 10⁻⁶`, `|y - 1| ≤ 10⁻⁶` and `(a,y) ≠ (a0,1)`, and every `L ≥ 1`,
`Qleft (a : ℂ) (I * y) L ≠ 0`.  The box is closed on all four sides; only the point
`(a0,1)` is removed. -/
theorem Qleft_ne_zero_local_punctured {a0 : ℝ} (hcrit : IsACritical a0) {a y : ℝ}
    (ha : a0 ≤ a) (ha2 : a ≤ a0 + 1/1000000) (hy : |y - 1| ≤ 1/1000000)
    (hne : (a, y) ≠ (a0, 1)) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨C⟩ := LocalCert.of_box hcrit ha ha2 hy hne
  exact C.Qleft_ne_zero L hL

/-! ## Part 6: reduction of the target statement to the local certificate

The local certificate is constructed in `LocalCert.of_box` above, using the exact
discriminant identities, the verified `R` and `octic` bounds, and `LocalAlg.delta_sector`.
The present section only records the final reduction from `Nonempty (LocalCert a y)` to
non-vanishing at every width. -/

/-- **Main reduction.**  A local certificate at `(a,y)` gives non-vanishing at every width. -/
theorem Qleft_ne_zero_of_cert {a y : ℝ} (h : Nonempty (LocalCert a y)) {L : ℕ}
    (hL : 1 ≤ L) : Qleft (a : ℂ) (I * y) L ≠ 0 := by
  obtain ⟨C⟩ := h
  exact C.Qleft_ne_zero L hL

/-- The target statement, reduced to the existence of the local certificate. -/
theorem Qleft_ne_zero_local_punctured_of_cert {a0 a y : ℝ} (_hcrit : IsACritical a0)
    (_ha : a0 ≤ a) (_ha2 : a ≤ a0 + 1/1000000) (_hy : |y - 1| ≤ 1/1000000)
    (hcert : Nonempty (LocalCert a y)) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * y) L ≠ 0 :=
  Qleft_ne_zero_of_cert hcert hL

end Numeric

end LocalIndep
end FixedEndCylinder
end SteinGate
