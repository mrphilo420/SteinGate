/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: the algebraic part of the limit theorem (paper 19, Theorem A)

Formalizes the Rouché-independent pieces of `docs/notes_agent_fixed_end_proof/conj1/CONJ1.md`:

* Step 0: the rotated recurrence `q n = Qleft (n+1) / ζ^(n+1)` has the coefficients
  `E1~ = x²+x+2c`, `E2~ = 1-x²+2x(1-x)c`, `E3~ = x(1-x)³` (`c = (ζ+ζ⁻¹)/2`), and on `|ζ| = 1`
  these are real (`c = Re ζ`);
* the discriminant of the real cubic at `c = 0` is `4 (1-x)² octic x`; a monic real cubic with
  negative discriminant does not have three real roots;
* F1: `octic < 0` on `[0, x_c)` and `> 0` on `(x_c, 1]` for any root `x_c ∈ (0,1]`;
* Step 3: the angle of the complex pair is not constant (real-analysis form).

No `sorry`, no `native_decide`, standard axioms only.
-/
import SteinGate.LeeYang.LeeYangFixedEndExceptionalPoint

namespace SteinGate
namespace FixedEndCylinder

open Complex

/-! ### Step 0: the rotated cubic -/

/-- `E1~ = x² + x + 2c` -/
def e1c (x c : ℝ) : ℝ := x ^ 2 + x + 2 * c
/-- `E2~ = 1 - x² + 2x(1-x)c` -/
def e2c (x c : ℝ) : ℝ := 1 - x ^ 2 + 2 * x * (1 - x) * c
/-- `E3~ = x(1-x)³` -/
def e3c (x : ℝ) : ℝ := x * (1 - x) ^ 3

/-- Rotated `E1`. -/
theorem E1_div (a ζ : ℂ) (hζ : ζ ≠ 0) :
    E1 a ζ / ζ = (a ^ 2) ^ 2 + a ^ 2 + 2 * ((ζ + ζ⁻¹) / 2) := by
  unfold E1; field_simp; ring

/-- Rotated `E2`. -/
theorem E2_div (a ζ : ℂ) (hζ : ζ ≠ 0) :
    E2 a ζ / ζ ^ 2 = 1 - (a ^ 2) ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) * ((ζ + ζ⁻¹) / 2) := by
  unfold E2; field_simp; ring

/-- Rotated `E3`. -/
theorem E3_div (a ζ : ℂ) (hζ : ζ ≠ 0) :
    E3 a ζ / ζ ^ 3 = a ^ 2 * (1 - a ^ 2) ^ 3 := by
  unfold E3; field_simp

/-- The characteristic polynomial of `T`, rescaled by `ζ`, is the rotated cubic. -/
theorem charpoly_scale (a ζ Y : ℂ) (hζ : ζ ≠ 0) :
    (ζ * Y) ^ 3 - E1 a ζ * (ζ * Y) ^ 2 + E2 a ζ * (ζ * Y) - E3 a ζ =
      ζ ^ 3 * (Y ^ 3 - ((a ^ 2) ^ 2 + a ^ 2 + 2 * ((ζ + ζ⁻¹) / 2)) * Y ^ 2
        + (1 - (a ^ 2) ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) * ((ζ + ζ⁻¹) / 2)) * Y
        - a ^ 2 * (1 - a ^ 2) ^ 3) := by
  rw [← E1_div a ζ hζ, ← E2_div a ζ hζ, ← E3_div a ζ hζ]
  field_simp

/-- The rotated sequence `q n = Qleft (n+1) / ζ^(n+1)`. -/
noncomputable def qrot (a ζ : ℂ) (n : ℕ) : ℂ := Qleft a ζ (n + 1) / ζ ^ (n + 1)

/-- The rotated sequence satisfies the three-term recurrence with the rotated coefficients. -/
theorem qrot_rec (a ζ : ℂ) (hζ : ζ ≠ 0) (n : ℕ) :
    qrot a ζ (n + 3) =
      ((a ^ 2) ^ 2 + a ^ 2 + 2 * ((ζ + ζ⁻¹) / 2)) * qrot a ζ (n + 2)
      - (1 - (a ^ 2) ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) * ((ζ + ζ⁻¹) / 2)) * qrot a ζ (n + 1)
      + a ^ 2 * (1 - a ^ 2) ^ 3 * qrot a ζ n := by
  rw [← E1_div a ζ hζ, ← E2_div a ζ hζ, ← E3_div a ζ hζ]
  have h := Qleft_rec a ζ n
  have e : n + 3 + 1 = n + 4 := rfl
  unfold qrot
  rw [e, show n + 2 + 1 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, h]
  field_simp
  ring

/-- Zeros of `Qleft (n+1)` are exactly zeros of `qrot n` (for `ζ ≠ 0`). -/
theorem qrot_eq_zero_iff (a ζ : ℂ) (hζ : ζ ≠ 0) (n : ℕ) :
    qrot a ζ n = 0 ↔ Qleft a ζ (n + 1) = 0 := by
  unfold qrot
  rw [div_eq_zero_iff]
  simp [hζ]

/-- On the unit circle `(ζ + ζ⁻¹)/2 = Re ζ`: the cubic is real. -/
theorem half_add_inv_of_norm_eq_one {ζ : ℂ} (h : ‖ζ‖ = 1) :
    (ζ + ζ⁻¹) / 2 = ((ζ.re : ℝ) : ℂ) := by
  have hz : ζ ≠ 0 := by intro h0; simp [h0] at h
  have hn : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, h]; norm_num
  have hinv : ζ⁻¹ = (starRingEnd ℂ) ζ := by
    rw [Complex.inv_def, hn]; simp
  rw [hinv]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]

/-- Real form of the rotated coefficients on the unit circle. -/
theorem rotated_coeffs_real {a : ℝ} {ζ : ℂ} (h : ‖ζ‖ = 1) :
    ((a ^ 2) ^ 2 + a ^ 2 + 2 * ((ζ + ζ⁻¹) / 2) : ℂ) = ((e1c (a ^ 2) ζ.re : ℝ) : ℂ) ∧
    (1 - (a ^ 2) ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) * ((ζ + ζ⁻¹) / 2) : ℂ)
      = ((e2c (a ^ 2) ζ.re : ℝ) : ℂ) := by
  rw [half_add_inv_of_norm_eq_one h]
  constructor <;> simp [e1c, e2c]

/-! ### Discriminant of the real cubic -/

/-- Discriminant of `X³ - e1 X² + e2 X - e3`. -/
def cubicDisc (e1 e2 e3 : ℝ) : ℝ :=
  e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 + 18 * e1 * e2 * e3 - 27 * e3 ^ 2

/-- At `c = 0` (`ζ = i`): `D = 4 (1-x)² oct(x)`. -/
theorem cubicDisc_c_zero (x : ℝ) :
    cubicDisc (e1c x 0) (e2c x 0) (e3c x) = 4 * (1 - x) ^ 2 * octic x := by
  unfold cubicDisc e1c e2c e3c octic; ring

/-- A cubic with three real roots has nonnegative discriminant. -/
theorem cubicDisc_nonneg_of_real_roots (r1 r2 r3 : ℝ) :
    0 ≤ cubicDisc (r1 + r2 + r3) (r1 * r2 + r1 * r3 + r2 * r3) (r1 * r2 * r3) := by
  have : cubicDisc (r1 + r2 + r3) (r1 * r2 + r1 * r3 + r2 * r3) (r1 * r2 * r3)
      = ((r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 := by unfold cubicDisc; ring
  rw [this]; positivity

/-- If the discriminant is negative, the cubic does not split over `ℝ`. -/
theorem not_three_real_roots_of_disc_neg {e1 e2 e3 : ℝ} (h : cubicDisc e1 e2 e3 < 0) :
    ¬ ∃ r1 r2 r3 : ℝ, e1 = r1 + r2 + r3 ∧ e2 = r1 * r2 + r1 * r3 + r2 * r3 ∧
      e3 = r1 * r2 * r3 := by
  rintro ⟨r1, r2, r3, h1, h2, h3⟩
  subst h1 h2 h3
  exact absurd (cubicDisc_nonneg_of_real_roots r1 r2 r3) (not_le.2 h)

/-! ### F1: sign of the octic -/

private lemma octic_deriv_pos (x : ℝ) (h0 : 7461 / 10000 ≤ x) (h1 : x ≤ 1) :
    0 < 8*x^7 + 14*x^6 - 12*x^5 + 130*x^4 - 192*x^3 + 90*x^2 - 4*x - 2 := by
  nlinarith [sq_nonneg (x - 1/4), sq_nonneg (x^2 - 1/4), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    pow_pos (show (0:ℝ) < x by linarith) 3, sq_nonneg (x^2 - x), sq_nonneg (x^3 - x^2),
    mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (x - 1/2))]

private lemma octic_hasDerivAt (x : ℝ) : HasDerivAt octic
    (8*x^7 + 14*x^6 - 12*x^5 + 130*x^4 - 192*x^3 + 90*x^2 - 4*x - 2) x := by
  have h1 := (hasDerivAt_pow 8 x).add ((hasDerivAt_pow 7 x).const_mul 2)
  have h2 := h1.sub ((hasDerivAt_pow 6 x).const_mul 2)
  have h3 := h2.add ((hasDerivAt_pow 5 x).const_mul 26)
  have h4 := h3.sub ((hasDerivAt_pow 4 x).const_mul 48)
  have h5 := h4.add ((hasDerivAt_pow 3 x).const_mul 30)
  have h6 := h5.sub ((hasDerivAt_pow 2 x).const_mul 2)
  have h7 := h6.sub ((hasDerivAt_id x).const_mul 2)
  have h8 := h7.sub_const 1
  refine (h8.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp; ring
  · exact Filter.Eventually.of_forall fun y => by simp [octic]

/-- `octic` is strictly increasing on `[0.7461, 1]`. -/
theorem octic_strictMonoOn : StrictMonoOn octic (Set.Icc (7461 / 10000 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (octic_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(octic_hasDerivAt x).deriv]
    exact octic_deriv_pos x hx.1.le hx.2.le

/-- **F1 (negative side).** `octic < 0` on `[0, x_c)` for any root `x_c ∈ (0,1]`. -/
theorem octic_neg_of_lt_root {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1)
    (hy : octic y = 0) : octic x < 0 := by
  by_cases h : x ≤ 7461 / 10000
  · exact octic_neg_of_le x hx h
  · push Not at h
    have hy' : y ∈ Set.Icc (7461 / 10000 : ℝ) 1 := ⟨by linarith, hy1⟩
    have hx' : x ∈ Set.Icc (7461 / 10000 : ℝ) 1 := ⟨h.le, by linarith⟩
    have := octic_strictMonoOn hx' hy' hxy
    linarith

/-- **F1 (positive side).** `octic > 0` on `(x_c, 1]` for any root `x_c ∈ (0,1)` of `octic`. -/
theorem octic_pos_of_gt_root {x y : ℝ} (hy : 7461 / 10000 ≤ y) (hyx : y < x) (hx1 : x ≤ 1)
    (hr : octic y = 0) : 0 < octic x := by
  have := octic_strictMonoOn ⟨hy, by linarith⟩ ⟨by linarith, hx1⟩ hyx
  linarith

/-- The root of the octic in `(0,1)` is unique. -/
theorem octic_root_unique {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hx : octic x = 0) (hy : octic y = 0) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hx (octic_neg_of_lt_root hx0.le h hy1 hy).ne
  · exact h
  · exact absurd hy (octic_neg_of_lt_root hy0.le h hx1 hx).ne

/-- For `a ∈ (0, a_c*)`: the real cubic at `ζ = i` has negative discriminant, hence is not
split over `ℝ`. -/
theorem cubic_c_zero_not_split {a : ℝ} (hc : IsACritical a₀) (ha0 : 0 < a) (ha : a < a₀) :
    ¬ ∃ r1 r2 r3 : ℝ, e1c (a ^ 2) 0 = r1 + r2 + r3 ∧
      e2c (a ^ 2) 0 = r1 * r2 + r1 * r3 + r2 * r3 ∧ e3c (a ^ 2) = r1 * r2 * r3 := by
  obtain ⟨h0, h1, ho⟩ := hc
  apply not_three_real_roots_of_disc_neg
  rw [cubicDisc_c_zero]
  have hlt : a ^ 2 < a₀ ^ 2 := by nlinarith
  have hneg := octic_neg_of_lt_root (x := a ^ 2) (y := a₀ ^ 2) (by positivity) hlt
    (by nlinarith) ho
  have : 0 < (1 - a ^ 2) ^ 2 := by
    have : a ^ 2 < 1 := by nlinarith
    positivity
  nlinarith

/-! ### Step 3: the angle of the complex pair is not constant -/

/-- Polynomial form of the quartic `4ρ⁴ - 2βCρ³ - 4eCρ + 2βe`. -/
noncomputable def thetaQuartic (β C e : ℝ) : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X ^ 4 - Polynomial.C (2 * β * C) * Polynomial.X ^ 3
    - Polynomial.C (4 * e * C) * Polynomial.X + Polynomial.C (2 * β * e)

theorem thetaQuartic_ne_zero (β C e : ℝ) : thetaQuartic β C e ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℝ => p.coeff 4) h
  simp only [thetaQuartic, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this
  norm_num at this

/-- Algebraic core: if `ρ' ≠ 0`-type derivative relations hold at a point, the quartic vanishes.
With `r = ρ`, `d = ρ'`: `2 r³ = (2 C r³ - 2 e) d` and `β r² = (2 r³ - 2 e C) d`. -/
theorem quartic_of_derivative_relations {r d β C e : ℝ} (hr : r ≠ 0)
    (d1 : 2 * r ^ 3 = (2 * C * r ^ 3 - 2 * e) * d)
    (d2 : β * r ^ 2 = (2 * r ^ 3 - 2 * e * C) * d) :
    4 * r ^ 4 - 2 * β * C * r ^ 3 - 4 * e * C * r + 2 * β * e = 0 := by
  have h : r ^ 2 * (4 * r ^ 4 - 2 * β * C * r ^ 3 - 4 * e * C * r + 2 * β * e) = 0 := by
    linear_combination (2 * r ^ 3 - 2 * e * C) * d1 - (2 * C * r ^ 3 - 2 * e) * d2
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h) hr
  · exact h

/-- **Step 3 (real-analysis form).** There is no open interval `(p,q)`, `p<q`, carrying a
differentiable positive function `ρ` of `c` such that the pair `ρ e^{±iθ₀}` (constant angle,
`C = cos θ₀`) and the real root `μ = e/ρ²` reproduce the affine coefficients
`E1 = A + 2c = 2ρC + e/ρ²` and `E2 = B + βc = ρ² + 2eC/ρ`.  I.e. `θ` cannot be constant on any
subinterval. -/
theorem theta_not_constant (A B β C e p q : ℝ) (hpq : p < q) (ρ : ℝ → ℝ)
    (hd : ∀ c ∈ Set.Ioo p q, DifferentiableAt ℝ ρ c)
    (hpos : ∀ c ∈ Set.Ioo p q, 0 < ρ c)
    (h1 : ∀ c ∈ Set.Ioo p q, (A + 2 * c) * ρ c ^ 2 = 2 * C * ρ c ^ 3 + e)
    (h2 : ∀ c ∈ Set.Ioo p q, (B + β * c) * ρ c = ρ c ^ 3 + 2 * e * C) : False := by
  have key : ∀ c ∈ Set.Ioo p q, 2 * ρ c ^ 3 = (2 * C * ρ c ^ 3 - 2 * e) * deriv ρ c ∧
      β * ρ c ^ 2 = (2 * ρ c ^ 3 - 2 * e * C) * deriv ρ c := by
    intro c hc
    have hO : Set.Ioo p q ∈ nhds c := isOpen_Ioo.mem_nhds hc
    have hρ := (hd c hc).hasDerivAt
    have L1 : HasDerivAt (fun t => (A + 2 * t) * ρ t ^ 2)
        (2 * ρ c ^ 2 + (A + 2 * c) * (2 * ρ c * deriv ρ c)) c := by
      have := (((hasDerivAt_id c).const_mul 2).const_add A).mul (hρ.pow 2)
      refine this.congr_deriv ?_
      simp
    have R1 : HasDerivAt (fun t => 2 * C * ρ t ^ 3 + e)
        (2 * C * (3 * ρ c ^ 2 * deriv ρ c)) c := by
      have := ((hρ.pow 3).const_mul (2 * C)).add_const e
      refine this.congr_deriv ?_
      simp
    have E1' : HasDerivAt (fun t => (A + 2 * t) * ρ t ^ 2)
        (2 * C * (3 * ρ c ^ 2 * deriv ρ c)) c :=
      R1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hO fun t ht => h1 t ht)
    have P1 := L1.unique E1'
    have L2 : HasDerivAt (fun t => (B + β * t) * ρ t)
        (β * ρ c + (B + β * c) * deriv ρ c) c := by
      have := (((hasDerivAt_id c).const_mul β).const_add B).mul hρ
      refine this.congr_deriv ?_
      simp
    have R2 : HasDerivAt (fun t => ρ t ^ 3 + 2 * e * C)
        (3 * ρ c ^ 2 * deriv ρ c) c := by
      have := (hρ.pow 3).add_const (2 * e * C)
      refine this.congr_deriv ?_
      simp
    have E2' : HasDerivAt (fun t => (B + β * t) * ρ t)
        (3 * ρ c ^ 2 * deriv ρ c) c :=
      R2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hO fun t ht => h2 t ht)
    have P2 := L2.unique E2'
    have e1 := h1 c hc
    have e2 := h2 c hc
    constructor
    · linear_combination (ρ c) * P1 - 2 * (deriv ρ c) * e1
    · linear_combination (ρ c) * P2 - (deriv ρ c) * e2
  have hne : ∀ c ∈ Set.Ioo p q, deriv ρ c ≠ 0 := by
    intro c hc h0
    have := (key c hc).1
    rw [h0, mul_zero] at this
    have hp := hpos c hc
    have : 0 < 2 * ρ c ^ 3 := by positivity
    linarith
  have hG : ∀ c ∈ Set.Ioo p q, (thetaQuartic β C e).IsRoot (ρ c) := by
    intro c hc
    have := quartic_of_derivative_relations (hpos c hc).ne' (key c hc).1 (key c hc).2
    unfold thetaQuartic
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination this
  have hinj : Set.InjOn ρ (Set.Ioo p q) := by
    intro x hx y hy hxy
    have aux : ∀ x ∈ Set.Ioo p q, ∀ y ∈ Set.Ioo p q, x < y → ρ x = ρ y → False := by
      intro x hx y hy hlt hxy
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
        (fun t ht => (hd t ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩).continuousAt.continuousWithinAt)
        hxy
      exact hne c ⟨by linarith [hx.1, hc.1], by linarith [hy.2, hc.2]⟩ hc0
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact aux x hx y hy hlt hxy
    · exact aux y hy x hx hlt hxy.symm
  have hinf : (ρ '' Set.Ioo p q).Infinite := (Set.Ioo_infinite hpq).image hinj
  have hz : thetaQuartic β C e = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hinf.mono ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hG c hc
  exact thetaQuartic_ne_zero β C e hz

end FixedEndCylinder
end SteinGate
