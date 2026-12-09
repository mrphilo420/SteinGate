/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# P2 — conditional dominance theorem for paper #16 (closed)

`preprints/16_torus_arc_threshold/build/sections/09-uniform.tex`, Lemma 9.4: for
`0 < a < a_c*`, with `y₁` the real root of `R_a(y) = y³ - αy² + βy - γ` and `u ± iv` the complex
pair, `|u+iv| > max(y₁, d)`.  Here `s = a²`, `α = s(1+s)`, `β = 1-s²`, `γ = s(1-s)³`,
`d = s(1-s)`, `t = (1-s)/s`.

## What this file does

Roadmap (✔ proved; the only hypothesis is `P8 s < 0`):

* ✔ `beta_div_alpha`, `gammaR_div_dOf_sq` — `β/α = γ/d² = t`, the paper's "the two bounds are
  the same number".
* ✔ `R_zero`, `R_at_t`, `tOf_cube_sub_gamma`, `R_at_t_pos` — `R_a(0) = -γ < 0` and
  `R_a(t) = (1-s)⁴(1+s)(1+s²)/s³ > 0`.
* ✔ `exists_root_in_Ioo` — hence a real root `y₁ ∈ (0,t)` exists, by IVT.  **No discriminant
  needed for existence.**
* ✔ `dominance_core` / `lemma94_dominance` — the paper's final computation:
  `|w|² := β - αy₁ + y₁²`, `y₁|w|² = γ`, and `0 < y₁ < t` give `|w| > y₁` and `|w| > d`.
  This is unconditional (no discriminant, no Vieta for the cubic: only the root equation).
* ✔ `normSq_of_complex_root` — Vieta for the residual quadratic, deriving `|w|² = β - αy₁ + y₁²`
  from `Q(w) = 0` and `Im w ≠ 0` (conjugate-root argument, not `Polynomial.roots`).
* ✔ `R_strictMono_of_le`, `existsUnique_real_root_of_le`,
  `quad_disc_neg_of_le`, `lemma94_dominance_of_le` — **the lemma in full for
  `0 < s ≤ 1/2` (i.e. `0 < a ≤ 1/√2 ≈ 0.7071`), unconditionally.**
* ✔ `cubicDisc_eq` — `disc R_a = 4(s-1)² P8(s)` with `P8(x) = x⁸ + 2x⁷ - 2x⁶ + 26x⁵ - 48x⁴ +
  30x³ - 2x² - 2x - 1`, confirming the factorization quoted in
  `lean/SteinGate/LeeYang/LeeYang2DTorusArcCondition.lean`; `cubicDisc_neg_iff` transfers the
  sign.
* ✔ `charPoly_at_I`, `antisymEigen_at_I` — the bridge to the project's own definitions: at `ζ = i`
  the project's `torusT_sym_charPoly` is `X³ - iαX² - βX + iγ` and `X = iy` makes it `-i R_a(y)`;
  `torusT_antisymEigen a i = i·d`.
* ✔ `Rcubic_toPoly`, `Rcubic_discr`, `vieta_three_roots` — `R_a` is Mathlib's
  `Cubic.mk 1 (-α) β (-γ)`, `Cubic.discr` equals `cubicDisc`, and Mathlib's cubic Vieta is
  recorded (though not needed for the proof).
* ✔ `below_threshold_structure` — **conditional theorem**: for `0 < s < s_c` and
  `P8 s < 0`, the cubic has a real root `y₁ ∈ (0,t)` and the residual quadratic a non-real root
  `w`.  This is the paper's "`disc R_a < 0` gives a unique real root", now proved from the
  identity `cubicDisc_eq_quadDisc_mul`; no root counting of `P8` is used.
* ✔ `lemma94_dominance_full` — Lemma 9.4 for the whole range `0 < s < s_c` under `P8 s < 0`,
  derived from the above.
-/
import Mathlib
import SteinGate.LeeYang.LeeYang2DTorusArcCondition

namespace SteinGate
namespace P2Dominance

/-! ## Coefficients of the cubic `R_a` -/

/-- `α = s(1+s)` where `s = a²`. -/
def alpha (s : ℝ) : ℝ := s * (1 + s)

/-- `β = 1 - s²`. -/
def beta (s : ℝ) : ℝ := 1 - s ^ 2

/-- `γ = s(1-s)³`. -/
def gammaR (s : ℝ) : ℝ := s * (1 - s) ^ 3

/-- `d = s(1-s) = a²(1-a²)`. -/
def dOf (s : ℝ) : ℝ := s * (1 - s)

/-- `t = (1-s)/s = β/α`. -/
noncomputable def tOf (s : ℝ) : ℝ := (1 - s) / s

/-- `R_a(y) = y³ - αy² + βy - γ`. -/
def R (s y : ℝ) : ℝ := y ^ 3 - alpha s * y ^ 2 + beta s * y - gammaR s

variable {s : ℝ}

lemma alpha_pos (hs : 0 < s) : 0 < alpha s := by
  unfold alpha; nlinarith

lemma beta_pos (hs : 0 < s) (hs1 : s < 1) : 0 < beta s := by
  unfold beta; nlinarith

lemma gammaR_pos (hs : 0 < s) (hs1 : s < 1) : 0 < gammaR s := by
  unfold gammaR
  have : 0 < 1 - s := by linarith
  positivity

lemma dOf_pos (hs : 0 < s) (hs1 : s < 1) : 0 < dOf s := by
  unfold dOf
  have : 0 < 1 - s := by linarith
  positivity

lemma tOf_pos (hs : 0 < s) (hs1 : s < 1) : 0 < tOf s := by
  unfold tOf
  apply div_pos <;> linarith

/-- `β/α = t`. -/
lemma beta_div_alpha (hs : 0 < s) (_hs1 : s < 1) : beta s / alpha s = tOf s := by
  unfold beta alpha tOf
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1 : s + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `β = α · t`. -/
lemma beta_eq_alpha_mul_t (hs : 0 < s) (hs1 : s < 1) : beta s = alpha s * tOf s := by
  have h := beta_div_alpha hs hs1
  have ha : alpha s ≠ 0 := ne_of_gt (alpha_pos hs)
  rw [div_eq_iff ha] at h
  rw [mul_comm] at h
  exact h

/-- `γ/d² = t`. -/
lemma gammaR_div_dOf_sq (hs : 0 < s) (hs1 : s < 1) :
    gammaR s / (dOf s) ^ 2 = tOf s := by
  unfold gammaR dOf tOf
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hs1' : s ≠ 1 := ne_of_lt hs1
  have h1 : 1 - s ≠ 0 := by intro h; apply hs1'; linarith
  field_simp

/-- `γ = d² · t`. -/
lemma gammaR_eq_dOf_sq_mul_t (hs : 0 < s) (hs1 : s < 1) :
    gammaR s = (dOf s) ^ 2 * tOf s := by
  have h := gammaR_div_dOf_sq hs hs1
  have hd : (dOf s) ^ 2 ≠ 0 := by
    have := dOf_pos hs hs1; positivity
  rw [div_eq_iff hd] at h
  simpa [mul_comm] using h

lemma R_zero (s : ℝ) : R s 0 = -gammaR s := by
  unfold R; ring

/-- `R_a(t) = t³ - γ`: the two middle terms cancel because `α t = β`. -/
lemma R_at_t (hs : 0 < s) (_hs1 : s < 1) : R s (tOf s) = tOf s ^ 3 - gammaR s := by
  unfold R alpha beta tOf
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp
  ring

/-- `t³ - γ = (1-s)⁴(1+s)(1+s²)/s³`. -/
lemma tOf_cube_sub_gamma (hs : 0 < s) (_hs1 : s < 1) :
    tOf s ^ 3 - gammaR s = (1 - s) ^ 4 * (1 + s) * (1 + s ^ 2) / s ^ 3 := by
  unfold tOf gammaR
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp
  ring

/-- `R_a(t) > 0`. -/
lemma R_at_t_pos (hs : 0 < s) (hs1 : s < 1) : 0 < R s (tOf s) := by
  rw [R_at_t hs hs1, tOf_cube_sub_gamma hs hs1]
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 1 + s := by linarith
  have h3 : 0 < 1 + s ^ 2 := by positivity
  have h4 : 0 < s ^ 3 := by positivity
  positivity

lemma R_zero_neg (hs : 0 < s) (hs1 : s < 1) : R s 0 < 0 := by
  rw [R_zero]
  have := gammaR_pos hs hs1
  linarith

/-! ## Existence of a real root in `(0, t)` by the intermediate value theorem -/

/-- Since `R_a(0) = -γ < 0` and `R_a(t) > 0`, the cubic has a real root in `(0,t)`.
This is the `∃` half of the paper's "`disc R_a < 0` gives a unique real root" step;
it needs no discriminant. -/
theorem exists_root_in_Ioo (hs : 0 < s) (hs1 : s < 1) :
    ∃ y ∈ Set.Ioo 0 (tOf s), R s y = 0 := by
  have ht : 0 < tOf s := tOf_pos hs hs1
  have hcont : ContinuousOn (fun y => R s y) (Set.Icc 0 (tOf s)) := by
    unfold R; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (R s 0) (R s (tOf s)) :=
    ⟨R_zero_neg hs hs1, R_at_t_pos hs hs1⟩
  exact intermediate_value_Ioo ht.le hcont hmem

/-! ## The residual quadratic and Vieta for its two roots -/

/-- The residual quadratic `Q(y) = y² + (y₁-α)y + (y₁²-αy₁+β)` obtained from `R_a` by
dividing out the real root `y₁`.  Its constant term is the paper's `|w|²`. -/
def Q (s y1 y : ℝ) : ℝ := y ^ 2 + (y1 - alpha s) * y + (y1 ^ 2 - alpha s * y1 + beta s)

/-- `R_a(y) = (y - y₁) · Q(y)` when `y₁` is a root of `R_a`. -/
lemma R_eq_mul_Q {y1 : ℝ} (hroot : R s y1 = 0) (y : ℝ) : R s y = (y - y1) * Q s y1 y := by
  unfold R Q at *
  linear_combination hroot

/-- Vieta for the residual quadratic, in the form the paper uses:
`|w|² = β - α y₁ + y₁²`.  Here `w` is a non-real root of `Q` over `ℂ`. -/
theorem normSq_of_complex_root {y1 : ℝ} {w : ℂ}
    (hw : w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
      + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0)
    (hwim : w.im ≠ 0) :
    Complex.normSq w = beta s - alpha s * y1 + y1 ^ 2 := by
  -- the conjugate of `w` satisfies the same real-coefficient quadratic
  have hconj : (starRingEnd ℂ) w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * (starRingEnd ℂ) w
      + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 := by
    have h := congrArg (starRingEnd ℂ) hw
    simpa using h
  -- hence `w + conj w = α - y₁`
  have hne : w ≠ (starRingEnd ℂ) w := by
    intro h
    apply hwim
    have h2 : w.im = -(w.im) := by
      have := congrArg Complex.im h
      simpa using this
    linarith
  have hsum : w + (starRingEnd ℂ) w = ((alpha s - y1 : ℝ) : ℂ) := by
    have hsub : (w - (starRingEnd ℂ) w) *
        (w + (starRingEnd ℂ) w + ((y1 - alpha s : ℝ) : ℂ)) = 0 := by
      linear_combination hw - hconj
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · have h' : w + (starRingEnd ℂ) w = -((y1 - alpha s : ℝ) : ℂ) := by
        linear_combination h
      rw [h']
      push_cast
      ring
  -- and then `w · conj w = q`
  have hp : ((y1 - alpha s : ℝ) : ℂ) = -(w + (starRingEnd ℂ) w) := by
    have h := hsum
    push_cast at h ⊢
    rw [h]
    ring
  have hq : ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    rw [hp] at hw
    linear_combination hw
  have hmul : w * (starRingEnd ℂ) w = ((Complex.normSq w : ℝ) : ℂ) := Complex.mul_conj w
  have hq' : ((beta s - alpha s * y1 + y1 ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    rw [show beta s - alpha s * y1 + y1 ^ 2 = y1 ^ 2 - alpha s * y1 + beta s from by ring]
    exact hq
  have key : ((Complex.normSq w : ℝ) : ℂ) = ((beta s - alpha s * y1 + y1 ^ 2 : ℝ) : ℂ) := by
    rw [← hmul, ← hq']
  exact_mod_cast key

/-! ## The dominance inequalities -/

/-- **The arithmetic heart of Lemma 9.4.**  Let `y₁` be a root of `R_a` with `0 < y₁ < t`.
Write `|w|² := β - α y₁ + y₁²` (the constant term of the residual quadratic, which is
`|w|²` by Vieta).  Then `|w|² > y₁²`, `|w|² > d²`, and `y₁ |w|² = γ`.

This is exactly the paper's final computation, and it needs no discriminant:
only `R_a(y₁) = 0` and the two-sided bound on `y₁`. -/
theorem dominance_core (hs : 0 < s) (hs1 : s < 1) {y1 : ℝ}
    (hy1 : 0 < y1) (hy1t : y1 < tOf s) (hroot : R s y1 = 0) :
    y1 ^ 2 < beta s - alpha s * y1 + y1 ^ 2 ∧
      (dOf s) ^ 2 < beta s - alpha s * y1 + y1 ^ 2 ∧
      y1 * (beta s - alpha s * y1 + y1 ^ 2) = gammaR s := by
  -- `y₁ |w|² = γ` is just the root equation rearranged
  have hγ : y1 * (beta s - alpha s * y1 + y1 ^ 2) = gammaR s := by
    unfold R at hroot
    linear_combination hroot
  refine ⟨?_, ?_, hγ⟩
  · -- `|w|² - y₁² = β - α y₁ = α (t - y₁) > 0`
    have hbt := beta_eq_alpha_mul_t hs hs1
    have ha := alpha_pos hs
    nlinarith
  · -- `|w|² = γ / y₁ = d² t / y₁`, and `t > y₁`
    have hq : beta s - alpha s * y1 + y1 ^ 2 = gammaR s / y1 := by
      rw [eq_div_iff (ne_of_gt hy1)]
      linear_combination hγ
    have hdt := gammaR_eq_dOf_sq_mul_t hs hs1
    have ht := tOf_pos hs hs1
    have hd := dOf_pos hs hs1
    have hd2 : 0 < (dOf s) ^ 2 := by positivity
    rw [hq, hdt]
    rw [lt_div_iff₀ hy1]
    nlinarith [mul_lt_mul_of_pos_left hy1t hd2]

/-- **Lemma 9.4 (dominance), conditional form.**

Let `s = a² ∈ (0,1)`, let `y₁` be the real root of `R_a` with `0 < y₁ < t = (1-s)/s`,
and let `w` be a non-real root of the residual quadratic.  Then `|w| > y₁` and `|w| > d`.

The two hypotheses on `y₁` (`0 < y₁ < t`) are the content of the paper's discriminant
argument; `hroot` and the bound come from the paper's `R_a(0) < 0 < R_a(t)` step
(`exists_root_in_Ioo` gives existence, `0 < y₁` follows since `R_a(y) < 0` for `y ≤ 0`). -/
theorem lemma94_dominance (hs : 0 < s) (hs1 : s < 1) {y1 : ℝ} {w : ℂ}
    (hy1 : 0 < y1) (hy1t : y1 < tOf s) (hroot : R s y1 = 0)
    (hw : w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
      + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0)
    (hwim : w.im ≠ 0) :
    ‖w‖ > y1 ∧ ‖w‖ > dOf s := by
  obtain ⟨h1, h2, -⟩ := dominance_core hs hs1 hy1 hy1t hroot
  have hsq : ‖w‖ ^ 2 = beta s - alpha s * y1 + y1 ^ 2 := by
    rw [Complex.sq_norm]
    exact normSq_of_complex_root hw hwim
  have h1' : y1 ^ 2 < ‖w‖ ^ 2 := by rw [hsq]; exact h1
  have h2' : (dOf s) ^ 2 < ‖w‖ ^ 2 := by rw [hsq]; exact h2
  have hw0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  constructor
  · nlinarith
  · nlinarith [dOf_pos hs hs1]

/-! ## The sub-case `s ≤ 71/100`: `R_a` is strictly increasing, so the real root is unique -/

/-- The exact difference quotient of `R_a`. -/
lemma R_sub (x y : ℝ) :
    R s y - R s x =
      (y - x) * (y ^ 2 + x * y + x ^ 2 - alpha s * (y + x) + beta s) := by
  unfold R; ring

/-- The second factor, written as a sum of squares plus a constant. -/
lemma quad_factor (x y : ℝ) :
    y ^ 2 + x * y + x ^ 2 - alpha s * (y + x) + beta s
      = 3 * ((x + y) / 2 - alpha s / 3) ^ 2 + ((y - x) / 2) ^ 2
        + (beta s - (alpha s) ^ 2 / 3) := by
  ring

/-- For `0 < s ≤ 71/100` the constant `β - α²/3` is positive; explicitly
`3β - α² = 3 - 4s² - 2s³ - s⁴ > 0` (its true threshold is the root `s ≈ 0.71340` of
`s⁴ + 2s³ + 4s² - 3`). -/
lemma beta_sub_alpha_sq_div_three_pos (hs : 0 < s) (hs2 : s ≤ 71 / 100) :
    0 < beta s - (alpha s) ^ 2 / 3 := by
  have h2 : s ^ 2 ≤ (71 / 100) ^ 2 := by nlinarith
  have h3 : s ^ 3 ≤ (71 / 100) ^ 3 := by nlinarith
  have h4 : s ^ 4 ≤ (71 / 100) ^ 4 := by nlinarith
  unfold beta alpha
  nlinarith

/-- For `0 < s ≤ 71/100`, `R_a` is strictly increasing on `ℝ`. -/
theorem R_strictMono_of_le (hs : 0 < s) (hs2 : s ≤ 71 / 100) :
    StrictMono (fun y => R s y) := by
  have hc := beta_sub_alpha_sq_div_three_pos hs hs2
  intro x y hxy
  have hfac : 0 < y ^ 2 + x * y + x ^ 2 - alpha s * (y + x) + beta s := by
    rw [quad_factor]
    nlinarith [sq_nonneg ((x + y) / 2 - alpha s / 3), sq_nonneg ((y - x) / 2)]
  have := R_sub (s := s) x y
  nlinarith

/-- For `0 < s ≤ 71/100`, `R_a` has exactly one real root, and it lies in `(0, t)`. -/
theorem existsUnique_real_root_of_le (hs : 0 < s) (hs2 : s ≤ 71 / 100) :
    ∃ y1, 0 < y1 ∧ y1 < tOf s ∧ R s y1 = 0 ∧ ∀ y : ℝ, R s y = 0 → y = y1 := by
  have hs1 : s < 1 := by linarith
  obtain ⟨y1, hy1mem, hy1root⟩ := exists_root_in_Ioo hs hs1
  have hmono := R_strictMono_of_le hs hs2
  refine ⟨y1, hy1mem.1, hy1mem.2, hy1root, ?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hmono hlt
    simp only at h
    rw [hy1root, hy] at h
    exact absurd h (lt_irrefl 0)
  · have h := hmono hgt
    simp only at h
    rw [hy1root, hy] at h
    exact absurd h (lt_irrefl 0)

/-! ## The residual quadratic has negative discriminant under uniqueness -/

/-- `Q` evaluated at `y₁` is `R_a'(y₁)` in completed-square form; in particular positive. -/
lemma Q_self_pos (hs : 0 < s) (hs2 : s ≤ 71 / 100) (y1 : ℝ) : 0 < Q s y1 y1 := by
  have hc := beta_sub_alpha_sq_div_three_pos hs hs2
  have h : Q s y1 y1 = 3 * (y1 - alpha s / 3) ^ 2 + (beta s - (alpha s) ^ 2 / 3) := by
    unfold Q; ring
  rw [h]
  nlinarith [sq_nonneg (y1 - alpha s / 3)]

/-- Under uniqueness of the real root of `R_a`, the residual quadratic has strictly negative
discriminant: otherwise it would contribute a second real root. -/
theorem quad_disc_neg_of_le (hs : 0 < s) (hs2 : s ≤ 71 / 100) {y1 : ℝ}
    (hy1root : R s y1 = 0) (huniq : ∀ y : ℝ, R s y = 0 → y = y1) :
    0 < 4 * (beta s - alpha s * y1 + y1 ^ 2) - (y1 - alpha s) ^ 2 := by
  set p : ℝ := y1 - alpha s with hp
  set q : ℝ := beta s - alpha s * y1 + y1 ^ 2 with hq
  have hQ : ∀ y : ℝ, Q s y1 y = y ^ 2 + p * y + q := by
    intro y; unfold Q; rw [hp, hq]; ring
  by_contra hcon
  push Not at hcon
  have hnonneg : 0 ≤ p ^ 2 - 4 * q := by linarith
  set r : ℝ := Real.sqrt (p ^ 2 - 4 * q) with hr
  have hr2 : r ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hnonneg
  set y2 : ℝ := (-p + r) / 2 with hy2
  have hy2Q : Q s y1 y2 = 0 := by
    rw [hQ]
    rw [hy2]
    nlinarith [hr2]
  have hy2R : R s y2 = 0 := by
    rw [R_eq_mul_Q (s := s) hy1root, hy2Q, mul_zero]
  have hy2eq : y2 = y1 := huniq y2 hy2R
  have hQy1 : Q s y1 y1 = 0 := by
    rw [hy2eq] at hy2Q
    exact hy2Q
  have hpos := Q_self_pos hs hs2 y1
  linarith

/-! ## The unconditional sub-case `0 < s ≤ 71/100` -/

/-- `w = u + i·sqrt(q - u²)` is a root of `y² + p y + q` when `p = -2u`. -/
lemma quadratic_root_mk (u c p q : ℝ) (hup : p = -(2 * u)) (hc2 : c ^ 2 = q - u ^ 2) :
    (⟨u, c⟩ : ℂ) ^ 2 + ((p : ℝ) : ℂ) * ⟨u, c⟩ + ((q : ℝ) : ℂ) = 0 := by
  have hre : u ^ 2 + p * u + q - c ^ 2 = 0 := by rw [hup, hc2]; ring
  have him : 2 * u * c + p * c = 0 := by rw [hup]; ring
  have hexp : (⟨u, c⟩ : ℂ) ^ 2 + ((p : ℝ) : ℂ) * ⟨u, c⟩ + ((q : ℝ) : ℂ)
      = ((u ^ 2 + p * u + q - c ^ 2 : ℝ) : ℂ)
        + ((2 * u * c + p * c : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
      ring
    · simp [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
      ring
  rw [hexp, hre, him]
  simp

/-- **Lemma 9.4 for `0 < s ≤ 71/100`** (i.e. `0 < a ≤ √(71/100) ≈ 0.8426`), with no unproved
hypothesis.

The cubic has exactly one real root `y₁`; it lies in `(0,t)`; the residual quadratic has a
non-real conjugate pair `w, w̄`; and `|w| > max(y₁, d)`. -/
theorem lemma94_dominance_of_le (hs : 0 < s) (hs2 : s ≤ 71 / 100) :
    ∃ (y1 : ℝ) (w : ℂ), 0 < y1 ∧ y1 < tOf s ∧ R s y1 = 0 ∧
      w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
        + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 ∧
      w.im ≠ 0 ∧ ‖w‖ > y1 ∧ ‖w‖ > dOf s := by
  have hs1 : s < 1 := by linarith
  obtain ⟨y1, hy1, hy1t, hy1root, huniq⟩ := existsUnique_real_root_of_le hs hs2
  have hdisc := quad_disc_neg_of_le hs hs2 hy1root huniq
  set p : ℝ := y1 - alpha s with hp
  set q : ℝ := beta s - alpha s * y1 + y1 ^ 2 with hq
  set u : ℝ := (alpha s - y1) / 2 with hu
  have hup : p = -(2 * u) := by rw [hp, hu]; ring
  have hqc : 0 < q - u ^ 2 := by
    have h4 : 4 * (q - u ^ 2) = 4 * q - p ^ 2 := by rw [hup]; ring
    linarith
  set c : ℝ := Real.sqrt (q - u ^ 2) with hc
  have hc2 : c ^ 2 = q - u ^ 2 := Real.sq_sqrt (le_of_lt hqc)
  have hcpos : 0 < c := Real.sqrt_pos.mpr hqc
  have hroot_q : (⟨u, c⟩ : ℂ) ^ 2 + ((p : ℝ) : ℂ) * ⟨u, c⟩ + ((q : ℝ) : ℂ) = 0 :=
    quadratic_root_mk u c p q hup hc2
  have hw : (⟨u, c⟩ : ℂ) ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * ⟨u, c⟩
      + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 := by
    rw [show y1 - alpha s = p from hp.symm,
      show y1 ^ 2 - alpha s * y1 + beta s = q from by rw [hq]; ring]
    exact hroot_q
  have hwim : (⟨u, c⟩ : ℂ).im ≠ 0 := by
    simpa using hcpos.ne'
  obtain ⟨hd1, hd2⟩ := lemma94_dominance hs hs1 hy1 hy1t hy1root hw hwim
  exact ⟨y1, ⟨u, c⟩, hy1, hy1t, hy1root, hw, hwim, hd1, hd2⟩

/-! ## Bridge to the project's own cubic

`SteinGate.torusT_sym_charPoly a ζ` is the characteristic polynomial of the symmetric 3×3
block of the 2D-torus transfer matrix (`Lean/SteinGate/LeeYang/LeeYang2DTorusArcCondition.lean`).
At `ζ = i` it becomes `X³ - iαX² - βX + iγ`, and under `X = iy` it is `-i·R_a(y)`.  So the
`y_j` of the paper really are the roots of the `R_a` used above. -/

/-- `torusT_sym_charPoly a i` evaluated at `i·y` equals `-i · R_{a²}(y)`. -/
theorem charPoly_at_I (a y : ℝ) :
    (torusT_sym_charPoly a Complex.I).eval ((y : ℂ) * Complex.I)
      = -(Complex.I) * (R (a ^ 2) y : ℂ) := by
  unfold torusT_sym_charPoly R alpha beta gammaR
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  have hI2 : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hI2]
    ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI2]
    norm_num
  push_cast
  ring_nf
  rw [hI2, hI3, hI4]
  ring

/-- The antisymmetric eigenvalue at `ζ = i` is `i·d`, with `d = a²(1-a²)`. -/
theorem antisymEigen_at_I (a : ℝ) :
    torusT_antisymEigen a Complex.I = Complex.I * ((dOf (a ^ 2) : ℝ) : ℂ) := by
  unfold torusT_antisymEigen dOf
  push_cast
  ring

/-! ## The discriminant, and the one analytic input that is not proved -/

/-- The classical discriminant `α²β² - 4β³ - 4α³γ - 27γ² + 18αβγ` of `X³ - αX² + βX - γ`,
specialised to `α = α(s)`, `β = β(s)`, `γ = γ(s)`.  (This is the formula that
`Polynomial.discr` evaluates to for a monic cubic; the identification with
`Polynomial.discr` is not formalised here.) -/
def cubicDisc (s : ℝ) : ℝ :=
  (alpha s) ^ 2 * (beta s) ^ 2 - 4 * (beta s) ^ 3 - 4 * (alpha s) ^ 3 * gammaR s
    - 27 * (gammaR s) ^ 2 + 18 * alpha s * beta s * gammaR s

/-- The degree-8 threshold polynomial of paper #18; `a_c*²` is its root in `(0,1)`. -/
def P8 (x : ℝ) : ℝ :=
  x ^ 8 + 2 * x ^ 7 - 2 * x ^ 6 + 26 * x ^ 5 - 48 * x ^ 4 + 30 * x ^ 3 - 2 * x ^ 2 - 2 * x - 1

/-- **The discriminant factorization quoted in `LeeYang2DTorusArcCondition.lean`:**
`disc R_a = 4(a²-1)² · (a¹⁶ + 2a¹⁴ - 2a¹² + 26a¹⁰ - 48a⁸ + 30a⁶ - 2a⁴ - 2a² - 1)`, i.e.
`disc R_a = 4(s-1)² P8(s)` with `s = a²`.  PROVED (a `ring` identity) — no `sorry`. -/
theorem cubicDisc_eq (s : ℝ) : cubicDisc s = 4 * (s - 1) ^ 2 * P8 s := by
  unfold cubicDisc alpha beta gammaR P8
  ring

/-- **The sign of the discriminant is the sign of `P8`.**  PROVED. -/
theorem cubicDisc_neg_iff (s : ℝ) (hs : s < 1) : cubicDisc s < 0 ↔ P8 s < 0 := by
  rw [cubicDisc_eq]
  have h4 : 0 < 4 * (s - 1) ^ 2 := by
    have : s - 1 ≠ 0 := by linarith
    positivity
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

/-! ### Mathlib's `Cubic` interface

`R_a` is Mathlib's `Cubic.mk 1 (-α) β (-γ)`, and `Cubic.discr` evaluates to `cubicDisc`; so the
discriminant used here is Mathlib's.  Mathlib also supplies cubic Vieta
(`Cubic.b_eq_three_roots`, `Cubic.c_eq_three_roots`, `Cubic.d_eq_three_roots`), recorded below
for reference.  The proof route used in this file does **not** need it: `normSq_of_complex_root`
extracts `|w|² = β - αy₁ + y₁²` from the residual *quadratic* only. -/

/-- `R_a` as a Mathlib `Cubic`. -/
def Rcubic (s : ℝ) : Cubic ℝ := Cubic.mk 1 (-(alpha s)) (beta s) (-(gammaR s))

/-- Its underlying polynomial is `X³ - αX² + βX - γ`. -/
theorem Rcubic_toPoly (s : ℝ) :
    (Rcubic s).toPoly = Polynomial.X ^ 3 - Polynomial.C (alpha s) * Polynomial.X ^ 2
      + Polynomial.C (beta s) * Polynomial.X - Polynomial.C (gammaR s) := by
  simp [Rcubic, Cubic.toPoly]
  ring

/-- The discriminant used above **is** Mathlib's `Cubic.discr`. -/
theorem Rcubic_discr (s : ℝ) : (Rcubic s).discr = cubicDisc s := by
  simp [Rcubic, cubicDisc, Cubic.discr]
  ring

/-- Mathlib's cubic Vieta, specialised to `R_a`: if the roots over `ℂ` are `y₁, w, w̄`, then
`y₁ + w + w̄ = α`, `y₁w + y₁w̄ + ww̄ = β` and `y₁ww̄ = γ`. -/
theorem vieta_three_roots (s : ℝ) {y1 : ℂ} {w : ℂ}
    (h3 : (Cubic.map (algebraMap ℝ ℂ) (Rcubic s)).roots = {y1, w, (starRingEnd ℂ) w}) :
    y1 + w + (starRingEnd ℂ) w = ((alpha s : ℝ) : ℂ) ∧
      y1 * w + y1 * (starRingEnd ℂ) w + w * (starRingEnd ℂ) w = ((beta s : ℝ) : ℂ) ∧
      y1 * w * (starRingEnd ℂ) w = ((gammaR s : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hb := Cubic.b_eq_three_roots (P := Rcubic s) (φ := algebraMap ℝ ℂ)
      (x := y1) (y := w) (z := (starRingEnd ℂ) w) (by simp [Rcubic]) h3
    simp only [Rcubic, map_neg, map_one] at hb
    have hb' : -((alpha s : ℝ) : ℂ) = -(y1 + w + (starRingEnd ℂ) w) := by simpa using hb
    exact (neg_inj.mp hb').symm
  · have hc := Cubic.c_eq_three_roots (P := Rcubic s) (φ := algebraMap ℝ ℂ)
      (x := y1) (y := w) (z := (starRingEnd ℂ) w) (by simp [Rcubic]) h3
    simp only [Rcubic, map_one] at hc
    have hc' : ((beta s : ℝ) : ℂ) = y1 * w + y1 * (starRingEnd ℂ) w + w * (starRingEnd ℂ) w := by
      simpa using hc
    exact hc'.symm
  · have hd := Cubic.d_eq_three_roots (P := Rcubic s) (φ := algebraMap ℝ ℂ)
      (x := y1) (y := w) (z := (starRingEnd ℂ) w) (by simp [Rcubic]) h3
    simp only [Rcubic, map_neg, map_one] at hd
    have hd' : -((gammaR s : ℝ) : ℂ) = -(y1 * w * (starRingEnd ℂ) w) := by simpa using hd
    exact (neg_inj.mp hd').symm

/-! ### The conditional hypothesis

Everything above is unconditional.  The paper's discriminant argument is now derived from the
explicit hypothesis `P8 s < 0`: by `cubicDisc_neg_iff` this gives `disc R_a < 0`, and the
identity below forces the residual quadratic to have a non-real conjugate pair at the real root.
No root counting of `P8` is used.  The remaining formal task is to prove `P8 s < 0` on
`(0, s_c)`, which would discharge the hypothesis. -/

/-- Key identity: at a real root `y₁` of `R_a`, `disc R_a = (p²-4q) · Q(y₁)²`, where `Q = y²+py+q`
is the residual quadratic. -/
lemma cubicDisc_eq_quadDisc_mul (y1 : ℝ) (hR : R s y1 = 0) :
    cubicDisc s = ((y1 - alpha s) ^ 2 - 4 * (beta s - alpha s * y1 + y1 ^ 2)) * (Q s y1 y1) ^ 2 := by
  unfold R at hR
  unfold cubicDisc Q alpha beta gammaR at *
  linear_combination
    (4*s^6 + 12*s^5 + 3*s^4 + 103*s^3 - 27*s^2*y1^2 - 27*s^2*y1 - 99*s^2 - 27*s*y1^2 + 9*s
      + 27*y1^3 + 27*y1) * hR

/-- **PROVED (was admitted).**  No root counting of `P8` is needed: the hypothesis `P8 s < 0`
already gives `disc R_a < 0`, and the identity above forces the residual quadratic's discriminant
to be negative at any real root. -/
theorem below_threshold_structure (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (hP : P8 s < 0) :
    ∃ (y1 : ℝ) (w : ℂ), 0 < y1 ∧ y1 < tOf s ∧ R s y1 = 0 ∧
      w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
        + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 ∧ w.im ≠ 0 := by
  obtain ⟨y1, hy1mem, hy1root⟩ := exists_root_in_Ioo hs hs1
  have hd : cubicDisc s < 0 := (cubicDisc_neg_iff s hs1).2 hP
  have hid := cubicDisc_eq_quadDisc_mul (s := s) y1 hy1root
  have hD : (y1 - alpha s) ^ 2 - 4 * (beta s - alpha s * y1 + y1 ^ 2) < 0 := by
    by_contra hc
    push Not at hc
    have := mul_nonneg hc (sq_nonneg (Q s y1 y1))
    rw [← hid] at this
    linarith
  set p : ℝ := y1 - alpha s with hp
  set q : ℝ := beta s - alpha s * y1 + y1 ^ 2 with hq
  set u : ℝ := (alpha s - y1) / 2 with hu
  have hup : p = -(2 * u) := by rw [hp, hu]; ring
  have hqc : 0 < q - u ^ 2 := by
    have h4 : 4 * (q - u ^ 2) = 4 * q - p ^ 2 := by rw [hup]; ring
    linarith
  set c : ℝ := Real.sqrt (q - u ^ 2) with hc
  have hc2 : c ^ 2 = q - u ^ 2 := Real.sq_sqrt (le_of_lt hqc)
  have hcpos : 0 < c := Real.sqrt_pos.mpr hqc
  have hroot_q : (⟨u, c⟩ : ℂ) ^ 2 + ((p : ℝ) : ℂ) * ⟨u, c⟩ + ((q : ℝ) : ℂ) = 0 :=
    quadratic_root_mk u c p q hup hc2
  refine ⟨y1, ⟨u, c⟩, hy1mem.1, hy1mem.2, hy1root, ?_, ?_⟩
  · rw [show y1 - alpha s = p from hp.symm,
      show y1 ^ 2 - alpha s * y1 + beta s = q from by rw [hq]; ring]
    exact hroot_q
  · simpa using hcpos.ne'

/-- **Lemma 9.4 (dominance), conditional form.**

For every `a ∈ (0, a_c*)`, i.e. every `s = a² ∈ (0,1)` with `P8 s < 0` (equivalently
`disc R_a < 0`), there are a real root `y₁ ∈ (0,t)` of `R_a` and a non-real root `w` of the
residual quadratic, and `|w| > max(y₁, d)`. -/
theorem lemma94_dominance_full (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (hP : P8 s < 0) :
    ∃ (y1 : ℝ) (w : ℂ), 0 < y1 ∧ y1 < tOf s ∧ R s y1 = 0 ∧
      w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
        + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 ∧
      w.im ≠ 0 ∧ ‖w‖ > y1 ∧ ‖w‖ > dOf s := by
  obtain ⟨y1, w, hy1, hy1t, hroot, hw, hwim⟩ := below_threshold_structure s hs hs1 hP
  obtain ⟨hd1, hd2⟩ := lemma94_dominance hs hs1 hy1 hy1t hroot hw hwim
  exact ⟨y1, w, hy1, hy1t, hroot, hw, hwim, hd1, hd2⟩


/-! ### Discharging the hypothesis `P8 s < 0`

`P8` is negative on `[0,1/4]` by crude bounds and strictly increasing on `[1/4,1]` (its
derivative is positive there), so it is negative strictly below any root in `(0,1]`.  No Sturm
sequence is needed. -/

lemma P8_neg_small (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/4) : P8 x < 0 := by
  unfold P8
  have h2 : x^2 ≤ 1/16 := by nlinarith
  have h3 : x^3 ≤ 1/64 := by nlinarith [pow_nonneg h0 2]
  have h4 : x^4 ≤ 1/256 := by nlinarith [pow_nonneg h0 3]
  have h5 : x^5 ≤ 1/1024 := by nlinarith [pow_nonneg h0 4]
  have h6 : x^6 ≤ 1/4096 := by nlinarith [pow_nonneg h0 5]
  have h7 : x^7 ≤ 1/16384 := by nlinarith [pow_nonneg h0 6]
  have h8 : x^8 ≤ 1/65536 := by nlinarith [pow_nonneg h0 7]
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 4, pow_nonneg h0 6]

lemma P8_deriv_pos (x : ℝ) (h0 : 1/4 ≤ x) (h1 : x ≤ 1) :
    0 < 8*x^7 + 14*x^6 - 12*x^5 + 130*x^4 - 192*x^3 + 90*x^2 - 4*x - 2 := by
  nlinarith [sq_nonneg (x - 1/4), sq_nonneg (x^2 - 1/4), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    pow_pos (show (0:ℝ) < x by linarith) 3, sq_nonneg (x^2 - x), sq_nonneg (x^3 - x^2),
    mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (x - 1/2))]

lemma P8_hasDerivAt (x : ℝ) : HasDerivAt P8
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
  · exact Filter.Eventually.of_forall fun y => by simp [P8]

lemma P8_strictMonoOn : StrictMonoOn P8 (Set.Icc (1/4 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x _ => (P8_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(P8_hasDerivAt x).deriv]
    exact P8_deriv_pos x hx.1.le hx.2.le

/-- `P8 < 0` strictly below any root `y ∈ (0,1]`. -/
theorem P8_neg_of_lt_root {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy1 : y ≤ 1) (hy : P8 y = 0) :
    P8 x < 0 := by
  by_cases h : x ≤ 1/4
  · exact P8_neg_small x hx.le h
  · push Not at h
    have hy' : y ∈ Set.Icc (1/4 : ℝ) 1 := ⟨by linarith, hy1⟩
    have hx' : x ∈ Set.Icc (1/4 : ℝ) 1 := ⟨h.le, by linarith⟩
    have := P8_strictMonoOn hx' hy' hxy
    linarith


/-- **Lemma 9.4, unconditional form.**  For every `s ∈ (0, s_c)`, where `s_c ∈ (0,1]` is a root of
`P8` (the paper's `a_c*²`), the dominance conclusion holds. -/
theorem lemma94_dominance_unconditional (s sc : ℝ) (hs : 0 < s) (hssc : s < sc) (hsc1 : sc ≤ 1)
    (hsc : P8 sc = 0) :
    ∃ (y1 : ℝ) (w : ℂ), 0 < y1 ∧ y1 < tOf s ∧ R s y1 = 0 ∧
      w ^ 2 + ((y1 - alpha s : ℝ) : ℂ) * w
        + ((y1 ^ 2 - alpha s * y1 + beta s : ℝ) : ℂ) = 0 ∧
      w.im ≠ 0 ∧ ‖w‖ > y1 ∧ ‖w‖ > dOf s :=
  lemma94_dominance_full s hs (lt_of_lt_of_le hssc hsc1)
    (P8_neg_of_lt_root hs hssc hsc1 hsc)

end P2Dominance
end SteinGate
