/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Two-mode window, items (a) and (b): the exceptional point and its neighbourhood

Formalizes Steps 1-2 of `docs/notes_agent_fixed_end_proof/conj1/CONJ1.md` (paper 19, Theorem A):

* **(a) F2.**  For `IsACritical a` (so `x = a²` is the root of the octic), the rotated real cubic
  `P(X) = X³ - e1 X² + e2 X - e3` at `c = 0` (`ζ = i`) has a double real root `λ ∈ (0.6363, 0.6364)`
  and a simple real root `μ ∈ (0.03, 0.0303)`, `0 < μ < λ` (`F2`).  The double root is derived
  structurally from the vanishing discriminant (`double_root`, via `disc_identity`); only the
  enclosures use rational arithmetic on the box `a ∈ [0.863785, 0.863786]` (`LocalIndep.a0_mem`).
* **(b) F3.**  The Lagrange numerator at `ζ`, `A(X) = X² + Bp X + Gp` (rotated, `u₀ = 1`), satisfies
  `Re A(λ) > 0`, `Im A(μ) < 0` at the exceptional point (`F3`), so the resultant
  `Rres = ∏ A(λ_j) = A(λ)² A(μ)` is nonzero there, and by continuity in `(a, ζ)` it stays nonzero
  on a neighbourhood (`Rres_ne_nhds`).  `lagrange_closed_form` shows `A(λ_j)/∏(λ_j-λ_k)` are the
  coefficients `c_j` of `Qleft a ζ (n+1)/ζⁿ = Σ c_j λ_jⁿ`, so `A(λ_j) ≠ 0` iff `c_j ≠ 0`.
* **Step 2 (window).**  `two_mode_window`: there is `δ > 0` such that for every `a ∈ (a₀-δ, a₀)`
  there is `cmax > 0` such that for every `ζ` on the unit circle with `0 < Re ζ < cmax`, `0 < Im ζ`:
  the resultant is nonzero, the cubic has one real root `m ∈ (0, 1/10)` and a non-real pair
  `u ± iv` (`v > 0`), and `|u+iv|² > 1/100`, so the pair strictly dominates the real root.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndLimitAlgebra
import SteinGate.LeeYang.LeeYangFixedEndLocalIndependent

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFacts

open Complex Filter Topology

/-! ### The box for `a_c*` -/

lemma a_box {a : ℝ} (h : IsACritical a) :
    (863785 : ℝ) / 1000000 ≤ a ∧ a ≤ (863786 : ℝ) / 1000000 := LocalIndep.a0_mem h

lemma x_box {a : ℝ} (h : IsACritical a) :
    (7461245 : ℝ) / 10 ^ 7 ≤ a ^ 2 ∧ a ^ 2 ≤ (7461263 : ℝ) / 10 ^ 7 := by
  obtain ⟨h1, h2⟩ := a_box h
  constructor <;> nlinarith

/-! ### (a) F2: double root and simple root at the exceptional point -/

/-- **F2.**  At the exceptional point `(x, c) = (a_c*², 0)` the rotated cubic has a double real
root `lam ≈ 0.63634` and a simple real root `mu ≈ 0.03015`, `0 < mu < lam`. -/
theorem F2 {a : ℝ} (h : IsACritical a) :
    ∃ lam mu : ℝ, 6363 / 10000 < lam ∧ lam < 6364 / 10000 ∧ 3 / 100 < mu ∧ mu < 303 / 10000 ∧
      mu < lam ∧ e1c (a ^ 2) 0 = 2 * lam + mu ∧ e2c (a ^ 2) 0 = lam ^ 2 + 2 * lam * mu ∧
      e3c (a ^ 2) = lam ^ 2 * mu := by
  have ha0 : 0 < a := h.1
  have hs0 : 0 < a ^ 2 := by positivity
  obtain ⟨p, hp1, hp2, hQ', hQ⟩ := double_root hs0 h.2.2
  obtain ⟨hx1, hx2⟩ := x_box h
  generalize a ^ 2 = x at hs0 hQ' hQ hx1 hx2 ⊢
  have hxx1 : ((7461245 : ℝ) / 10 ^ 7) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  have hxx2 : x ^ 2 ≤ ((7461263 : ℝ) / 10 ^ 7) ^ 2 := pow_le_pow_left₀ (by linarith) hx2 2
  norm_num at hx1 hx2 hxx1 hxx2
  have hE1 : e1r x = x ^ 2 + x := by unfold e1r; ring
  have hE2 : e2r x = 1 - x ^ 2 := by unfold e2r; ring
  have e1lo : (1302826 : ℝ) / 10 ^ 6 ≤ e1r x := by rw [hE1]; linarith
  have e1hi : e1r x ≤ (1302831 : ℝ) / 10 ^ 6 := by rw [hE1]; linarith
  have e2lo : (443295 : ℝ) / 10 ^ 6 ≤ e2r x := by rw [hE2]; linarith
  have e2hi : e2r x ≤ (443300 : ℝ) / 10 ^ 6 := by rw [hE2]; linarith
  have hp_lo : (6363 / 10000 : ℝ) < p := by
    by_contra hc
    push Not at hc
    have key : 3 * p ^ 2 - 2 * e1r x * p + e2r x =
        (3 * (6363 / 10000 : ℝ) ^ 2 - 2 * e1r x * (6363 / 10000) + e2r x)
          + (p - 6363 / 10000) * (3 * (p + 6363 / 10000) - 2 * e1r x) := by ring
    have h1 : 0 ≤ (6363 / 10000 - p) * (3 * (p + 6363 / 10000) - 2 * e1r x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hp_hi : p < (6364 / 10000 : ℝ) := by
    by_contra hc
    push Not at hc
    have key : 3 * p ^ 2 - 2 * e1r x * p + e2r x =
        (3 * (6364 / 10000 : ℝ) ^ 2 - 2 * e1r x * (6364 / 10000) + e2r x)
          + (p - 6364 / 10000) * (3 * (p + 6364 / 10000) - 2 * e1r x) := by ring
    have h1 : 0 ≤ (p - 6364 / 10000) * (3 * (p + 6364 / 10000) - 2 * e1r x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨p, e1r x - 2 * p, hp_lo, hp_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · unfold e1c; unfold e1r; ring
  · unfold e2c; unfold e1r e2r at *; linear_combination hQ'
  · unfold e3c; unfold e1r e2r e3r at *
    linear_combination (-1 : ℝ) * hQ + p * hQ'

/-- The double root is a root of the discriminant: `D(x_c, 0) = 0`, structurally from `D(x,0) =
4(1-x)² octic x`. -/
theorem exceptional_disc_zero {a : ℝ} (h : IsACritical a) :
    cubicDisc (e1c (a ^ 2) 0) (e2c (a ^ 2) 0) (e3c (a ^ 2)) = 0 := by
  rw [cubicDisc_c_zero, h.2.2, mul_zero]

/-! ### (b) F3: the Lagrange numerator -/

/-- `B` coefficient of the Lagrange numerator: `Sc/ζ`. -/
def Bp (a ζ : ℂ) : ℂ := -((1 - a) * ((1 + a) * ζ + a ^ 2 * (1 - a)))
/-- `G` coefficient of the Lagrange numerator: `T0/ζ²`. -/
def Gp (a ζ : ℂ) : ℂ := a ^ 2 * ζ * (1 - a) ^ 3 * (1 + a)
/-- The Lagrange numerator `A(X) = X² + (u₁ - e₁)X + (u₂ - e₁u₁ + e₂)` of the rotated sequence
`uₙ = Qleft a ζ (n+1)/ζⁿ`. -/
def Ap (a ζ X : ℂ) : ℂ := X ^ 2 + Bp a ζ * X + Gp a ζ

lemma Ap_I (a X : ℝ) :
    Ap (a : ℂ) I (X : ℂ) =
      ((X ^ 2 - a ^ 2 * (1 - a) ^ 2 * X : ℝ) : ℂ)
        + ((a ^ 2 * (1 - a) ^ 3 * (1 + a) - (1 - a ^ 2) * X : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [Ap, Bp, Gp, pow_succ] <;> ring

/-- **F3 (pointwise).**  At the exceptional point `Re A(λ) > 0` and `Im A(μ) < 0`; in particular
both Lagrange numerators are nonzero (so `c_1, c_2, c_3 ≠ 0` there). -/
theorem F3 {a : ℝ} (h : IsACritical a) :
    ∃ lam mu : ℝ, 6363 / 10000 < lam ∧ lam < 6364 / 10000 ∧ 3 / 100 < mu ∧ mu < 303 / 10000 ∧
      mu < lam ∧ e1c (a ^ 2) 0 = 2 * lam + mu ∧ e2c (a ^ 2) 0 = lam ^ 2 + 2 * lam * mu ∧
      e3c (a ^ 2) = lam ^ 2 * mu ∧
      0 < (Ap (a : ℂ) I (lam : ℂ)).re ∧ (Ap (a : ℂ) I (mu : ℂ)).im < 0 := by
  obtain ⟨lam, mu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := F2 h
  have ha0 : 0 < a := h.1
  have ha1 : a < 1 := h.2.1
  obtain ⟨hb1, hb2⟩ := a_box h
  obtain ⟨hx1, hx2⟩ := x_box h
  refine ⟨lam, mu, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · rw [Ap_I, re_form]
    have hs : a ^ 2 * (1 - a) ^ 2 ≤ 1 / 50 := by
      have t1 : (1 - a) ≤ 137 / 1000 := by linarith
      have t2 : (1 - a) ^ 2 ≤ (137 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) t1 2
      have t3 : a ^ 2 ≤ 1 := by nlinarith
      have t4 : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
      norm_num at t2
      nlinarith
    have hl : 0 < lam := by linarith
    nlinarith
  · rw [Ap_I, im_form]
    have ht : 0 ≤ (1 - a) ^ 3 := pow_nonneg (by linarith) 3
    have t1 : (1 - a) ≤ 137 / 1000 := by linarith
    have t2 : (1 - a) ^ 3 ≤ (137 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) t1 3
    norm_num at t2
    have t3 : a ^ 2 * (1 + a) ≤ 2 := by nlinarith
    have t4 : a ^ 2 * (1 - a) ^ 3 * (1 + a) ≤ 2 * (1 - a) ^ 3 := by
      calc a ^ 2 * (1 - a) ^ 3 * (1 + a) = (a ^ 2 * (1 + a)) * (1 - a) ^ 3 := by ring
        _ ≤ 2 * (1 - a) ^ 3 := mul_le_mul_of_nonneg_right t3 ht
    have t5 : (1 - a ^ 2) * mu ≥ (2538 / 10000) * (3 / 100) := by
      apply mul_le_mul (by linarith) h3.le (by norm_num) (by linarith)
    nlinarith

/-! ### The resultant and its continuity -/

/-- `Res_X(X³ - e1 X² + e2 X - e3, X² + b X + g)`. -/
def Rform (e1 e2 e3 b g : ℂ) : ℂ :=
  b ^ 3 * e3 + b ^ 2 * e1 * e3 + b ^ 2 * e2 * g + b * e1 * e2 * g + b * e1 * g ^ 2 + b * e2 * e3
    - 3 * b * e3 * g + e1 ^ 2 * g ^ 2 - 2 * e1 * e3 * g + e2 ^ 2 * g - 2 * e2 * g ^ 2 + e3 ^ 2
    + g ^ 3

theorem prod_Ap {l1 l2 l3 e1 e2 e3 b g : ℂ} (h1 : l1 + l2 + l3 = e1)
    (h2 : l1 * l2 + l1 * l3 + l2 * l3 = e2) (h3 : l1 * l2 * l3 = e3) :
    (l1 ^ 2 + b * l1 + g) * (l2 ^ 2 + b * l2 + g) * (l3 ^ 2 + b * l3 + g) =
      Rform e1 e2 e3 b g := by
  subst h1 h2 h3
  unfold Rform
  ring

theorem continuous_Rform {X : Type*} [TopologicalSpace X] {e1 e2 e3 b g : X → ℂ}
    (h1 : Continuous e1) (h2 : Continuous e2) (h3 : Continuous e3) (hb : Continuous b)
    (hg : Continuous g) : Continuous fun x => Rform (e1 x) (e2 x) (e3 x) (b x) (g x) := by
  unfold Rform
  fun_prop

/-- The resultant `∏_j A(λ_j)` as an explicit polynomial in `(a, ζ, ζ⁻¹)`. -/
@[irreducible] def Rres (a ζ ζi : ℂ) : ℂ :=
  Rform (a ^ 4 + a ^ 2 + (ζ + ζi)) (1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (ζ + ζi))
    (a ^ 2 * (1 - a ^ 2) ^ 3) (Bp a ζ) (Gp a ζ)

/-- At the exceptional point the resultant is `A(λ)² A(μ) ≠ 0` (hand value `|Res| ≥ 7.6e-4` in
the normalization with `q₀ = 1/ζ`). -/
theorem Rres_exceptional_ne {a : ℝ} (h : IsACritical a) : Rres (a : ℂ) I I⁻¹ ≠ 0 := by
  obtain ⟨lam, mu, -, -, -, -, -, h6, h7, h8, hre, him⟩ := F3 h
  have hI : I⁻¹ = -I := Complex.inv_I
  have E1' : (lam : ℂ) + lam + mu = (a : ℂ) ^ 4 + (a : ℂ) ^ 2 + (I + I⁻¹) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h6
    simp only [e1c] at this
    push_cast at this
    rw [hI]
    linear_combination -this
  have E2' : (lam : ℂ) * lam + lam * mu + lam * mu =
      1 - (a : ℂ) ^ 4 + (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) * (I + I⁻¹) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h7
    simp only [e2c] at this
    push_cast at this
    rw [hI]
    linear_combination -this
  have E3' : (lam : ℂ) * lam * mu = (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) ^ 3 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h8
    simp only [e3c] at this
    push_cast at this
    linear_combination -this
  have hprod := prod_Ap (b := Bp (a : ℂ) I) (g := Gp (a : ℂ) I) E1' E2' E3'
  have e : Rres (a : ℂ) I I⁻¹ = Ap (a : ℂ) I lam * Ap (a : ℂ) I lam * Ap (a : ℂ) I mu := by
    unfold Rres
    rw [← hprod]
    unfold Ap
    ring
  rw [e]
  have h1 : Ap (a : ℂ) I lam ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.zero_re] at this
    linarith
  have h2 : Ap (a : ℂ) I mu ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    rw [Complex.zero_im] at this
    linarith
  exact mul_ne_zero (mul_ne_zero h1 h1) h2

set_option maxHeartbeats 1000000 in
/-- The resultant is continuous in `(a, ζ)` near `(a₀, i)`, hence nonzero on a neighbourhood. -/
theorem Rres_ne_nhds {a : ℝ} (h : IsACritical a) :
    ∃ ε > 0, ∀ a' ζ : ℂ, ‖a' - a‖ < ε → ‖ζ - I‖ < ε → Rres a' ζ ζ⁻¹ ≠ 0 := by
  have hc0 : Continuous (fun q : ℂ × ℂ × ℂ => Rres q.1 q.2.1 q.2.2) := by
    unfold Rres
    exact continuous_Rform (by fun_prop) (by fun_prop) (by fun_prop)
      (by unfold Bp; fun_prop) (by unfold Gp; fun_prop)
  have hg : ContinuousAt (fun p : ℂ × ℂ => (p.1, p.2, p.2⁻¹)) ((a : ℂ), I) :=
    ContinuousAt.prodMk continuousAt_fst
      (ContinuousAt.prodMk continuousAt_snd
        (ContinuousAt.inv₀ continuousAt_snd (by simpa using Complex.I_ne_zero)))
  have hc : ContinuousAt (fun p : ℂ × ℂ => Rres p.1 p.2 p.2⁻¹) ((a : ℂ), I) :=
    hc0.continuousAt.comp hg
  have hev : ∀ᶠ p in 𝓝 ((a : ℂ), I), Rres p.1 p.2 p.2⁻¹ ≠ 0 :=
    hc.eventually_ne (Rres_exceptional_ne h)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun a' ζ h1 h2 => hball (y := (a', ζ)) ?_⟩
  rw [Prod.dist_eq]
  simp only [dist_eq_norm]
  exact max_lt h1 h2

/-! ### Lagrange coefficients -/

/-- **Lagrange formula** for the rotated sequence `uₙ = Qleft a ζ (n+1)/ζⁿ`: the coefficient of
`λ_jⁿ` is `A(λ_j)/∏_{k≠j}(λ_j-λ_k)`. -/
theorem lagrange_closed_form (a ζ l1 l2 l3 : ℂ) (hζ : ζ ≠ 0)
    (h1 : l1 + l2 + l3 = a ^ 4 + a ^ 2 + (ζ + ζ⁻¹))
    (h2 : l1 * l2 + l1 * l3 + l2 * l3 = 1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (ζ + ζ⁻¹))
    (h3 : l1 * l2 * l3 = a ^ 2 * (1 - a ^ 2) ^ 3)
    (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3) (n : ℕ) :
    Qleft a ζ (n + 1) / ζ ^ n =
      Ap a ζ l1 / ((l1 - l2) * (l1 - l3)) * l1 ^ n
      + Ap a ζ l2 / ((l2 - l1) * (l2 - l3)) * l2 ^ n
      + Ap a ζ l3 / ((l3 - l1) * (l3 - l2)) * l3 ^ n := by
  set u : ℕ → ℂ := fun n => Qleft a ζ (n + 1) / ζ ^ n with hu
  have hqe : ∀ n, u n = ζ * qrot a ζ n := by
    intro n
    simp only [hu, qrot]
    field_simp
    ring
  have hrec : ∀ n, u (n + 3) = (l1 + l2 + l3) * u (n + 2)
      - (l1 * l2 + l1 * l3 + l2 * l3) * u (n + 1) + (l1 * l2 * l3) * u n := by
    intro n
    rw [h1, h2, h3, hqe, hqe, hqe, hqe, qrot_rec a ζ hζ n]
    have e : (a ^ 2) ^ 2 = a ^ 4 := by ring
    have e' : (a ^ 4 + a ^ 2 + (ζ + ζ⁻¹)) = (a ^ 2) ^ 2 + a ^ 2 + 2 * ((ζ + ζ⁻¹) / 2) := by ring
    rw [e']
    ring
  have cf := closed_form hrec h12 h13 h23 n
  have hu0 : u 0 = 1 := by simp [hu, Qleft_one]
  have hu1 : u 1 = (a ^ 4 + a ^ 2 + (ζ + ζ⁻¹)) + Bp a ζ := by
    simp only [hu, pow_one, zero_add]
    rw [Qleft_two', E1, Sc, Bp]
    field_simp
    ring
  have hu2 : u 2 = (a ^ 4 + a ^ 2 + (ζ + ζ⁻¹)) * u 1 - (1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (ζ + ζ⁻¹))
      + Gp a ζ := by
    have hq3 : u 2 = Qleft a ζ 3 / ζ ^ 2 := by simp [hu]
    rw [hq3, Qleft_three, Qleft_two', E1, E2, Sc, T0, Gp]
    have : u 1 = Qleft a ζ 2 / ζ := by simp [hu]
    rw [this, Qleft_two', E1, Sc]
    field_simp
    ring
  have hA : ∀ x, Aq (u 0) (u 1) (u 2) (l1 + l2 + l3) (l1 * l2 + l1 * l3 + l2 * l3) x = Ap a ζ x := by
    intro x
    rw [h1, h2, hu0]
    simp only [Aq, Ap]
    rw [hu2, hu1]
    ring
  rw [hA, hA, hA] at cf
  exact cf

/-- If the resultant is nonzero, every Lagrange numerator `A(λ_j)` is nonzero (hence every
coefficient `c_j` is). -/
theorem Ap_ne_of_Rres {a ζ l1 l2 l3 : ℂ}
    (h1 : l1 + l2 + l3 = a ^ 4 + a ^ 2 + (ζ + ζ⁻¹))
    (h2 : l1 * l2 + l1 * l3 + l2 * l3 = 1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (ζ + ζ⁻¹))
    (h3 : l1 * l2 * l3 = a ^ 2 * (1 - a ^ 2) ^ 3) (hR : Rres a ζ ζ⁻¹ ≠ 0) :
    Ap a ζ l1 ≠ 0 ∧ Ap a ζ l2 ≠ 0 ∧ Ap a ζ l3 ≠ 0 := by
  have hp := prod_Ap (b := Bp a ζ) (g := Gp a ζ) h1 h2 h3
  have e : Rres a ζ ζ⁻¹ = Ap a ζ l1 * Ap a ζ l2 * Ap a ζ l3 := by
    unfold Rres
    rw [← hp]
    unfold Ap
    ring
  rw [e] at hR
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hR), right_ne_zero_of_mul (left_ne_zero_of_mul hR),
    right_ne_zero_of_mul hR⟩

/-! ### Step 2: the real pair decomposition -/

/-- A real cubic with `P(0) < 0 < P(1/10)` and negative discriminant has a real root
`m ∈ (0, 1/10)` and a non-real pair `u ± iv`. -/
theorem pair_decomposition {e1 e2 e3 : ℝ} (he3 : 0 < e3) (hD : cubicDisc e1 e2 e3 < 0)
    (hP : 0 < (1 / 10 : ℝ) ^ 3 - e1 * (1 / 10) ^ 2 + e2 * (1 / 10) - e3) :
    ∃ m u v : ℝ, 0 < m ∧ m < 1 / 10 ∧ 0 < v ∧ 2 * u + m = e1 ∧
      u ^ 2 + v ^ 2 + 2 * u * m = e2 ∧ (u ^ 2 + v ^ 2) * m = e3 := by
  set P : ℝ → ℝ := fun X => X ^ 3 - e1 * X ^ 2 + e2 * X - e3 with hPdef
  have hcont : ContinuousOn P (Set.Icc 0 (1 / 10)) := by
    apply Continuous.continuousOn
    simp only [hPdef]
    fun_prop
  have h0 : P 0 < 0 := by simp only [hPdef]; linarith
  have h1 : 0 < P (1 / 10) := by simp only [hPdef]; linarith
  obtain ⟨m, ⟨hm0, hm1⟩, hPm⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 10) hcont
      (show (0 : ℝ) ∈ Set.Icc (P 0) (P (1 / 10)) from ⟨h0.le, h1.le⟩)
  have hm0' : m ≠ 0 := by
    intro hm; rw [hm] at hPm; linarith
  have hm1' : m ≠ 1 / 10 := by
    intro hm; rw [hm] at hPm; linarith
  have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm0')
  have hmlt : m < 1 / 10 := lt_of_le_of_ne hm1 hm1'
  simp only [hPdef] at hPm
  have he : e3 = m * (m ^ 2 - e1 * m + e2) := by linear_combination (-1 : ℝ) * hPm
  have hdisc : cubicDisc e1 e2 e3 =
      ((e1 - m) ^ 2 - 4 * (m ^ 2 - e1 * m + e2)) * (3 * m ^ 2 - 2 * e1 * m + e2) ^ 2 := by
    unfold cubicDisc
    rw [he]
    ring
  have hq : (e1 - m) ^ 2 - 4 * (m ^ 2 - e1 * m + e2) < 0 := by
    by_contra hq'
    push Not at hq'
    have := mul_nonneg hq' (sq_nonneg (3 * m ^ 2 - 2 * e1 * m + e2))
    linarith
  set d := m ^ 2 - e1 * m + e2 with hd
  have hvpos : 0 < Real.sqrt (4 * d - (e1 - m) ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hv2 : (Real.sqrt (4 * d - (e1 - m) ^ 2) / 2) ^ 2 = (4 * d - (e1 - m) ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; ring
  refine ⟨m, (e1 - m) / 2, Real.sqrt (4 * d - (e1 - m) ^ 2) / 2, hmpos, hmlt, by positivity,
    by ring, ?_, ?_⟩
  · rw [hv2]; rw [hd]; ring
  · rw [hv2]
    have : ((e1 - m) / 2) ^ 2 + (4 * d - (e1 - m) ^ 2) / 4 = d := by ring
    rw [this, he, hd]
    ring

/-- `P(1/10) > 0` and `e3 > 1/1000` on a box around the exceptional point. -/
lemma box_facts {x c : ℝ} (hx1 : (74 : ℝ) / 100 ≤ x) (hx2 : x ≤ 75 / 100) (hc : |c| ≤ 1 / 20) :
    0 < (1 / 10 : ℝ) ^ 3 - e1c x c * (1 / 10) ^ 2 + e2c x c * (1 / 10) - e3c x ∧
      1 / 1000 < e3c x := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hxy : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hxy0 : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (by linarith)
  have hxc : x * (1 - x) * c ≥ -(1 / 80) := by
    nlinarith [mul_nonneg hxy0 (show 0 ≤ c + 1 / 20 by linarith)]
  have t1 : (1 - x) ≤ 26 / 100 := by linarith
  have t1' : (25 / 100 : ℝ) ≤ 1 - x := by linarith
  have t2 : (1 - x) ^ 3 ≤ (26 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) t1 3
  have t2' : (25 / 100 : ℝ) ^ 3 ≤ (1 - x) ^ 3 := pow_le_pow_left₀ (by norm_num) t1' 3
  have t3 : x * (1 - x) ^ 3 ≤ 75 / 100 * (26 / 100 : ℝ) ^ 3 :=
    mul_le_mul hx2 t2 (by positivity) (by norm_num)
  have t4 : 74 / 100 * (25 / 100 : ℝ) ^ 3 ≤ x * (1 - x) ^ 3 :=
    mul_le_mul hx1 t2' (by positivity) (by linarith)
  have hxx : x ^ 2 ≤ (75 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hx2 2
  have hxx' : (74 / 100 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx1 2
  norm_num at t3 t4 hxx hxx'
  unfold e1c e2c e3c
  constructor
  · nlinarith
  · linarith

set_option maxHeartbeats 4000000 in
/-- **Step 2 (window).**  There is `δ > 0` such that for every `a ∈ (a₀-δ, a₀)` there is `cmax > 0`
such that for all `ζ` on the unit circle with `0 < Re ζ < cmax`, `0 < Im ζ`: the resultant is
nonzero, and the rotated cubic (real, `c = Re ζ`) has a real root `m ∈ (0, 1/10)` and a non-real
pair `u ± iv` (`v > 0`) with `|u+iv|² > 1/100`, i.e. the pair strictly dominates the real root. -/
theorem two_mode_window {a0 : ℝ} (h0 : IsACritical a0) :
    ∃ δ > 0, ∀ a : ℝ, a0 - δ < a → a < a0 →
      ∃ cmax > 0, ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < ζ.re → ζ.re < cmax → 0 < ζ.im →
        Rres (a : ℂ) ζ ζ⁻¹ ≠ 0 ∧
        ∃ m u v : ℝ, 0 < m ∧ m < 1 / 10 ∧ 0 < v ∧ 1 / 100 < u ^ 2 + v ^ 2 ∧
          2 * u + m = e1c (a ^ 2) ζ.re ∧ u ^ 2 + v ^ 2 + 2 * u * m = e2c (a ^ 2) ζ.re ∧
          (u ^ 2 + v ^ 2) * m = e3c (a ^ 2) := by
  obtain ⟨ε, hε, hRes⟩ := Rres_ne_nhds h0
  obtain ⟨hb1, hb2⟩ := a_box h0
  refine ⟨min ε (1 / 1000), by positivity, fun a ha1 ha2 => ?_⟩
  have hδ1 : min ε (1 / 1000) ≤ ε := min_le_left _ _
  have hδ2 : min ε (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
  have ha0 : 0 < a := by linarith
  have hax : a ^ 2 < a0 ^ 2 := by nlinarith [h0.1]
  have hx1 : (74 : ℝ) / 100 ≤ a ^ 2 := by
    have hal : (8627 : ℝ) / 10000 ≤ a := by linarith
    have := pow_le_pow_left₀ (by norm_num) hal 2
    norm_num at this
    linarith
  have hx2 : a ^ 2 ≤ 75 / 100 := by
    obtain ⟨-, h2⟩ := x_box h0
    linarith
  have hxlt : a ^ 2 < 1 := by linarith
  -- negative discriminant on the axis `c = 0`
  have hoct : octic (a ^ 2) < 0 :=
    octic_neg_of_lt_root (by positivity) hax (by nlinarith [h0.1, h0.2.1]) h0.2.2
  have hD0 : cubicDisc (e1c (a ^ 2) 0) (e2c (a ^ 2) 0) (e3c (a ^ 2)) < 0 := by
    rw [cubicDisc_c_zero]
    have : 0 < (1 - a ^ 2) ^ 2 := by
      have : 0 < 1 - a ^ 2 := by linarith
      positivity
    nlinarith
  have hcont : ContinuousAt (fun c : ℝ => cubicDisc (e1c (a ^ 2) c) (e2c (a ^ 2) c) (e3c (a ^ 2))) 0 := by
    apply Continuous.continuousAt
    unfold cubicDisc e1c e2c e3c
    fun_prop
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ),
      cubicDisc (e1c (a ^ 2) c) (e2c (a ^ 2) c) (e3c (a ^ 2)) < 0 :=
    hcont.eventually_lt continuousAt_const hD0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hηD⟩ := hev
  refine ⟨min (min η (ε / 2)) (1 / 20), by positivity, fun ζ hζ hre hrc him => ?_⟩
  have hm1 : min (min η (ε / 2)) (1 / 20) ≤ min η (ε / 2) := min_le_left _ _
  have hm2 : min (min η (ε / 2)) (1 / 20) ≤ 1 / 20 := min_le_right _ _
  have hm3 : min η (ε / 2) ≤ η := min_le_left _ _
  have hm4 : min η (ε / 2) ≤ ε / 2 := min_le_right _ _
  have hcirc : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ
    rw [hζ, Complex.normSq_apply] at this
    nlinarith
  -- closeness to `i`
  have himle : ζ.im ≤ 1 := by nlinarith [sq_nonneg ζ.re, sq_nonneg (ζ.im - 1)]
  have himge : 1 - ζ.re ^ 2 ≤ ζ.im := by nlinarith [mul_nonneg him.le (sub_nonneg.2 himle)]
  have hζI : ‖ζ - I‖ < ε := by
    have hsq : ‖ζ - I‖ ^ 2 = 2 - 2 * ζ.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith
    have hlt : ‖ζ - I‖ ^ 2 < ε ^ 2 := by
      rw [hsq]
      have h4 : ζ.re < ε / 2 := by linarith
      have h5 : ζ.re ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ h4 hre.le two_ne_zero
      have h6 : 0 < ε ^ 2 := by positivity
      have h7 : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  have haε : ‖(a : ℂ) - (a0 : ℂ)‖ < ε := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨hRes (a : ℂ) ζ haε hζI, ?_⟩
  have hD : cubicDisc (e1c (a ^ 2) ζ.re) (e2c (a ^ 2) ζ.re) (e3c (a ^ 2)) < 0 := by
    apply hηD
    rw [Real.dist_eq, sub_zero, abs_of_pos hre]
    linarith
  have hc : |ζ.re| ≤ 1 / 20 := by rw [abs_of_pos hre]; linarith
  obtain ⟨hP, he3⟩ := box_facts hx1 hx2 hc
  obtain ⟨m, u, v, hm0, hm1', hv, hu1, hu2, hu3⟩ := pair_decomposition (by linarith) hD hP
  refine ⟨m, u, v, hm0, hm1', hv, ?_, hu1, hu2, hu3⟩
  have : e3c (a ^ 2) < (u ^ 2 + v ^ 2) / 10 := by
    rw [← hu3]
    have : 0 < u ^ 2 + v ^ 2 := by positivity
    nlinarith
  linarith

end TwoModeFacts
end FixedEndCylinder
end SteinGate
