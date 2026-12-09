/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Paper 19, Theorem A: the two-mode window `TwoModeWindow a0 δ`, unconditionally

This file proves

  `theorem twoModeWindow {a0 : ℝ} (h : IsACritical a0) : ∃ δ > 0, TwoModeWindow a0 δ`

i.e. the analytic hypothesis `TwoModeWindow` of `LeeYangFixedEndLimitAssembly.lean` (Steps 2-4 of
`docs/notes_agent_fixed_end_proof/conj1/CONJ1.md`) is a theorem.

## Route

Fix `a` in the interval supplied by `TwoModeFacts.two_mode_window` and a point `c₀ ∈ (0,1)` with
`c₀ < cmax`.  At the circle point `ζ₀ = c₀ + i√(1-c₀²)`:

* the rotated cubic `Y³ - E1 Y² + E2 Y - E3` has a real root `m ∈ (0,1/10)` and a non-real pair
  `u ± iv` with `|u+iv|² > 1/100` (`two_mode_window`), all simple, the pair strictly dominating,
  and the Lagrange numerators nonzero (`Ap_ne_of_Rres` + `Rres ≠ 0`);
* hence `TwoModeFamily.exists_threeModeFamily` gives analytic branches `λ₁, λ₂, λ₃` with
  `λ₂ = conj λ₁` and `λ₃` real **on the unit circle** (conjugation symmetry + uniqueness of a root
  near a simple root), the three-mode formula and geometric dominance;
* the real root branch `μ(c) = (λ₃ (c + i√(1-c²))).re` is differentiable, positive and satisfies the
  real cubic, so `TwoModeFacts.exists_deriv_cosTheta_ne_zero` produces `c*` where
  `θ(c) = arccos ((E1 - μ)/(2√(E3/μ)))` has `θ'(c*) ≠ 0`;
* `deriv_arccos_ne_zero` upgrades this to `θ'(φ*) ≠ 0` in the angle variable, and
  `deriv_ratio_circle_ne` yields `(λ₁/λ₂)'(ζ*) ≠ 0` and `‖λ₁/λ₂(ζ*)‖ = 1`;
* `exists_log_branch` supplies the logarithm `ℓ` of `λ₁/λ₂` with `Re ℓ(ζ*) = 0` and
  `ℓ'(ζ*) ≠ 0`, and `TwoModeFamily.twoModeData_of_family` assembles `TwoModeData`.

No `sorry`, no `native_decide`, no new axioms.
-/
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFactsExceptional
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFactsAnalytic
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFamilyWitness
import SteinGate.LeeYang.LeeYangFixedEndLimitAssembly
import SteinGate.LeeYang.LeeYangFixedEndInvariantCert

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeWindowAux

open Complex Filter Topology Metric
open TwoModeFamily TwoModeFacts

/-! ## 1. The unit-circle point with prescribed real part -/

/-- The point `c + i √(1-c²)` of the unit circle. -/
noncomputable def circ (c : ℝ) : ℂ := (c : ℂ) + ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) * I

@[simp] lemma circ_re (c : ℝ) : (circ c).re = c := by simp [circ]
@[simp] lemma circ_im (c : ℝ) : (circ c).im = Real.sqrt (1 - c ^ 2) := by simp [circ]

lemma circ_normSq {c : ℝ} (h : c ^ 2 ≤ 1) : Complex.normSq (circ c) = 1 := by
  rw [Complex.normSq_apply, circ_re, circ_im]
  have hs : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 := by
    rw [← sq, Real.sq_sqrt (by linarith)]
  rw [hs]; ring

lemma circ_norm {c : ℝ} (h : c ^ 2 ≤ 1) : ‖circ c‖ = 1 := by
  have h2 : ‖circ c‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, circ_normSq h]
  nlinarith [norm_nonneg (circ c)]

lemma circ_im_pos {c : ℝ} (h : c ^ 2 < 1) : 0 < (circ c).im := by
  rw [circ_im]; exact Real.sqrt_pos.2 (by linarith)

lemma circ_sq_le_one {c : ℝ} (h1 : 0 < c) (h2 : c < 1) : c ^ 2 ≤ 1 := by nlinarith

lemma circ_ne_zero {c : ℝ} (h : c ^ 2 ≤ 1) : circ c ≠ 0 := by
  intro h0
  have h1 := circ_norm h
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma circ_add_inv {c : ℝ} (h : c ^ 2 ≤ 1) : circ c + (circ c)⁻¹ = ((2 * c : ℝ) : ℂ) := by
  have h1 := half_add_inv_of_norm_eq_one (circ_norm h)
  have h2 := congrArg (fun w : ℂ => 2 * w) h1
  have e : 2 * ((circ c + (circ c)⁻¹) / 2) = circ c + (circ c)⁻¹ := by ring
  rw [e] at h2
  have e2 : 2 * ((circ c).re : ℂ) = ((2 * c : ℝ) : ℂ) := by rw [circ_re]; push_cast; ring
  rw [e2] at h2
  exact h2

/-- The conjugate of a unit complex number is its inverse. -/
lemma conj_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z = z⁻¹ := by
  have h : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [Complex.inv_def, h]
  norm_num

/-- The norm is invariant under complex conjugation. -/
lemma norm_conj_eq (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
  simpa using norm_star z

/-- Conjugation commutes with multiplication by a real scalar. -/
lemma conj_mul_ofReal (r : ℝ) (z : ℂ) :
    (starRingEnd ℂ) ((r : ℂ) * z) = (r : ℂ) * (starRingEnd ℂ) z := by
  rw [map_mul]
  simp

/-- `circ` is real-differentiable. -/
lemma circ_differentiableAt {c : ℝ} (h : c ^ 2 < 1) : DifferentiableAt ℝ circ c := by
  have hc : circ = fun t : ℝ => (t : ℂ) + ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * I := by
    funext t; simp [circ]
  rw [hc]
  have hsq : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - t ^ 2)) c := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · show (1 : ℝ) - c ^ 2 ≠ 0
      intro h0; nlinarith
  have h1 : DifferentiableAt ℝ (fun t : ℝ => ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) c :=
    Complex.ofRealCLM.differentiableAt.comp c hsq
  exact Complex.ofRealCLM.differentiableAt.add (h1.mul_const I)

lemma circ_continuousAt {c : ℝ} (h : c ^ 2 < 1) : ContinuousAt circ c :=
  (circ_differentiableAt h).continuousAt

/-! ## 2. The rotated coefficients as functions of `z` -/

/-- `e1F a z = (a²)² + a² + (z + z⁻¹)`: the `E1` coefficient of the rotated cubic. -/
noncomputable def e1F (a : ℂ) : ℂ → ℂ := fun z => (a ^ 2) ^ 2 + a ^ 2 + (z + z⁻¹)

/-- `e2F a z = 1 - (a²)² + a²(1-a²)(z + z⁻¹)`: the `E2` coefficient. -/
noncomputable def e2F (a : ℂ) : ℂ → ℂ :=
  fun z => 1 - (a ^ 2) ^ 2 + a ^ 2 * (1 - a ^ 2) * (z + z⁻¹)

/-- `e3F a = a²(1-a²)³`, constant in `z`. -/
noncomputable def e3F (a : ℂ) : ℂ → ℂ := fun _ => a ^ 2 * (1 - a ^ 2) ^ 3

/-- The rotated sequence `q n z = qrot a z n = Qleft a z (n+1) / z^(n+1)`. -/
noncomputable def qF (a : ℂ) : ℕ → ℂ → ℂ := fun n z => qrot a z n

lemma e1F_eq_raw (a z : ℂ) : e1F a z = a ^ 4 + a ^ 2 + (z + z⁻¹) := by
  unfold e1F; ring

lemma e2F_eq_raw (a z : ℂ) : e2F a z = 1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (z + z⁻¹) := by
  unfold e2F; ring

lemma e3F_eq_raw (a z : ℂ) : e3F a z = a ^ 2 * (1 - a ^ 2) ^ 3 := rfl

/-! ### Analyticity away from `z = 0` -/

lemma analyticAt_e1F {a z0 : ℂ} (hz0 : z0 ≠ 0) : AnalyticAt ℂ (e1F a) z0 := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hz0] with z hz
  unfold e1F
  exact (by fun_prop (disch := assumption) :
    DifferentiableAt ℂ (fun w : ℂ => (a ^ 2) ^ 2 + a ^ 2 + (w + w⁻¹)) z)

lemma analyticAt_e2F {a z0 : ℂ} (hz0 : z0 ≠ 0) : AnalyticAt ℂ (e2F a) z0 := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hz0] with z hz
  unfold e2F
  exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ
    (fun w : ℂ => 1 - (a ^ 2) ^ 2 + a ^ 2 * (1 - a ^ 2) * (w + w⁻¹)) z)

lemma analyticAt_e3F {a z0 : ℂ} : AnalyticAt ℂ (e3F a) z0 := analyticAt_const

/-! ### The rotated coefficients on the unit circle are real -/

lemma e1F_circ {a : ℝ} {c : ℝ} (h : c ^ 2 ≤ 1) :
    e1F (a : ℂ) (circ c) = ((e1c (a ^ 2) c : ℝ) : ℂ) := by
  simp only [e1F]
  rw [circ_add_inv h]
  unfold e1c
  push_cast
  ring

lemma e2F_circ {a : ℝ} {c : ℝ} (h : c ^ 2 ≤ 1) :
    e2F (a : ℂ) (circ c) = ((e2c (a ^ 2) c : ℝ) : ℂ) := by
  simp only [e2F]
  rw [circ_add_inv h]
  unfold e2c
  push_cast
  ring

lemma e3F_circ {a : ℝ} {c : ℝ} :
    e3F (a : ℂ) (circ c) = ((e3c (a ^ 2) : ℝ) : ℂ) := by
  simp only [e3F, e3c]
  push_cast
  ring

/-! ### Conjugation symmetry of the coefficients on the unit circle -/

lemma conj_e1F {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (e1F (a : ℂ) z) = e1F (a : ℂ) z := by
  have hc : (starRingEnd ℂ) z = z⁻¹ := conj_eq_inv_of_norm_one hz
  have hc2 : (starRingEnd ℂ) z⁻¹ = z := by rw [map_inv₀, hc, inv_inv]
  rw [e1F_eq_raw]
  simp only [map_add, map_pow, map_mul, Complex.conj_ofReal, hc, hc2]
  ring

lemma conj_e2F {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (e2F (a : ℂ) z) = e2F (a : ℂ) z := by
  have hc : (starRingEnd ℂ) z = z⁻¹ := conj_eq_inv_of_norm_one hz
  have hc2 : (starRingEnd ℂ) z⁻¹ = z := by rw [map_inv₀, hc, inv_inv]
  rw [e2F_eq_raw]
  simp only [map_sub, map_add, map_pow, map_mul, map_one, Complex.conj_ofReal, hc, hc2]
  ring

lemma conj_e3F {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (e3F (a : ℂ) z) = e3F (a : ℂ) z := by
  rw [e3F_eq_raw]
  simp only [map_pow, map_mul, map_sub, map_one, Complex.conj_ofReal]

/-! ## 3. Cubic root calculus -/

/-- A monic cubic with three distinct roots is the product of the linear factors. -/
theorem cubic_eq_prod {e1 e2 e3 a b c : ℂ}
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Y : ℂ) :
    cubic e1 e2 e3 Y = (Y - a) * (Y - b) * (Y - c) := by
  obtain ⟨h1, h2, h3⟩ := cubic_vieta ha hb hc hab hac hbc
  unfold cubic
  rw [h1, h2, h3]
  ring

/-- A root of a cubic with three distinct roots is one of them. -/
theorem cubic_root_cases {e1 e2 e3 a b c y : ℂ}
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : cubic e1 e2 e3 y = 0) : y = a ∨ y = b ∨ y = c := by
  have h := cubic_eq_prod ha hb hc hab hac hbc y
  rw [hy] at h
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 h2)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
  · exact Or.inr (Or.inr (sub_eq_zero.1 h1))

/-- Uniqueness of a root in a small disc around a simple root. -/
theorem cubic_root_unique_near {e1 e2 e3 a b c y : ℂ}
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : cubic e1 e2 e3 y = 0) (hy1 : ‖y - b‖ < ‖a - b‖) (hy2 : ‖y - b‖ < ‖c - b‖) : y = b := by
  rcases cubic_root_cases ha hb hc hab hac hbc hy with h | h | h
  · rw [h] at hy1
    exact absurd hy1 (lt_irrefl _)
  · exact h
  · rw [h] at hy2
    exact absurd hy2 (lt_irrefl _)

lemma im_ofReal (m : ℝ) : ((m : ℂ)).im = 0 := by simp
lemma im_add_I (p q : ℝ) : ((p : ℂ) + (q : ℂ) * I).im = q := by simp
lemma im_sub_I (p q : ℝ) : ((p : ℂ) - (q : ℂ) * I).im = -q := by simp

/-- Conjugating a root of a cubic with real coefficients gives a root. -/
theorem cubic_conj_root {e1 e2 e3 w : ℂ}
    (h1 : (starRingEnd ℂ) e1 = e1) (h2 : (starRingEnd ℂ) e2 = e2) (h3 : (starRingEnd ℂ) e3 = e3)
    (hw : cubic e1 e2 e3 w = 0) : cubic e1 e2 e3 ((starRingEnd ℂ) w) = 0 := by
  have h := congrArg (starRingEnd ℂ) hw
  rw [map_zero] at h
  unfold cubic at h ⊢
  rw [← h]
  simp only [map_sub, map_add, map_mul, map_pow, h1, h2, h3]

/-- Two real roots of a cubic that also has a non-real conjugate pair coincide. -/
theorem real_root_unique {e1 e2 e3 : ℂ} {m m' p q : ℝ}
    (hm : cubic e1 e2 e3 ((m : ℝ) : ℂ) = 0) (hm' : cubic e1 e2 e3 ((m' : ℝ) : ℂ) = 0)
    (hp : cubic e1 e2 e3 ((p : ℂ) + (q : ℂ) * I) = 0)
    (hq' : cubic e1 e2 e3 ((p : ℂ) - (q : ℂ) * I) = 0) (hq : q ≠ 0) : m = m' := by
  have h1 : ((m : ℝ) : ℂ) ≠ ((p : ℂ) + (q : ℂ) * I) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_ofReal, im_add_I] at him
    exact hq him.symm
  have h2 : ((m : ℝ) : ℂ) ≠ ((p : ℂ) - (q : ℂ) * I) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_ofReal, im_sub_I] at him
    exact hq (by linarith)
  have h3 : ((p : ℂ) + (q : ℂ) * I) ≠ ((p : ℂ) - (q : ℂ) * I) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_add_I, im_sub_I] at him
    exact hq (by linarith)
  rcases cubic_root_cases hm hp hq' h1 h2 h3 (y := ((m' : ℝ) : ℂ)) hm' with h | h | h
  · exact_mod_cast h.symm
  · exfalso
    have him := congrArg Complex.im h
    rw [im_ofReal, im_add_I] at him
    exact hq him.symm
  · exfalso
    have him := congrArg Complex.im h
    rw [im_ofReal, im_sub_I] at him
    exact hq (by linarith)

/-- A real cubic with a real root `m` and a non-real conjugate pair also has the pair as roots of the
complexified cubic, and conversely.  Packaging of the Vieta relations. -/
theorem cubic_of_pair {e1 e2 e3 m u v : ℝ} (h1 : 2 * u + m = e1)
    (h2 : u ^ 2 + v ^ 2 + 2 * u * m = e2) (h3 : (u ^ 2 + v ^ 2) * m = e3) :
    cubic ((e1 : ℝ) : ℂ) ((e2 : ℝ) : ℂ) ((e3 : ℝ) : ℂ) ((u : ℂ) + (v : ℂ) * I) = 0 ∧
    cubic ((e1 : ℝ) : ℂ) ((e2 : ℝ) : ℂ) ((e3 : ℝ) : ℂ) ((u : ℂ) - (v : ℂ) * I) = 0 ∧
    cubic ((e1 : ℝ) : ℂ) ((e2 : ℝ) : ℂ) ((e3 : ℝ) : ℂ) ((m : ℂ)) = 0 := by
  have hI : I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hfac : ∀ Y : ℂ, Y ^ 3 - ((e1 : ℝ) : ℂ) * Y ^ 2 + ((e2 : ℝ) : ℂ) * Y - ((e3 : ℝ) : ℂ)
      = (Y - (m : ℂ)) * (Y - ((u : ℂ) + (v : ℂ) * I)) * (Y - ((u : ℂ) - (v : ℂ) * I)) := by
    intro Y
    have h1' : ((e1 : ℝ) : ℂ)
        = (m : ℂ) + ((u : ℂ) + (v : ℂ) * I) + ((u : ℂ) - (v : ℂ) * I) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at this ⊢
      linear_combination -this
    have h2' : ((e2 : ℝ) : ℂ)
        = (m : ℂ) * ((u : ℂ) + (v : ℂ) * I) + (m : ℂ) * ((u : ℂ) - (v : ℂ) * I)
          + ((u : ℂ) + (v : ℂ) * I) * ((u : ℂ) - (v : ℂ) * I) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h2
      push_cast at this ⊢
      linear_combination -this + (v : ℂ) ^ 2 * hI
    have h3' : ((e3 : ℝ) : ℂ)
        = (m : ℂ) * (((u : ℂ) + (v : ℂ) * I) * ((u : ℂ) - (v : ℂ) * I)) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h3
      push_cast at this ⊢
      linear_combination -this + ((m : ℂ) * (v : ℂ) ^ 2) * hI
    rw [h1', h2', h3']
    ring
  have key := hfac ((u : ℂ) + (v : ℂ) * I)
  have hz : ((u : ℂ) + (v : ℂ) * I) - ((u : ℂ) + (v : ℂ) * I) = 0 := by ring
  rw [hz] at key
  simp only [mul_zero, zero_mul] at key
  have key2 := hfac ((u : ℂ) - (v : ℂ) * I)
  have hz2 : ((u : ℂ) - (v : ℂ) * I) - ((u : ℂ) - (v : ℂ) * I) = 0 := by ring
  rw [hz2] at key2
  simp only [mul_zero, zero_mul] at key2
  have key3 := hfac ((m : ℂ))
  have hz3 : ((m : ℂ)) - ((m : ℂ)) = 0 := by ring
  rw [hz3] at key3
  simp only [mul_zero, zero_mul] at key3
  unfold cubic
  exact ⟨key, key2, key3⟩

/-! ## 4. The rotated sequence `qrot` -/

lemma qrot_zero {a z : ℂ} (hz : z ≠ 0) : qrot a z 0 = z⁻¹ := by
  rw [show qrot a z 0 = uSeq a z 0 / z ^ (0 + 1) from rfl, uSeq_zero, pow_one, one_div]

lemma E1_eq_mul {a z : ℂ} (hz : z ≠ 0) : E1 a z = z * e1F a z := by
  unfold E1 e1F; field_simp; ring

lemma E2_eq_mul {a z : ℂ} (hz : z ≠ 0) : E2 a z = z ^ 2 * e2F a z := by
  unfold E2 e2F; field_simp; ring

lemma Sc_eq_mul (a z : ℂ) : Sc a z = z * Bp a z := by unfold Sc Bp; ring

lemma T0_eq_mul (a z : ℂ) : T0 a z = z ^ 2 * Gp a z := by unfold T0 Gp; ring

lemma qrot_one {a z : ℂ} (hz : z ≠ 0) : qrot a z 1 = (e1F a z + Bp a z) / z := by
  have h : qrot a z 1 = (E1 a z + Sc a z) / z ^ 2 := by
    rw [show qrot a z 1 = uSeq a z 1 / z ^ (1 + 1) from rfl, uSeq_one]
  rw [h, E1_eq_mul hz, Sc_eq_mul]
  field_simp

lemma qrot_two {a z : ℂ} (hz : z ≠ 0) :
    qrot a z 2 = (e1F a z * (e1F a z + Bp a z) - e2F a z + Gp a z) / z := by
  have h : qrot a z 2 = (E1 a z * (E1 a z + Sc a z) - E2 a z + T0 a z) / z ^ 3 := by
    rw [show qrot a z 2 = uSeq a z 2 / z ^ (2 + 1) from rfl, uSeq_two]
  rw [h, E1_eq_mul hz, E2_eq_mul hz, Sc_eq_mul, T0_eq_mul]
  field_simp

/-- The Lagrange numerator computed from `qrot a z ·` is `z⁻¹` times `Ap a z`. -/
theorem lagA_qrot {a z X : ℂ} (hz : z ≠ 0) :
    lagA (e1F a z) (e2F a z) (qrot a z 0) (qrot a z 1) (qrot a z 2) X = z⁻¹ * Ap a z X := by
  rw [qrot_zero hz, qrot_one hz, qrot_two hz, div_eq_mul_inv, div_eq_mul_inv]
  unfold lagA Ap
  ring

/-- Non-vanishing of the Lagrange coefficients (item F3) from the non-vanishing of the resultant. -/
theorem lagC_ne_of_Rres {a z : ℂ} (hz : z ≠ 0) {l1 l2 l3 : ℂ}
    (h1 : l1 + l2 + l3 = a ^ 4 + a ^ 2 + (z + z⁻¹))
    (h2 : l1 * l2 + l1 * l3 + l2 * l3 = 1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (z + z⁻¹))
    (h3 : l1 * l2 * l3 = a ^ 2 * (1 - a ^ 2) ^ 3)
    (hR : Rres a z z⁻¹ ≠ 0) (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) :
    lagC (e1F a z) (e2F a z) (qrot a z 0) (qrot a z 1) (qrot a z 2) l1 l2 l3 ≠ 0 := by
  have hAp : Ap a z l1 ≠ 0 := (Ap_ne_of_Rres h1 h2 h3 hR).1
  have hA : lagA (a ^ 4 + a ^ 2 + (z + z⁻¹)) (1 - a ^ 4 + a ^ 2 * (1 - a ^ 2) * (z + z⁻¹))
      (qrot a z 0) (qrot a z 1) (qrot a z 2) l1 = z⁻¹ * Ap a z l1 := by
    rw [← e1F_eq_raw, ← e2F_eq_raw]
    exact lagA_qrot hz
  unfold lagC
  rw [e1F_eq_raw, e2F_eq_raw, hA]
  exact div_ne_zero (mul_ne_zero (inv_ne_zero hz) hAp)
    (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13))

/-! ## 5. The data at a point of the unit circle -/

/-- Everything `two_mode_window` provides at a point of the unit circle with `0 < Re < cmax`. -/
structure CircleData (a c : ℝ) where
  c_pos : 0 < c
  c_lt_one : c < 1
  m : ℝ
  u : ℝ
  v : ℝ
  m_pos : 0 < m
  m_lt : m < 1 / 10
  v_pos : 0 < v
  rho_gt : 1 / 100 < u ^ 2 + v ^ 2
  vieta1 : 2 * u + m = e1c (a ^ 2) c
  vieta2 : u ^ 2 + v ^ 2 + 2 * u * m = e2c (a ^ 2) c
  vieta3 : (u ^ 2 + v ^ 2) * m = e3c (a ^ 2)
  rres : Rres (a : ℂ) (circ c) (circ c)⁻¹ ≠ 0

theorem circleData_nonempty {a cmax : ℝ} (hcm1 : cmax ≤ 1)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < ζ.re → ζ.re < cmax → 0 < ζ.im →
      Rres (a : ℂ) ζ ζ⁻¹ ≠ 0 ∧
      ∃ m u v : ℝ, 0 < m ∧ m < 1 / 10 ∧ 0 < v ∧ 1 / 100 < u ^ 2 + v ^ 2 ∧
        2 * u + m = e1c (a ^ 2) ζ.re ∧ u ^ 2 + v ^ 2 + 2 * u * m = e2c (a ^ 2) ζ.re ∧
        (u ^ 2 + v ^ 2) * m = e3c (a ^ 2))
    {c : ℝ} (hc0 : 0 < c) (hcm : c < cmax) : Nonempty (CircleData a c) := by
  have hc1 : c < 1 := lt_of_lt_of_le hcm hcm1
  have hsq : c ^ 2 ≤ 1 := circ_sq_le_one hc0 hc1
  have hnorm : ‖circ c‖ = 1 := circ_norm hsq
  have him : 0 < (circ c).im := circ_im_pos (by nlinarith)
  obtain ⟨hr, m, u, v, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h (circ c) hnorm (by simpa using hc0) (by simpa using hcm) him
  exact ⟨⟨hc0, hc1, m, u, v, h1, h2, h3, h4, by simpa using h5, by simpa using h6, h7, hr⟩⟩

/-- The circle data, chosen classically (`CircleData` is a type, so the existential data of
`two_mode_window` is extracted with choice). -/
noncomputable def circleData_of_forall {a cmax : ℝ} (hcm1 : cmax ≤ 1)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < ζ.re → ζ.re < cmax → 0 < ζ.im →
      Rres (a : ℂ) ζ ζ⁻¹ ≠ 0 ∧
      ∃ m u v : ℝ, 0 < m ∧ m < 1 / 10 ∧ 0 < v ∧ 1 / 100 < u ^ 2 + v ^ 2 ∧
        2 * u + m = e1c (a ^ 2) ζ.re ∧ u ^ 2 + v ^ 2 + 2 * u * m = e2c (a ^ 2) ζ.re ∧
        (u ^ 2 + v ^ 2) * m = e3c (a ^ 2))
    {c : ℝ} (hc0 : 0 < c) (hcm : c < cmax) : CircleData a c :=
  Classical.choice (circleData_nonempty hcm1 h hc0 hcm)

/-! ## 6. The three-mode family at a point of the unit circle -/

lemma analyticAt_Bp {a z0 : ℂ} : AnalyticAt ℂ (Bp a) z0 := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards with z
  unfold Bp
  fun_prop

lemma analyticAt_Gp {a z0 : ℂ} : AnalyticAt ℂ (Gp a) z0 := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards with z
  unfold Gp
  fun_prop

lemma analyticAt_qF_zero {a z0 : ℂ} (hz0 : z0 ≠ 0) : AnalyticAt ℂ (qF a 0) z0 := by
  refine (analyticAt_inv hz0).congr ?_
  filter_upwards [eventually_ne_nhds hz0] with z hz
  exact (qrot_zero hz).symm

lemma analyticAt_qF_one {a z0 : ℂ} (hz0 : z0 ≠ 0) : AnalyticAt ℂ (qF a 1) z0 := by
  have hcongr : (fun z : ℂ => (e1F a z + Bp a z) / z) =ᶠ[𝓝 z0] qF a 1 := by
    filter_upwards [eventually_ne_nhds hz0] with z hz
    exact (qrot_one hz).symm
  refine (AnalyticAt.div ?_ ?_ ?_).congr hcongr
  · exact (analyticAt_e1F hz0).add (analyticAt_Bp)
  · exact analyticAt_id
  · simpa using hz0

lemma analyticAt_qF_two {a z0 : ℂ} (hz0 : z0 ≠ 0) : AnalyticAt ℂ (qF a 2) z0 := by
  have hcongr : (fun z : ℂ => (e1F a z * (e1F a z + Bp a z) - e2F a z + Gp a z) / z)
      =ᶠ[𝓝 z0] qF a 2 := by
    filter_upwards [eventually_ne_nhds hz0] with z hz
    exact (qrot_two hz).symm
  refine (AnalyticAt.div ?_ ?_ ?_).congr hcongr
  · exact (((analyticAt_e1F hz0).mul ((analyticAt_e1F hz0).add analyticAt_Bp)).sub
      (analyticAt_e2F hz0)).add analyticAt_Gp
  · exact analyticAt_id
  · simpa using hz0

set_option maxHeartbeats 1600000 in
/-- **The analytic three-mode family at a point of the unit circle.** -/
theorem exists_family {a : ℝ} {c : ℝ} (D : CircleData a c) :
    ∃ F : ThreeModeFamily (e1F (a : ℂ)) (e2F (a : ℂ)) (e3F (a : ℂ)) (qF (a : ℂ)) (circ c),
      F.lam1 (circ c) = (D.u : ℂ) + (D.v : ℂ) * I ∧
      F.lam2 (circ c) = (D.u : ℂ) - (D.v : ℂ) * I ∧
      F.lam3 (circ c) = (D.m : ℂ) := by
  have hsq : c ^ 2 ≤ 1 := circ_sq_le_one D.c_pos D.c_lt_one
  have hz0 : circ c ≠ 0 := circ_ne_zero hsq
  have hE1 : e1F (a : ℂ) (circ c) = ((e1c (a ^ 2) c : ℝ) : ℂ) := e1F_circ hsq
  have hE2 : e2F (a : ℂ) (circ c) = ((e2c (a ^ 2) c : ℝ) : ℂ) := e2F_circ hsq
  have hE3 : e3F (a : ℂ) (circ c) = ((e3c (a ^ 2) : ℝ) : ℂ) := e3F_circ
  obtain ⟨hr1, hr2, hr3⟩ := cubic_of_pair D.vieta1 D.vieta2 D.vieta3
  have hroot1 : cubic (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (e3F (a : ℂ) (circ c))
      ((D.u : ℂ) + (D.v : ℂ) * I) = 0 := by
    rw [hE1, hE2, hE3]; exact hr1
  have hroot2 : cubic (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (e3F (a : ℂ) (circ c))
      ((D.u : ℂ) - (D.v : ℂ) * I) = 0 := by
    rw [hE1, hE2, hE3]; exact hr2
  have hroot3 : cubic (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (e3F (a : ℂ) (circ c))
      ((D.m : ℂ)) = 0 := by
    rw [hE1, hE2, hE3]; exact hr3
  have h12 : ((D.u : ℂ) + (D.v : ℂ) * I) ≠ ((D.u : ℂ) - (D.v : ℂ) * I) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_add_I, im_sub_I] at him
    linarith [D.v_pos]
  have h13 : ((D.u : ℂ) + (D.v : ℂ) * I) ≠ ((D.m : ℂ)) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_add_I, im_ofReal] at him
    linarith [D.v_pos]
  have h23 : ((D.u : ℂ) - (D.v : ℂ) * I) ≠ ((D.m : ℂ)) := by
    intro h
    have him := congrArg Complex.im h
    rw [im_sub_I, im_ofReal] at him
    linarith [D.v_pos]
  have hrho_sq : ‖(D.u : ℂ) + (D.v : ℂ) * I‖ ^ 2 = D.u ^ 2 + D.v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hrho : (1 / 10 : ℝ) < ‖(D.u : ℂ) + (D.v : ℂ) * I‖ := by
    nlinarith [norm_nonneg ((D.u : ℂ) + (D.v : ℂ) * I), D.rho_gt]
  have hrho_sq2 : ‖(D.u : ℂ) - (D.v : ℂ) * I‖ ^ 2 = D.u ^ 2 + D.v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hrho2 : (1 / 10 : ℝ) < ‖(D.u : ℂ) - (D.v : ℂ) * I‖ := by
    nlinarith [norm_nonneg ((D.u : ℂ) - (D.v : ℂ) * I), D.rho_gt, hrho_sq2]
  have hd1 : ‖(D.m : ℂ)‖ < ‖(D.u : ℂ) + (D.v : ℂ) * I‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.m_pos]
    linarith [D.m_lt]
  have hd2 : ‖(D.m : ℂ)‖ < ‖(D.u : ℂ) - (D.v : ℂ) * I‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.m_pos]
    linarith [D.m_lt]
  -- the Vieta relations in the raw form used by `Ap_ne_of_Rres`
  have hv0 := cubic_vieta hroot1 hroot2 hroot3 h12 h13 h23
  have hv1 : ((D.u : ℂ) + (D.v : ℂ) * I) + ((D.u : ℂ) - (D.v : ℂ) * I) + (D.m : ℂ)
      = (a : ℂ) ^ 4 + (a : ℂ) ^ 2 + (circ c + (circ c)⁻¹) :=
    hv0.1.symm.trans (e1F_eq_raw (a : ℂ) (circ c))
  have hv2 : ((D.u : ℂ) + (D.v : ℂ) * I) * ((D.u : ℂ) - (D.v : ℂ) * I)
      + ((D.u : ℂ) + (D.v : ℂ) * I) * (D.m : ℂ) + ((D.u : ℂ) - (D.v : ℂ) * I) * (D.m : ℂ)
      = 1 - (a : ℂ) ^ 4 + (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) * (circ c + (circ c)⁻¹) :=
    hv0.2.1.symm.trans (e2F_eq_raw (a : ℂ) (circ c))
  have hv3 : ((D.u : ℂ) + (D.v : ℂ) * I) * ((D.u : ℂ) - (D.v : ℂ) * I) * (D.m : ℂ)
      = (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) ^ 3 :=
    hv0.2.2.symm.trans (e3F_eq_raw (a : ℂ) (circ c))
  have hc1 : lagC (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (qrot (a : ℂ) (circ c) 0)
      (qrot (a : ℂ) (circ c) 1) (qrot (a : ℂ) (circ c) 2)
      ((D.u : ℂ) + (D.v : ℂ) * I) ((D.u : ℂ) - (D.v : ℂ) * I) (D.m : ℂ) ≠ 0 :=
    lagC_ne_of_Rres hz0 hv1 hv2 hv3 D.rres h12 h13
  have hc2 : lagC (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (qrot (a : ℂ) (circ c) 0)
      (qrot (a : ℂ) (circ c) 1) (qrot (a : ℂ) (circ c) 2)
      ((D.u : ℂ) - (D.v : ℂ) * I) ((D.u : ℂ) + (D.v : ℂ) * I) (D.m : ℂ) ≠ 0 := by
    have hv0' := cubic_vieta hroot2 hroot1 hroot3 h12.symm h23 h13
    exact lagC_ne_of_Rres hz0 (hv0'.1.symm.trans (e1F_eq_raw (a : ℂ) (circ c)))
      (hv0'.2.1.symm.trans (e2F_eq_raw (a : ℂ) (circ c)))
      (hv0'.2.2.symm.trans (e3F_eq_raw (a : ℂ) (circ c))) D.rres h12.symm h23
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_threeModeFamily (he1 := analyticAt_e1F hz0)
    (he2 := analyticAt_e2F hz0) (he3 := analyticAt_e3F)
    (hq0 := analyticAt_qF_zero hz0) (hq1 := analyticAt_qF_one hz0)
    (hq2 := analyticAt_qF_two hz0)
    (hrec := by
      filter_upwards [eventually_ne_nhds hz0] with z hz n
      have h1 : e1F (a : ℂ) z = (a ^ 2) ^ 2 + a ^ 2 + 2 * ((z + z⁻¹) / 2) := by
        unfold e1F; ring
      have h2 : e2F (a : ℂ) z = 1 - (a ^ 2) ^ 2 + 2 * a ^ 2 * (1 - a ^ 2) * ((z + z⁻¹) / 2) := by
        unfold e2F; ring
      have h3 : e3F (a : ℂ) z = a ^ 2 * (1 - a ^ 2) ^ 3 := rfl
      rw [h1, h2, h3]
      exact qrot_rec (a : ℂ) z hz n)
    hroot1 hroot2 hroot3 h12 h13 h23 hd1 hd2 hc1 hc2
  exact ⟨F, hF1, hF2, hF3⟩

/-! ## 7. Restriction of a family to a smaller disc -/

/-- Restrict a three-mode family to a smaller disc. -/
def restrictFamily {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {zs : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q zs) (r' : ℝ) (hr' : 0 < r') (hsub : r' ≤ F.r) :
    ThreeModeFamily e1 e2 e3 q zs where
  r := r'
  r_pos := hr'
  lam1 := F.lam1
  lam2 := F.lam2
  lam3 := F.lam3
  c1 := F.c1
  c2 := F.c2
  c3 := F.c3
  ratio := F.ratio
  C := F.C
  ratio_nonneg := F.ratio_nonneg
  ratio_lt_one := F.ratio_lt_one
  lam1_diff := F.lam1_diff.mono (ball_subset_ball hsub)
  lam2_diff := F.lam2_diff.mono (ball_subset_ball hsub)
  lam3_diff := F.lam3_diff.mono (ball_subset_ball hsub)
  c1_diff := F.c1_diff.mono (ball_subset_ball hsub)
  c2_diff := F.c2_diff.mono (ball_subset_ball hsub)
  c3_diff := F.c3_diff.mono (ball_subset_ball hsub)
  root1 := fun z hz => F.root1 z (ball_subset_ball hsub hz)
  root2 := fun z hz => F.root2 z (ball_subset_ball hsub hz)
  root3 := fun z hz => F.root3 z (ball_subset_ball hsub hz)
  ne12 := fun z hz => F.ne12 z (ball_subset_ball hsub hz)
  ne13 := fun z hz => F.ne13 z (ball_subset_ball hsub hz)
  ne23 := fun z hz => F.ne23 z (ball_subset_ball hsub hz)
  c1_eq := fun z hz => F.c1_eq z (ball_subset_ball hsub hz)
  c2_eq := fun z hz => F.c2_eq z (ball_subset_ball hsub hz)
  c3_eq := fun z hz => F.c3_eq z (ball_subset_ball hsub hz)
  c1_ne := fun z hz => F.c1_ne z (ball_subset_ball hsub hz)
  c2_ne := fun z hz => F.c2_ne z (ball_subset_ball hsub hz)
  formula := fun n z hz => F.formula n z (ball_subset_ball hsub hz)
  lam1_ne := fun z hz => F.lam1_ne z (ball_subset_ball hsub hz)
  lam2_ne := fun z hz => F.lam2_ne z (ball_subset_ball hsub hz)
  dom1 := fun z hz => F.dom1 z (ball_subset_ball hsub hz)
  dom2 := fun z hz => F.dom2 z (ball_subset_ball hsub hz)
  R_bound := fun n z hz => F.R_bound n z (ball_subset_ball hsub hz)

/-! ## 8. `λ₃` is real and `λ₂ = conj λ₁` on the unit circle -/

lemma continuousAt_lam1 {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {zs : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q zs) : ContinuousAt F.lam1 zs :=
  (F.lam1_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self F.r_pos))).continuousAt

lemma continuousAt_lam2 {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {zs : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q zs) : ContinuousAt F.lam2 zs :=
  (F.lam2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self F.r_pos))).continuousAt

lemma continuousAt_lam3 {e1 e2 e3 : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {zs : ℂ}
    (F : ThreeModeFamily e1 e2 e3 q zs) : ContinuousAt F.lam3 zs :=
  (F.lam3_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self F.r_pos))).continuousAt

set_option maxHeartbeats 800000 in
/-- `λ₃` is real on the unit circle near the base point. -/
theorem exists_ball_lam3_real {a : ℝ} {zs : ℂ} {p q m : ℝ}
    (F : ThreeModeFamily (e1F (a : ℂ)) (e2F (a : ℂ)) (e3F (a : ℂ)) (qF (a : ℂ)) zs)
    (h1 : F.lam1 zs = (p : ℂ) + (q : ℂ) * I)
    (h2 : F.lam2 zs = (p : ℂ) - (q : ℂ) * I)
    (h3 : F.lam3 zs = (m : ℂ)) (hq : q ≠ 0) :
    ∃ r > 0, r ≤ F.r ∧ ∀ z ∈ ball zs r, ‖z‖ = 1 → (F.lam3 z).im = 0 := by
  have hc1 := continuousAt_lam1 F
  have hc2 := continuousAt_lam2 F
  have hc3 := continuousAt_lam3 F
  have hd13 : 0 < ‖((p : ℂ) + (q : ℂ) * I) - (m : ℂ)‖ := by
    apply norm_pos_iff.2
    intro hz
    have him : q = 0 := by
      have h := congrArg Complex.im hz
      simpa [Complex.sub_im, im_add_I, im_ofReal] using h
    exact hq him
  have hd23 : 0 < ‖((p : ℂ) - (q : ℂ) * I) - (m : ℂ)‖ := by
    apply norm_pos_iff.2
    intro hz
    have him : q = 0 := by
      have h := congrArg Complex.im hz
      simpa [Complex.sub_im, im_sub_I, im_ofReal] using h
    exact hq (by linarith)
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = min ‖((p : ℂ) + (q : ℂ) * I) - (m : ℂ)‖
      ‖((p : ℂ) - (q : ℂ) * I) - (m : ℂ)‖ := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hddef]; exact lt_min hd13 hd23
  have ev1 : ∀ᶠ z in 𝓝 zs, d / 2 < ‖F.lam1 z - F.lam3 z‖ := by
    have hcont : ContinuousAt (fun z => ‖F.lam1 z - F.lam3 z‖) zs := (hc1.sub hc3).norm
    have hv : ‖F.lam1 zs - F.lam3 zs‖ = ‖((p : ℂ) + (q : ℂ) * I) - (m : ℂ)‖ := by rw [h1, h3]
    refine continuousAt_const.eventually_lt hcont ?_
    rw [hv]
    have : d ≤ ‖((p : ℂ) + (q : ℂ) * I) - (m : ℂ)‖ := by rw [hddef]; exact min_le_left _ _
    linarith
  have ev2 : ∀ᶠ z in 𝓝 zs, d / 2 < ‖F.lam2 z - F.lam3 z‖ := by
    have hcont : ContinuousAt (fun z => ‖F.lam2 z - F.lam3 z‖) zs := (hc2.sub hc3).norm
    have hv : ‖F.lam2 zs - F.lam3 zs‖ = ‖((p : ℂ) - (q : ℂ) * I) - (m : ℂ)‖ := by rw [h2, h3]
    refine continuousAt_const.eventually_lt hcont ?_
    rw [hv]
    have : d ≤ ‖((p : ℂ) - (q : ℂ) * I) - (m : ℂ)‖ := by rw [hddef]; exact min_le_right _ _
    linarith
  have ev3 : ∀ᶠ z in 𝓝 zs, ‖F.lam3 z - (m : ℂ)‖ < d / 8 := by
    have hcont : ContinuousAt (fun z => ‖F.lam3 z - (m : ℂ)‖) zs := (hc3.sub continuousAt_const).norm
    have hv : ‖F.lam3 zs - (m : ℂ)‖ = 0 := by rw [h3, sub_self, norm_zero]
    exact hcont.eventually_lt continuousAt_const (by rw [hv]; linarith)
  have ev4 : ∀ᶠ z in 𝓝 zs, z ∈ ball zs F.r := isOpen_ball.mem_nhds (mem_ball_self F.r_pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨min r F.r, lt_min hr F.r_pos, min_le_right _ _, ?_⟩
  intro z hz hnorm
  have hzr : z ∈ ball zs r := ball_subset_ball (min_le_left _ _) hz
  have hzF : z ∈ ball zs F.r := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨hA, hB, hC, -⟩ := hball z hzr
  have hconj : (starRingEnd ℂ) (m : ℂ) = (m : ℂ) := by simp
  have hyroot : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
      ((starRingEnd ℂ) (F.lam3 z)) = 0 :=
    cubic_conj_root (conj_e1F hnorm) (conj_e2F hnorm) (conj_e3F hnorm) (F.root3 z hzF)
  have hnear : ‖(starRingEnd ℂ) (F.lam3 z) - (m : ℂ)‖ = ‖F.lam3 z - (m : ℂ)‖ := by
    have e : (starRingEnd ℂ) (F.lam3 z) - (m : ℂ) = (starRingEnd ℂ) (F.lam3 z - (m : ℂ)) := by
      rw [map_sub, hconj]
    rw [e, norm_conj_eq]
  have hdiff : ‖(starRingEnd ℂ) (F.lam3 z) - F.lam3 z‖ < ‖F.lam1 z - F.lam3 z‖ := by
    have hsplit : (starRingEnd ℂ) (F.lam3 z) - F.lam3 z
        = ((starRingEnd ℂ) (F.lam3 z) - (m : ℂ)) + ((m : ℂ) - F.lam3 z) := by ring
    calc ‖(starRingEnd ℂ) (F.lam3 z) - F.lam3 z‖
        = ‖((starRingEnd ℂ) (F.lam3 z) - (m : ℂ)) + ((m : ℂ) - F.lam3 z)‖ := by rw [hsplit]
      _ ≤ ‖(starRingEnd ℂ) (F.lam3 z) - (m : ℂ)‖ + ‖(m : ℂ) - F.lam3 z‖ := norm_add_le _ _
      _ = 2 * ‖F.lam3 z - (m : ℂ)‖ := by
          rw [hnear]
          have h1 : ‖(m : ℂ) - F.lam3 z‖ = ‖F.lam3 z - (m : ℂ)‖ := norm_sub_rev _ _
          rw [h1]
          ring
      _ < d / 4 := by linarith
      _ < ‖F.lam1 z - F.lam3 z‖ := by linarith
  have hdiff2 : ‖(starRingEnd ℂ) (F.lam3 z) - F.lam3 z‖ < ‖F.lam2 z - F.lam3 z‖ := by
    have hsplit : (starRingEnd ℂ) (F.lam3 z) - F.lam3 z
        = ((starRingEnd ℂ) (F.lam3 z) - (m : ℂ)) + ((m : ℂ) - F.lam3 z) := by ring
    calc ‖(starRingEnd ℂ) (F.lam3 z) - F.lam3 z‖
        = ‖((starRingEnd ℂ) (F.lam3 z) - (m : ℂ)) + ((m : ℂ) - F.lam3 z)‖ := by rw [hsplit]
      _ ≤ ‖(starRingEnd ℂ) (F.lam3 z) - (m : ℂ)‖ + ‖(m : ℂ) - F.lam3 z‖ := norm_add_le _ _
      _ = 2 * ‖F.lam3 z - (m : ℂ)‖ := by
          rw [hnear]
          have h1 : ‖(m : ℂ) - F.lam3 z‖ = ‖F.lam3 z - (m : ℂ)‖ := norm_sub_rev _ _
          rw [h1]
          ring
      _ < d / 4 := by linarith
      _ < ‖F.lam2 z - F.lam3 z‖ := by linarith
  have hyeq : (starRingEnd ℂ) (F.lam3 z) = F.lam3 z :=
    cubic_root_unique_near (F.root1 z hzF) (F.root3 z hzF) (F.root2 z hzF)
      (F.ne13 z hzF) (F.ne12 z hzF) (F.ne23 z hzF).symm hyroot hdiff hdiff2
  have him := congrArg Complex.im hyeq
  simp only [Complex.conj_im, Complex.sub_im, Complex.ofReal_im] at him
  linarith

set_option maxHeartbeats 800000 in
/-- `λ₂ = conj λ₁` on the unit circle near the base point. -/
theorem exists_ball_lam2_conj {a : ℝ} {zs : ℂ} {p q m : ℝ}
    (F : ThreeModeFamily (e1F (a : ℂ)) (e2F (a : ℂ)) (e3F (a : ℂ)) (qF (a : ℂ)) zs)
    (h1 : F.lam1 zs = (p : ℂ) + (q : ℂ) * I)
    (h2 : F.lam2 zs = (p : ℂ) - (q : ℂ) * I)
    (h3 : F.lam3 zs = (m : ℂ)) (hq : q ≠ 0) :
    ∃ r > 0, r ≤ F.r ∧ ∀ z ∈ ball zs r, ‖z‖ = 1 → F.lam2 z = (starRingEnd ℂ) (F.lam1 z) := by
  have hc1 := continuousAt_lam1 F
  have hc2 := continuousAt_lam2 F
  have hc3 := continuousAt_lam3 F
  have hd12 : 0 < ‖((p : ℂ) + (q : ℂ) * I) - ((p : ℂ) - (q : ℂ) * I)‖ := by
    apply norm_pos_iff.2
    intro hz
    have him : q = 0 := by
      have h := congrArg Complex.im hz
      simpa [Complex.sub_im, im_add_I, im_sub_I] using h
    exact hq (by linarith)
  have hd32 : 0 < ‖(m : ℂ) - ((p : ℂ) - (q : ℂ) * I)‖ := by
    apply norm_pos_iff.2
    intro hz
    have him : q = 0 := by
      have h := congrArg Complex.im hz
      simpa [Complex.sub_im, im_ofReal, im_sub_I] using h
    exact hq (by linarith)
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = min ‖((p : ℂ) + (q : ℂ) * I) - ((p : ℂ) - (q : ℂ) * I)‖
      ‖(m : ℂ) - ((p : ℂ) - (q : ℂ) * I)‖ := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hddef]; exact lt_min hd12 hd32
  have ev1 : ∀ᶠ z in 𝓝 zs, d / 2 < ‖F.lam1 z - F.lam2 z‖ := by
    have hcont : ContinuousAt (fun z => ‖F.lam1 z - F.lam2 z‖) zs := (hc1.sub hc2).norm
    have hv : ‖F.lam1 zs - F.lam2 zs‖
        = ‖((p : ℂ) + (q : ℂ) * I) - ((p : ℂ) - (q : ℂ) * I)‖ := by rw [h1, h2]
    refine continuousAt_const.eventually_lt hcont ?_
    rw [hv]
    have hle : d ≤ ‖((p : ℂ) + (q : ℂ) * I) - ((p : ℂ) - (q : ℂ) * I)‖ := by
      rw [hddef]; exact min_le_left _ _
    linarith
  have ev2 : ∀ᶠ z in 𝓝 zs, d / 2 < ‖F.lam3 z - F.lam2 z‖ := by
    have hcont' : ContinuousAt (fun z => ‖F.lam3 z - F.lam2 z‖) zs :=
      (hc3.sub hc2).norm
    have hv : ‖F.lam3 zs - F.lam2 zs‖ = ‖(m : ℂ) - ((p : ℂ) - (q : ℂ) * I)‖ := by rw [h3, h2]
    refine continuousAt_const.eventually_lt hcont' ?_
    rw [hv]
    have hle : d ≤ ‖(m : ℂ) - ((p : ℂ) - (q : ℂ) * I)‖ := by
      rw [hddef]; exact min_le_right _ _
    linarith
  have ev3 : ∀ᶠ z in 𝓝 zs, ‖F.lam1 z - ((p : ℂ) + (q : ℂ) * I)‖ < d / 8 := by
    have hcont : ContinuousAt (fun z => ‖F.lam1 z - ((p : ℂ) + (q : ℂ) * I)‖) zs :=
      (hc1.sub continuousAt_const).norm
    have hv : ‖F.lam1 zs - ((p : ℂ) + (q : ℂ) * I)‖ = 0 := by rw [h1, sub_self, norm_zero]
    exact hcont.eventually_lt continuousAt_const (by rw [hv]; linarith)
  have ev4 : ∀ᶠ z in 𝓝 zs, ‖F.lam2 z - ((p : ℂ) - (q : ℂ) * I)‖ < d / 8 := by
    have hcont : ContinuousAt (fun z => ‖F.lam2 z - ((p : ℂ) - (q : ℂ) * I)‖) zs :=
      (hc2.sub continuousAt_const).norm
    have hv : ‖F.lam2 zs - ((p : ℂ) - (q : ℂ) * I)‖ = 0 := by rw [h2, sub_self, norm_zero]
    exact hcont.eventually_lt continuousAt_const (by rw [hv]; linarith)
  have ev5 : ∀ᶠ z in 𝓝 zs, z ∈ ball zs F.r := isOpen_ball.mem_nhds (mem_ball_self F.r_pos)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨min r F.r, lt_min hr F.r_pos, min_le_right _ _, ?_⟩
  intro z hz hnorm
  have hzr : z ∈ ball zs r := ball_subset_ball (min_le_left _ _) hz
  have hzF : z ∈ ball zs F.r := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨hA, hB, hC, hD, -⟩ := hball z hzr
  have hconj1 : (starRingEnd ℂ) ((p : ℂ) + (q : ℂ) * I) = (p : ℂ) - (q : ℂ) * I := by
    apply Complex.ext <;> simp
  have hyroot : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
      ((starRingEnd ℂ) (F.lam1 z)) = 0 :=
    cubic_conj_root (conj_e1F hnorm) (conj_e2F hnorm) (conj_e3F hnorm) (F.root1 z hzF)
  have hnear : ‖(starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I)‖
      = ‖F.lam1 z - ((p : ℂ) + (q : ℂ) * I)‖ := by
    have e : (starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I)
        = (starRingEnd ℂ) (F.lam1 z - ((p : ℂ) + (q : ℂ) * I)) := by
      rw [map_sub, hconj1]
    rw [e, norm_conj_eq]
  have hdiff : ‖(starRingEnd ℂ) (F.lam1 z) - F.lam2 z‖ < ‖F.lam1 z - F.lam2 z‖ := by
    have hsplit : (starRingEnd ℂ) (F.lam1 z) - F.lam2 z
        = ((starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I))
          + (((p : ℂ) - (q : ℂ) * I) - F.lam2 z) := by ring
    calc ‖(starRingEnd ℂ) (F.lam1 z) - F.lam2 z‖
        = ‖((starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I))
          + (((p : ℂ) - (q : ℂ) * I) - F.lam2 z)‖ := by rw [hsplit]
      _ ≤ ‖(starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I)‖
          + ‖((p : ℂ) - (q : ℂ) * I) - F.lam2 z‖ := norm_add_le _ _
      _ = ‖F.lam1 z - ((p : ℂ) + (q : ℂ) * I)‖ + ‖F.lam2 z - ((p : ℂ) - (q : ℂ) * I)‖ := by
          rw [hnear]
          congr 1
          exact norm_sub_rev _ _
      _ < d / 4 := by linarith
      _ < ‖F.lam1 z - F.lam2 z‖ := by linarith
  have hdiff2 : ‖(starRingEnd ℂ) (F.lam1 z) - F.lam2 z‖ < ‖F.lam3 z - F.lam2 z‖ := by
    have hsplit : (starRingEnd ℂ) (F.lam1 z) - F.lam2 z
        = ((starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I))
          + (((p : ℂ) - (q : ℂ) * I) - F.lam2 z) := by ring
    calc ‖(starRingEnd ℂ) (F.lam1 z) - F.lam2 z‖
        = ‖((starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I))
          + (((p : ℂ) - (q : ℂ) * I) - F.lam2 z)‖ := by rw [hsplit]
      _ ≤ ‖(starRingEnd ℂ) (F.lam1 z) - ((p : ℂ) - (q : ℂ) * I)‖
          + ‖((p : ℂ) - (q : ℂ) * I) - F.lam2 z‖ := norm_add_le _ _
      _ = ‖F.lam1 z - ((p : ℂ) + (q : ℂ) * I)‖ + ‖F.lam2 z - ((p : ℂ) - (q : ℂ) * I)‖ := by
          rw [hnear]
          congr 1
          exact norm_sub_rev _ _
      _ < d / 4 := by linarith
      _ < ‖F.lam3 z - F.lam2 z‖ := by linarith
  exact (cubic_root_unique_near (F.root1 z hzF) (F.root2 z hzF) (F.root3 z hzF)
    (F.ne12 z hzF) (F.ne13 z hzF) (F.ne23 z hzF) hyroot hdiff hdiff2).symm

/-! ## 9. The ratio `λ₁/λ₂` on the unit circle -/

/-- On the unit circle, `λ₁/λ₂ = exp (2 i θ)` with `cos θ = cosTheta x μ (Re z)`. -/
theorem ratio_eq_exp {L1 L2 L3 : ℂ} {x c : ℝ} {μ : ℝ → ℝ}
    (hs1 : L1 + L2 + L3 = ((e1c x c : ℝ) : ℂ))
    (hs3 : L1 * L2 * L3 = ((e3c x : ℝ) : ℂ))
    (hL2 : L2 = (starRingEnd ℂ) L1)
    (hL3 : L3 = ((μ c : ℝ) : ℂ))
    (him : 0 < L1.im) (he3 : 0 < e3c x) (hμ : 0 < μ c) :
    L1 / L2 = Complex.exp ((2 * Real.arccos (cosTheta x μ c) : ℝ) * I) := by
  have hL1ne : L1 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at him
    exact lt_irrefl _ him
  have hμne : μ c ≠ 0 := ne_of_gt hμ
  have hI : I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hprod : ‖L1‖ ^ 2 * μ c = e3c x := by
    have hmul : L1 * (starRingEnd ℂ) L1 = ((‖L1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h := hs3
    rw [hL2, hL3, hmul] at h
    have h' : ((‖L1‖ ^ 2 * μ c : ℝ) : ℂ) = ((e3c x : ℝ) : ℂ) := by
      push_cast at h ⊢
      exact h
    exact_mod_cast h'
  have hsum : 2 * L1.re + μ c = e1c x c := by
    have h := hs1
    rw [hL2, hL3] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (e3c x / μ c) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact Real.sqrt_pos.2 (by positivity)
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hρneC : ((ρ : ℂ)) ≠ 0 := by
    intro h0
    exact hρne (Complex.ofReal_injective (by rw [h0]; simp))
  have hρsq : ρ ^ 2 = ‖L1‖ ^ 2 := by
    rw [hρdef, Real.sq_sqrt (by positivity)]
    rw [div_eq_iff hμne]
    linarith [hprod]
  have hρ : ρ = ‖L1‖ := by nlinarith [norm_nonneg L1, hρsq]
  have hC : cosTheta x μ c = L1.re / ρ := by
    unfold cosTheta
    rw [← hρdef]
    have hnum : e1c x c - μ c = 2 * L1.re := by linarith
    rw [hnum]
    field_simp
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = L1.im / ρ := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hSdef]; exact div_pos him hρpos
  have hSsq : S ^ 2 = 1 - (L1.re / ρ) ^ 2 := by
    have hnorm : L1.re ^ 2 + L1.im ^ 2 = ρ ^ 2 := by
      rw [hρ, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hSdef, div_pow]
    field_simp
    nlinarith [hnorm]
  have hCS : (L1.re / ρ) ^ 2 + S ^ 2 = 1 := by
    rw [hSsq]; ring
  have hCabs : (L1.re / ρ) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hSpos]
  have hθc : Real.cos (Real.arccos (L1.re / ρ)) = L1.re / ρ :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hθs : Real.sin (Real.arccos (L1.re / ρ)) = S := by
    rw [Real.sin_arccos]
    have h1 : 1 - (L1.re / ρ) ^ 2 = S ^ 2 := by rw [hSsq]
    rw [h1, Real.sqrt_sq hSpos.le]
  have hre1 : L1.re = ρ * (L1.re / ρ) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ L1.re hρne).symm
  have him1 : L1.im = ρ * S := by
    rw [hSdef, mul_comm]
    exact (div_mul_cancel₀ L1.im hρne).symm
  have hL1val : L1 = ((ρ : ℂ)) * (((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I) := by
    rw [show ((ρ : ℂ)) * (((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I)
        = (((ρ * (L1.re / ρ) : ℝ) : ℂ) + ((ρ * S : ℝ) : ℂ) * I) by push_cast; ring]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
      linarith [hre1]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      linarith [him1]
  have hconjA : (starRingEnd ℂ) (((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I)
      = (((L1.re / ρ : ℝ) : ℂ) - ((S : ℝ) : ℂ) * I) := by
    rw [map_add, map_mul]
    simp only [Complex.conj_ofReal, Complex.conj_I]
    ring
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = L1.re / ρ := ⟨_, rfl⟩
  have hconj_cc : (starRingEnd ℂ) ((cc : ℂ) + ((S : ℝ) : ℂ) * I)
      = ((cc : ℂ) - ((S : ℝ) : ℂ) * I) := by
    rw [map_add, map_mul]
    simp only [Complex.conj_ofReal, Complex.conj_I]
    ring
  have hL2val : L2 = ((ρ : ℂ)) * ((cc : ℂ) - ((S : ℝ) : ℂ) * I) := by
    have hL1v : L1 = ((ρ : ℂ)) * ((cc : ℂ) + ((S : ℝ) : ℂ) * I) := by
      rw [hcc]; exact hL1val
    rw [hL2, hL1v, conj_mul_ofReal, hconj_cc]
  have hAB : (((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I)
      * (((L1.re / ρ : ℝ) : ℂ) - ((S : ℝ) : ℂ) * I) = 1 := by
    have hcast : (((L1.re / ρ : ℝ) : ℂ)) ^ 2 + ((S : ℝ) : ℂ) ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hCS
      push_cast at h
      rw [show (((L1.re / ρ : ℝ) : ℂ)) = ((L1.re : ℂ) / (ρ : ℂ)) by push_cast; ring]
      exact h
    linear_combination hcast + (-((S : ℂ) ^ 2)) * hI
  have hexp2 : Complex.exp ((2 * Real.arccos (L1.re / ρ) : ℝ) * I)
      = (((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I) ^ 2 := by
    rw [show ((2 * Real.arccos (L1.re / ρ) : ℝ) : ℂ) * I
        = ((Real.arccos (L1.re / ρ) : ℝ) : ℂ) * I
          + ((Real.arccos (L1.re / ρ) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_ofReal_mul_I, hθc, hθs]
    ring
  have hBne : (((L1.re / ρ : ℝ) : ℂ)) - ((S : ℝ) : ℂ) * I ≠ 0 := by
    intro h0
    have him0 : -S = 0 := by
      have h := congrArg Complex.im h0
      simpa [Complex.sub_im] using h
    linarith
  have hBne_cc : ((cc : ℂ)) - ((S : ℝ) : ℂ) * I ≠ 0 := by
    rw [hcc]; exact hBne
  have hL2ne : L2 ≠ 0 := by
    rw [hL2val]
    exact mul_ne_zero hρneC hBne_cc
  obtain ⟨A, hAdef⟩ : ∃ A : ℂ, A = ((L1.re / ρ : ℝ) : ℂ) + ((S : ℝ) : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℂ, B = ((L1.re / ρ : ℝ) : ℂ) - ((S : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hL1A : L1 = (ρ : ℂ) * A := by rw [hAdef]; exact hL1val
  have hL2B : L2 = (ρ : ℂ) * B := by
    rw [hBdef]
    have h := hL2val
    rw [hcc] at h
    exact h
  have hAB' : A * B = 1 := by rw [hAdef, hBdef]; exact hAB
  have hBne' : B ≠ 0 := by rw [hBdef]; exact hBne
  have hratio : L1 / L2 = A ^ 2 := by
    rw [hL1A, hL2B, mul_div_mul_left _ _ hρneC]
    rw [div_eq_iff hBne']
    linear_combination (-A) * hAB'
  rw [hC, hexp2, ← hAdef]
  exact hratio

/-! ## 11. The real root branch `μ(c) = (λ₃ (c + i√(1-c²))).re` -/

set_option maxHeartbeats 1600000 in
/-- **The real root branch.**  On an interval around `c₀` the branch `λ₃ (circ c)` is real,
differentiable, positive, `< 1/10`, and satisfies the real rotated cubic. -/
theorem exists_root_branch {a cm c0 : ℝ} (hcm : 0 < cm) (hcm1 : cm ≤ 1) (hc0 : 0 < c0) (hc0cm : c0 < cm)
    (F : ThreeModeFamily (e1F (a : ℂ)) (e2F (a : ℂ)) (e3F (a : ℂ)) (qF (a : ℂ)) (circ c0))
    {p q m : ℝ}
    (h1 : F.lam1 (circ c0) = (p : ℂ) + (q : ℂ) * I)
    (h2 : F.lam2 (circ c0) = (p : ℂ) - (q : ℂ) * I)
    (h3 : F.lam3 (circ c0) = (m : ℂ)) (hq : q ≠ 0) (hm0 : 0 < m) (hm1 : m < 1 / 10) :
    ∃ p' q' : ℝ, 0 < p' ∧ q' < cm ∧ p' < c0 ∧ c0 < q' ∧
      (∀ c ∈ Set.Ioo p' q', circ c ∈ ball (circ c0) F.r) ∧
      (∀ c ∈ Set.Ioo p' q', (F.lam3 (circ c)).im = 0) ∧
      (∀ c ∈ Set.Ioo p' q', DifferentiableAt ℝ (fun c => (F.lam3 (circ c)).re) c) ∧
      (∀ c ∈ Set.Ioo p' q', 0 < (F.lam3 (circ c)).re ∧ (F.lam3 (circ c)).re < 1 / 10) ∧
      (∀ c ∈ Set.Ioo p' q', (F.lam3 (circ c)).re ^ 3 - e1c (a ^ 2) c * (F.lam3 (circ c)).re ^ 2
        + e2c (a ^ 2) c * (F.lam3 (circ c)).re - e3c (a ^ 2) = 0) := by
  obtain ⟨r1, hr1, hr1le, hreal⟩ := exists_ball_lam3_real F h1 h2 h3 hq
  have hc01 : c0 < 1 := lt_of_lt_of_le hc0cm hcm1
  have hcirc_cont : ContinuousAt circ c0 := circ_continuousAt (by nlinarith)
  have hμ0 : (F.lam3 (circ c0)).re = m := by rw [h3]; simp
  have hμcont : ContinuousAt (fun c => (F.lam3 (circ c)).re) c0 :=
    Complex.continuous_re.continuousAt.comp ((continuousAt_lam3 F).comp hcirc_cont)
  have ev_mem : ∀ᶠ c in 𝓝 c0, circ c ∈ ball (circ c0) r1 :=
    hcirc_cont (isOpen_ball.mem_nhds (mem_ball_self hr1))
  have ev_range : ∀ᶠ c in 𝓝 c0, (F.lam3 (circ c)).re ∈ Set.Ioo (m / 2) ((m + 1 / 10) / 2) := by
    have hmem : (F.lam3 (circ c0)).re ∈ Set.Ioo (m / 2) ((m + 1 / 10) / 2) := by
      rw [hμ0]; constructor <;> linarith
    exact hμcont (isOpen_Ioo.mem_nhds hmem)
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1 (ev_mem.and ev_range)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1
    (isOpen_Ioo.mem_nhds (show c0 ∈ Set.Ioo (0 : ℝ) cm from ⟨hc0, hc0cm⟩))
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε₀ ε₁ := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεdef]; exact lt_min hε₀ hε₁
  have hε0 : ε ≤ ε₀ := by rw [hεdef]; exact min_le_left _ _
  have hε1 : ε ≤ ε₁ := by rw [hεdef]; exact min_le_right _ _
  have hdist : ∀ c ∈ Set.Ioo (c0 - ε / 2) (c0 + ε / 2), dist c c0 < ε := by
    intro c hc
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  have hmemIoo : ∀ c ∈ Set.Ioo (c0 - ε / 2) (c0 + ε / 2), c ∈ Set.Ioo (0 : ℝ) cm := by
    intro c hc
    exact hball₁ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε1))
  refine ⟨c0 - ε / 2, c0 + ε / 2, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hball₁ (c0 - ε / 2) (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact h.1
  · have h := hball₁ (c0 + ε / 2) (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact h.2
  · intro c hc
    exact ball_subset_ball hr1le ((hball₀ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε0))).1)
  · intro c hc
    have hmem := (hball₀ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε0))).1
    have hopen := hmemIoo c hc
    exact hreal (circ c) hmem (circ_norm (circ_sq_le_one hopen.1 (lt_of_lt_of_le hopen.2 hcm1)))
  · intro c hc
    have hmem := (hball₀ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε0))).1
    have hopen := hmemIoo c hc
    have hcircd : DifferentiableAt ℝ circ c :=
      circ_differentiableAt (by nlinarith [hopen.1, lt_of_lt_of_le hopen.2 hcm1])
    have hlamd : DifferentiableAt ℂ F.lam3 (circ c) :=
      F.lam3_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1le hmem))
    exact Complex.reCLM.differentiableAt.comp c ((hlamd.restrictScalars ℝ).comp c hcircd)
  · intro c hc
    have hrange := (hball₀ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε0))).2
    constructor <;> linarith [hrange.1, hrange.2]
  · intro c hc
    have hmem := (hball₀ c (mem_ball.mpr (lt_of_lt_of_le (hdist c hc) hε0))).1
    have hopen := hmemIoo c hc
    have hsq : c ^ 2 ≤ 1 := circ_sq_le_one hopen.1 (lt_of_lt_of_le hopen.2 hcm1)
    have hnorm : ‖circ c‖ = 1 := circ_norm hsq
    have him : (F.lam3 (circ c)).im = 0 :=
      hreal (circ c) hmem hnorm
    have hre_eq : F.lam3 (circ c) = (((F.lam3 (circ c)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hmemF : circ c ∈ ball (circ c0) F.r := ball_subset_ball hr1le hmem
    have hroot : cubic (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (e3F (a : ℂ) (circ c))
        (((F.lam3 (circ c)).re : ℝ) : ℂ) = 0 := by
      rw [← hre_eq]
      exact F.root3 (circ c) hmemF
    have step : cubic (e1F (a : ℂ) (circ c)) (e2F (a : ℂ) (circ c)) (e3F (a : ℂ) (circ c))
        (((F.lam3 (circ c)).re : ℝ) : ℂ)
        = ((((F.lam3 (circ c)).re ^ 3 - e1c (a ^ 2) c * (F.lam3 (circ c)).re ^ 2
            + e2c (a ^ 2) c * (F.lam3 (circ c)).re - e3c (a ^ 2)) : ℝ) : ℂ) := by
      unfold cubic
      rw [e1F_circ (a := a) (c := c) hsq, e2F_circ (a := a) (c := c) hsq,
        e3F_circ (a := a) (c := c)]
      push_cast
      ring
    rw [step] at hroot
    exact_mod_cast hroot

/-! ## 12. `cosTheta` at the pair data is `< 1` in absolute value -/

lemma cosTheta_sq_lt_one {x m u v c : ℝ} (hm : 0 < m) (hv : v ≠ 0)
    (h1 : 2 * u + m = e1c x c) (h3 : (u ^ 2 + v ^ 2) * m = e3c x) :
    ((e1c x c - m) / (2 * Real.sqrt (e3c x / m))) ^ 2 < 1 := by
  have he3 : 0 < e3c x := by
    rw [← h3]
    exact mul_pos (by nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv]) hm
  have hdiv : e3c x / m = u ^ 2 + v ^ 2 := by
    rw [← h3]; field_simp
  have hnum : e1c x c - m = 2 * u := by linarith
  rw [hnum, hdiv, div_pow]
  rw [div_lt_one (by positivity)]
  rw [mul_pow, mul_pow]
  have hsq : Real.sqrt (u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsq]
  nlinarith [sq_pos_of_ne_zero hv]

/-! ## 13. `TwoModeWindow a0 δ` -/

set_option maxHeartbeats 3200000 in
/-- **Paper 19, Theorem A: the two-mode window is unconditional.** -/
theorem twoModeWindow {a0 : ℝ} (h : IsACritical a0) : ∃ δ > 0, TwoModeWindow a0 δ := by
  classical
  obtain ⟨δ, hδ, hwin⟩ := TwoModeFacts.two_mode_window h
  refine ⟨min δ (1 / 1000), lt_min hδ (by norm_num), ?_⟩
  intro a ha1 ha2
  have hδ' : a0 - δ < a := by
    have := min_le_left δ (1 / 1000); linarith
  have ha0 : 0 < a := by
    have hb := (TwoModeFacts.a_box h).1
    have h2 : a0 - 1 / 1000 < a := by
      have := min_le_right δ (1 / 1000); linarith
    linarith
  have ha1' : a < 1 := lt_trans ha2 h.2.1
  have he3pos : 0 < e3c (a ^ 2) := by
    unfold e3c
    have h2 : (0 : ℝ) < 1 - a ^ 2 := by nlinarith
    exact mul_pos (by positivity) (pow_pos h2 3)
  obtain ⟨cmax, hcmax, hcm⟩ := hwin a hδ' ha2
  obtain ⟨cm, hcmdef⟩ : ∃ cm : ℝ, cm = min cmax 1 := ⟨_, rfl⟩
  have hcmpos : 0 < cm := by rw [hcmdef]; exact lt_min hcmax one_pos
  have hcmle : cm ≤ 1 := by rw [hcmdef]; exact min_le_right _ _
  have hcmle' : cm ≤ cmax := by rw [hcmdef]; exact min_le_left _ _
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = cm / 2 := ⟨_, rfl⟩
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  have hc0lt : c0 < cm := by rw [hc0def]; linarith
  have hwin' : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < ζ.re → ζ.re < cm → 0 < ζ.im →
      Rres (a : ℂ) ζ ζ⁻¹ ≠ 0 ∧
      ∃ m u v : ℝ, 0 < m ∧ m < 1 / 10 ∧ 0 < v ∧ 1 / 100 < u ^ 2 + v ^ 2 ∧
        2 * u + m = e1c (a ^ 2) ζ.re ∧ u ^ 2 + v ^ 2 + 2 * u * m = e2c (a ^ 2) ζ.re ∧
        (u ^ 2 + v ^ 2) * m = e3c (a ^ 2) := by
    intro ζ h1 h2 h3 h4
    exact hcm ζ h1 h2 (lt_of_lt_of_le h3 hcmle') h4
  have D0 : CircleData a c0 := circleData_of_forall hcmle hwin' hc0pos hc0lt
  obtain ⟨F0, hF01, hF02, hF03⟩ := exists_family D0
  obtain ⟨p', q', hp'pos, hq'cm, hp'c0, hc0q', hμball, hμim, hμd, hμrange, hμroot⟩ :=
    exists_root_branch hcmpos hcmle hc0pos hc0lt F0 hF01 hF02 hF03 D0.v_pos.ne' D0.m_pos D0.m_lt
  have hpq' : p' < q' := lt_trans hp'c0 hc0q'
  obtain ⟨cstar, hcs_mem, hcs_deriv⟩ :=
    exists_deriv_cosTheta_ne_zero (x := a ^ 2) (by positivity) (by nlinarith) hpq'
      hμd (fun c hc => (hμrange c hc).1) hμroot
  have hcs_pos : 0 < cstar := lt_trans hp'pos hcs_mem.1
  have hcs_cm : cstar < cm := lt_trans hcs_mem.2 hq'cm
  have hcs_lt1 : cstar < 1 := lt_of_lt_of_le hcs_cm hcmle
  have hcs_sq : cstar ^ 2 ≤ 1 := circ_sq_le_one hcs_pos hcs_lt1
  have D1 : CircleData a cstar := circleData_of_forall hcmle hwin' hcs_pos hcs_cm
  obtain ⟨F1, hF11, hF12, hF13⟩ := exists_family D1
  -- the two real roots at `c*` coincide
  have hμ_eq : (F0.lam3 (circ cstar)).re = D1.m := by
    have hmem0 : circ cstar ∈ ball (circ c0) F0.r := hμball cstar hcs_mem
    have him0 : (F0.lam3 (circ cstar)).im = 0 := hμim cstar hcs_mem
    have hre0 : F0.lam3 (circ cstar) = (((F0.lam3 (circ cstar)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him0]
    have hroot0 : cubic (e1F (a : ℂ) (circ cstar)) (e2F (a : ℂ) (circ cstar))
        (e3F (a : ℂ) (circ cstar)) (((F0.lam3 (circ cstar)).re : ℝ) : ℂ) = 0 := by
      rw [← hre0]; exact F0.root3 (circ cstar) hmem0
    have hcoef1 : e1F (a : ℂ) (circ cstar) = ((e1c (a ^ 2) cstar : ℝ) : ℂ) := e1F_circ hcs_sq
    have hcoef2 : e2F (a : ℂ) (circ cstar) = ((e2c (a ^ 2) cstar : ℝ) : ℂ) := e2F_circ hcs_sq
    have hcoef3 : e3F (a : ℂ) (circ cstar) = ((e3c (a ^ 2) : ℝ) : ℂ) := e3F_circ
    have hcp := cubic_of_pair D1.vieta1 D1.vieta2 D1.vieta3
    have hrootm : cubic (e1F (a : ℂ) (circ cstar)) (e2F (a : ℂ) (circ cstar))
        (e3F (a : ℂ) (circ cstar)) ((D1.m : ℝ) : ℂ) = 0 := by
      rw [hcoef1, hcoef2, hcoef3]; exact hcp.2.2
    have hrootp : cubic (e1F (a : ℂ) (circ cstar)) (e2F (a : ℂ) (circ cstar))
        (e3F (a : ℂ) (circ cstar)) ((D1.u : ℂ) + (D1.v : ℂ) * I) = 0 := by
      rw [hcoef1, hcoef2, hcoef3]; exact hcp.1
    have hrootq : cubic (e1F (a : ℂ) (circ cstar)) (e2F (a : ℂ) (circ cstar))
        (e3F (a : ℂ) (circ cstar)) ((D1.u : ℂ) - (D1.v : ℂ) * I) = 0 := by
      rw [hcoef1, hcoef2, hcoef3]; exact hcp.2.1
    exact real_root_unique hroot0 hrootm hrootp hrootq D1.v_pos.ne'
  have hlt : (cosTheta (a ^ 2) (fun c => (F0.lam3 (circ c)).re) cstar) ^ 2 < 1 := by
    have hcos : cosTheta (a ^ 2) (fun c => (F0.lam3 (circ c)).re) cstar
        = (e1c (a ^ 2) cstar - D1.m) / (2 * Real.sqrt (e3c (a ^ 2) / D1.m)) := by
      unfold cosTheta
      simp only [hμ_eq]
    rw [hcos]
    exact cosTheta_sq_lt_one (x := a ^ 2) (c := cstar) D1.m_pos D1.v_pos.ne' D1.vieta1 D1.vieta3
  have hμd_at : DifferentiableAt ℝ (fun c => (F0.lam3 (circ c)).re) cstar := hμd cstar hcs_mem
  have hCd : DifferentiableAt ℝ (cosTheta (a ^ 2) (fun c => (F0.lam3 (circ c)).re)) cstar := by
    unfold cosTheta
    have h1 : DifferentiableAt ℝ (fun c => e1c (a ^ 2) c - (F0.lam3 (circ c)).re) cstar := by
      have h2 : DifferentiableAt ℝ (fun c : ℝ => e1c (a ^ 2) c) cstar := by
        unfold e1c; fun_prop
      exact h2.sub hμd_at
    have hpos : 0 < e3c (a ^ 2) / (F0.lam3 (circ cstar)).re := by
      rw [hμ_eq]
      exact div_pos he3pos D1.m_pos
    have hμpos_star : 0 < (F0.lam3 (circ cstar)).re := (hμrange cstar hcs_mem).1
    have hden : DifferentiableAt ℝ
        (fun c => 2 * Real.sqrt (e3c (a ^ 2) / (F0.lam3 (circ c)).re)) cstar := by
      have hdiv : DifferentiableAt ℝ (fun c => e3c (a ^ 2) / (F0.lam3 (circ c)).re) cstar :=
        (differentiableAt_const _).div hμd_at (ne_of_gt hμpos_star)
      exact (hdiv.sqrt (ne_of_gt hpos)).const_mul 2
    exact h1.div hden (ne_of_gt (by positivity))
  obtain ⟨θ₀, hθ₀ne, hθ₀⟩ := deriv_arccos_ne_zero hCd.hasDerivAt hcs_deriv hlt
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ, φ = Real.arccos cstar := ⟨_, rfl⟩
  have hcosφ : Real.cos φ = cstar := by
    rw [hφdef]
    exact Real.cos_arccos (by nlinarith) (le_of_lt hcs_lt1)
  have hsinφ : Real.sin φ = Real.sqrt (1 - cstar ^ 2) := by
    rw [hφdef, Real.sin_arccos]
  have hsinφpos : 0 < Real.sin φ := by
    rw [hsinφ]; exact Real.sqrt_pos.2 (by nlinarith)
  have hexpφ : Complex.exp ((φ : ℂ) * I) = circ cstar := by
    rw [Complex.exp_ofReal_mul_I, hcosφ, hsinφ]
    rfl
  have hθ : HasDerivAt (fun t : ℝ => Real.arccos (cosTheta (a ^ 2)
      (fun c => (F0.lam3 (circ c)).re) (Real.cos t))) (θ₀ * (-Real.sin φ)) φ := by
    have hcomp : HasDerivAt
        ((fun t => Real.arccos (cosTheta (a ^ 2) (fun c => (F0.lam3 (circ c)).re) t))
          ∘ Real.cos) (θ₀ * (-Real.sin φ)) φ := by
      refine HasDerivAt.comp φ ?_ (Real.hasDerivAt_cos φ)
      rw [hcosφ]; exact hθ₀
    simpa [Function.comp_def] using hcomp
  have hθne : θ₀ * (-Real.sin φ) ≠ 0 :=
    mul_ne_zero hθ₀ne (neg_ne_zero.2 hsinφpos.ne')
  obtain ⟨ra, hra, hrale, hreala⟩ :=
    exists_ball_lam3_real (a := a) F1 hF11 hF12 hF13 D1.v_pos.ne'
  obtain ⟨rb, hrb, hrble, hconjb⟩ :=
    exists_ball_lam2_conj (a := a) F1 hF11 hF12 hF13 D1.v_pos.ne'
  -- the eventual identification `λ₁/λ₂ = exp (2 i θ)`
  have hcirc_event : ∀ᶠ t : ℝ in 𝓝 φ,
      (fun z => F1.lam1 z / F1.lam2 z) (Complex.exp ((t : ℂ) * I))
        = Complex.exp ((2 * Real.arccos (cosTheta (a ^ 2)
            (fun c => (F0.lam3 (circ c)).re) (Real.cos t)) : ℝ) * I) := by
    have hcont_exp : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) φ := by
      have hc : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * I)) := by fun_prop
      exact hc.continuousAt
    have him_val : (F1.lam1 (circ cstar)).im = D1.v := by rw [hF11]; simp
    have ev1 : ∀ᶠ t : ℝ in 𝓝 φ, Complex.exp ((t : ℂ) * I) ∈ ball (circ cstar) F1.r := by
      refine hcont_exp (isOpen_ball.mem_nhds ?_)
      simpa only [hexpφ] using mem_ball_self F1.r_pos
    have ev2 : ∀ᶠ t : ℝ in 𝓝 φ, Complex.exp ((t : ℂ) * I) ∈ ball (circ cstar) ra := by
      refine hcont_exp (isOpen_ball.mem_nhds ?_)
      simpa only [hexpφ] using mem_ball_self hra
    have ev3 : ∀ᶠ t : ℝ in 𝓝 φ, Complex.exp ((t : ℂ) * I) ∈ ball (circ cstar) rb := by
      refine hcont_exp (isOpen_ball.mem_nhds ?_)
      simpa only [hexpφ] using mem_ball_self hrb
    have ev4 : ∀ᶠ t : ℝ in 𝓝 φ, Complex.exp ((t : ℂ) * I) ∈ ball (circ c0) F0.r := by
      refine hcont_exp (isOpen_ball.mem_nhds ?_)
      simpa only [hexpφ] using hμball cstar hcs_mem
    have ev5 : ∀ᶠ t : ℝ in 𝓝 φ, 0 < (F1.lam1 (Complex.exp ((t : ℂ) * I))).im := by
      have hf : ContinuousAt F1.lam1 (Complex.exp ((φ : ℂ) * I)) := by
        rw [hexpφ]; exact continuousAt_lam1 F1
      have hcont : ContinuousAt (fun t : ℝ => F1.lam1 (Complex.exp ((t : ℂ) * I))) φ :=
        hf.comp (f := fun t : ℝ => Complex.exp ((t : ℂ) * I)) hcont_exp
      have hcont2 : ContinuousAt (fun t : ℝ => (F1.lam1 (Complex.exp ((t : ℂ) * I))).im) φ :=
        Complex.continuous_im.continuousAt.comp hcont
      refine continuousAt_const.eventually_lt hcont2 ?_
      rw [hexpφ, him_val]; exact D1.v_pos
    have ev6 : ∀ᶠ t : ℝ in 𝓝 φ, Real.cos t ∈ Set.Ioo p' q' := by
      have hcont : ContinuousAt Real.cos φ := Real.continuous_cos.continuousAt
      refine hcont (isOpen_Ioo.mem_nhds ?_)
      show Real.cos φ ∈ Set.Ioo p' q'
      rw [hcosφ]; exact hcs_mem
    have ev7 : ∀ᶠ t : ℝ in 𝓝 φ, 0 < Real.sin t := by
      have hcont : ContinuousAt Real.sin φ := Real.continuous_sin.continuousAt
      exact continuousAt_const.eventually_lt hcont hsinφpos
    filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with t hz1 hza hzb hz0 himt hcost hsint
    set z : ℂ := Complex.exp ((t : ℂ) * I) with hzdef
    have hnorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hzre : z.re = Real.cos t := by simp [hzdef]
    have hcirc_cos : circ (Real.cos t) = z := by
      rw [hzdef, Complex.exp_ofReal_mul_I]
      apply Complex.ext
      · simp [circ]
      · simp only [circ_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im]
        simp only [mul_one, mul_zero, add_zero, zero_add]
        rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by nlinarith [Real.sin_sq_add_cos_sq t],
          Real.sqrt_sq_eq_abs, abs_of_pos hsint]
    have hv := cubic_vieta (F1.root1 z hz1) (F1.root2 z hz1) (F1.root3 z hz1)
      (F1.ne12 z hz1) (F1.ne13 z hz1) (F1.ne23 z hz1)
    have hreal3 : (F1.lam3 z).im = 0 := hreala z hza hnorm
    have hconjL : F1.lam2 z = (starRingEnd ℂ) (F1.lam1 z) := hconjb z hzb hnorm
    have hL3eq : F1.lam3 z = (((F1.lam3 z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hreal3]
    have him0 : (F0.lam3 z).im = 0 := by
      rw [← hcirc_cos]
      exact hμim (Real.cos t) hcost
    have hre0 : F0.lam3 z = (((F0.lam3 z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him0]
    have hcos_sq : Real.cos t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hcoef1 : e1F (a : ℂ) z = ((e1c (a ^ 2) (Real.cos t) : ℝ) : ℂ) := by
      rw [← hcirc_cos]; exact e1F_circ hcos_sq
    have hcoef2 : e2F (a : ℂ) z = ((e2c (a ^ 2) (Real.cos t) : ℝ) : ℂ) := by
      rw [← hcirc_cos]; exact e2F_circ hcos_sq
    have hcoef3 : e3F (a : ℂ) z = ((e3c (a ^ 2) : ℝ) : ℂ) := e3F_circ (a := a) (c := Real.cos t)
    have hroot0 : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
        (((F0.lam3 z).re : ℝ) : ℂ) = 0 := by
      rw [← hre0]; exact F0.root3 z hz0
    have hroot3 : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
        (((F1.lam3 z).re : ℝ) : ℂ) = 0 := by
      rw [← hL3eq]; exact F1.root3 z hz1
    have hrootp : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
        ((((F1.lam1 z).re : ℂ)) + (((F1.lam1 z).im : ℂ)) * I) = 0 := by
      have h : ((((F1.lam1 z).re : ℂ)) + (((F1.lam1 z).im : ℂ)) * I) = F1.lam1 z := by
        apply Complex.ext <;> simp
      rw [h]; exact F1.root1 z hz1
    have hrootq : cubic (e1F (a : ℂ) z) (e2F (a : ℂ) z) (e3F (a : ℂ) z)
        ((((F1.lam1 z).re : ℂ)) - (((F1.lam1 z).im : ℂ)) * I) = 0 := by
      have h : ((((F1.lam1 z).re : ℂ)) - (((F1.lam1 z).im : ℂ)) * I) = F1.lam2 z := by
        rw [hconjL]
        apply Complex.ext <;> simp
      rw [h]; exact F1.root2 z hz1
    have hqne : ((F1.lam1 z).im : ℝ) ≠ 0 := by
      intro hq0
      linarith [himt]
    have hmeq : (F0.lam3 z).re = (F1.lam3 z).re :=
      real_root_unique hroot0 hroot3 hrootp hrootq hqne
    have hs1 : F1.lam1 z + F1.lam2 z + F1.lam3 z = ((e1c (a ^ 2) (Real.cos t) : ℝ) : ℂ) :=
      hv.1.symm.trans hcoef1
    have hs3 : F1.lam1 z * F1.lam2 z * F1.lam3 z = ((e3c (a ^ 2) : ℝ) : ℂ) :=
      hv.2.2.symm.trans hcoef3
    have hL3' : F1.lam3 z = (((fun c => (F0.lam3 (circ c)).re) (Real.cos t) : ℝ) : ℂ) := by
      have hval : (fun c => (F0.lam3 (circ c)).re) (Real.cos t) = (F1.lam3 z).re := by
        show (F0.lam3 (circ (Real.cos t))).re = (F1.lam3 z).re
        rw [hcirc_cos, hmeq]
      rw [hval]
      exact hL3eq
    have hμpos_t : 0 < (fun c => (F0.lam3 (circ c)).re) (Real.cos t) := (hμrange _ hcost).1
    have hratio := ratio_eq_exp (x := a ^ 2) (c := Real.cos t)
      (μ := fun c => (F0.lam3 (circ c)).re) hs1 hs3 hconjL hL3' himt he3pos hμpos_t
    simpa [hzdef] using hratio
  have hdiff_ratio : DifferentiableAt ℂ (fun z => F1.lam1 z / F1.lam2 z)
      (Complex.exp ((φ : ℂ) * I)) := by
    rw [hexpφ]
    exact (F1.lam1_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self F1.r_pos))).div
      (F1.lam2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self F1.r_pos)))
      (F1.lam2_ne (circ cstar) (mem_ball_self F1.r_pos))
  obtain ⟨hderiv_ne, hnorm_one⟩ :=
    deriv_ratio_circle_ne (h := fun z => F1.lam1 z / F1.lam2 z) (θ := fun t =>
      Real.arccos (cosTheta (a ^ 2) (fun c => (F0.lam3 (circ c)).re) (Real.cos t)))
      (θ' := θ₀ * (-Real.sin φ)) hdiff_ratio hθ hθne hcirc_event
  have hnorm_h : ‖(fun z => F1.lam1 z / F1.lam2 z) (circ cstar)‖ = 1 := by
    have hnorm : ‖circ cstar‖ = 1 := circ_norm hcs_sq
    have hc := hconjb (circ cstar) (mem_ball_self hrb) hnorm
    have hL1ne : F1.lam1 (circ cstar) ≠ 0 := F1.lam1_ne _ (mem_ball_self F1.r_pos)
    show ‖F1.lam1 (circ cstar) / F1.lam2 (circ cstar)‖ = 1
    rw [hc, norm_div, norm_conj_eq, div_self (norm_ne_zero_iff.2 hL1ne)]
  have hdiff_h : DifferentiableOn ℂ (fun z => F1.lam1 z / F1.lam2 z) (ball (circ cstar) F1.r) :=
    F1.lam1_diff.div F1.lam2_diff F1.lam2_ne
  have h0_h : (fun z => F1.lam1 z / F1.lam2 z) (circ cstar) ≠ 0 :=
    div_ne_zero (F1.lam1_ne _ (mem_ball_self F1.r_pos)) (F1.lam2_ne _ (mem_ball_self F1.r_pos))
  obtain ⟨rl, hrl, L, hLdiff, hLexp, hLre, hLderiv⟩ :=
    exists_log_branch (h := fun z => F1.lam1 z / F1.lam2 z) (zs := circ cstar)
      (U := ball (circ cstar) F1.r) isOpen_ball (mem_ball_self F1.r_pos) hdiff_h h0_h
  have h0_k : F1.c1 (circ cstar) / F1.c2 (circ cstar) ≠ 0 :=
    div_ne_zero (F1.c1_ne _ (mem_ball_self F1.r_pos)) (F1.c2_ne _ (mem_ball_self F1.r_pos))
  obtain ⟨rk, hrk, K, hKdiff, hKexp, hKre, hKderiv⟩ :=
    exists_log_branch (h := fun z => F1.c1 z / F1.c2 z) (zs := circ cstar)
      (U := ball (circ cstar) F1.r) isOpen_ball (mem_ball_self F1.r_pos)
      (F1.c1_diff.div F1.c2_diff F1.c2_ne) h0_k
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min (min F1.r rl) (min rk 1) := ⟨_, rfl⟩
  have hr'pos : 0 < r' := by
    rw [hr']
    exact lt_min (lt_min F1.r_pos hrl) (lt_min hrk one_pos)
  have hr'F : r' ≤ F1.r := by
    rw [hr']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr'l : r' ≤ rl := by
    rw [hr']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hr'k : r' ≤ rk := by rw [hr']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr'1 : r' ≤ 1 := by rw [hr']; exact (min_le_right _ _).trans (min_le_right _ _)
  let F1' := restrictFamily F1 r' hr'pos hr'F
  have hF1'r : F1'.r = r' := rfl
  have hcs_pos' : 0 < (circ cstar).re := by simpa using hcs_pos
  refine ⟨circ cstar, ?_⟩
  refine twoModeData_of_family (F := F1') hcs_pos'
    (Q := fun n z => Qleft (a : ℂ) z (n + 1)) (P := fun n z => z ^ (n + 1)) ?_ ?_
    (l := L) (k := K) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n z hz
    have h1 : ‖z - circ cstar‖ < r' := by
      have h2 : ‖z - circ cstar‖ < F1'.r := by simpa [dist_eq_norm] using hz
      rwa [hF1'r] at h2
    have hzn : ‖circ cstar‖ = 1 := circ_norm hcs_sq
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [hzero, zero_sub, norm_neg, hzn] at h1
      linarith
    exact pow_ne_zero _ hz0
  · intro n z hz
    show Qleft (a : ℂ) z (n + 1) = z ^ (n + 1) * qrot (a : ℂ) z n
    have h1 : ‖z - circ cstar‖ < r' := by
      have h2 : ‖z - circ cstar‖ < F1'.r := by simpa [dist_eq_norm] using hz
      rwa [hF1'r] at h2
    have hzn : ‖circ cstar‖ = 1 := circ_norm hcs_sq
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, hzn] at h1
      linarith
    have hzp : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz0
    rw [show qrot (a : ℂ) z n = Qleft (a : ℂ) z (n + 1) / z ^ (n + 1) from rfl]
    field_simp
  · exact hLdiff.mono (ball_subset_ball hr'l)
  · exact hKdiff.mono (ball_subset_ball hr'k)
  · intro z hz
    exact hLexp z (ball_subset_ball hr'l hz)
  · intro z hz
    exact hKexp z (ball_subset_ball hr'k hz)
  · rw [hLre, hnorm_h, Real.log_one]
  · have hnum : deriv (fun z => F1.lam1 z / F1.lam2 z) (circ cstar) ≠ 0 := by
      simpa only [hexpφ] using hderiv_ne
    rw [hLderiv.deriv]
    exact div_ne_zero hnum h0_h

end TwoModeWindowAux

/-- **Paper 19, Theorem A (unconditional form of the two-mode window).**
The hypothesis `TwoModeWindow a0 δ` of `LeeYangFixedEndLimitAssembly.lean` is a theorem. -/
theorem twoModeWindow {a0 : ℝ} (h : IsACritical a0) : ∃ δ > 0, TwoModeWindow a0 δ :=
  TwoModeWindowAux.twoModeWindow h

end FixedEndCylinder
end SteinGate
