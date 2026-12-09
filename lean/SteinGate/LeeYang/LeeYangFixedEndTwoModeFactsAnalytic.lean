/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Two-mode window, items (f) and (g): the angle, `ℓ'(ζ*) ≠ 0`, and local logarithm branches

* **(g)** `exists_log_branch`: a holomorphic `h` with `h zs ≠ 0` has, on a small ball around `zs`,
  a holomorphic logarithm `L` (`exp (L z) = h z`), `Re L zs = log ‖h zs‖` (so `Re L zs = 0` when
  `‖h zs‖ = 1`) and `L' zs = h'(zs)/h(zs)`.  Apply it to `h = λ1/λ2` (giving `ℓ`) and to
  `h = c1/c2` (giving `k`); only `exp (nℓ + k)` enters `TwoModeWitness`.
* **(f)** `exists_deriv_cosTheta_ne_zero`: if the real simple root `μ(c)` of the rotated cubic is
  differentiable on an interval and the pair `ρ e^{±iθ}` (`ρ² = e3/μ`, `cos θ = (e1-μ)/(2ρ)`),
  then `cos θ` has nonzero derivative at some point of every subinterval (from `theta_not_constant`);
  `deriv_arccos_ne_zero` converts this to `θ' ≠ 0` when `|cos θ| < 1`.  The identity theorem is not
  needed: if `(cos θ)' ≡ 0` on an interval then `cos θ` is constant there, which `theta_not_constant`
  forbids.
* `deriv_ratio_circle`: if `h(e^{iφ}) = e^{2iθ(φ)}` near `φ*` and `θ'(φ*) ≠ 0`, then
  `h'(ζ*)/h(ζ*) = 2θ'(φ*)/ζ*` with `ζ* = e^{iφ*}`, in particular `ℓ'(ζ*) ≠ 0` and
  `‖h ζ*‖ = 1`.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndLimitAlgebra

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFacts

open Complex Filter Topology Metric

/-! ### (g) local logarithm branches -/

theorem exists_log_branch {h : ℂ → ℂ} {zs : ℂ} {U : Set ℂ} (hU : IsOpen U) (hzs : zs ∈ U)
    (hd : DifferentiableOn ℂ h U) (h0 : h zs ≠ 0) :
    ∃ r > 0, ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball zs r) ∧
      (∀ z ∈ ball zs r, Complex.exp (L z) = h z) ∧ (L zs).re = Real.log ‖h zs‖ ∧
      HasDerivAt L (deriv h zs / h zs) zs := by
  set α : ℝ := Complex.arg (h zs) with hα
  set g : ℂ → ℂ := fun z => h z * Complex.exp (-(α * I)) with hg
  have hnorm : ‖h zs‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hgzs : g zs = ((‖h zs‖ : ℝ) : ℂ) := by
    simp only [hg]
    have := Complex.norm_mul_exp_arg_mul_I (h zs)
    rw [← hα] at this
    nth_rewrite 1 [← this]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  have hslit : g zs ∈ Complex.slitPlane := by
    rw [hgzs]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 h0)
  have hdiffAt : ∀ z ∈ U, DifferentiableAt ℂ h z := fun z hz =>
    (hd z hz).differentiableAt (hU.mem_nhds hz)
  have hgd : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz =>
    (hdiffAt z hz).mul_const _
  have hcont : ContinuousAt g zs := (hgd zs hzs).continuousAt
  have hev : ∀ᶠ z in 𝓝 zs, z ∈ U ∧ g z ∈ Complex.slitPlane :=
    (Filter.eventually_of_mem (hU.mem_nhds hzs) (fun z hz => hz)).and (hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hslit))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun z => Complex.log (g z) + α * I, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzU, hzs'⟩ := hball z hz
    exact ((hgd z hzU).clog hzs').add_const _ |>.differentiableWithinAt
  · intro z hz
    obtain ⟨hzU, hzs'⟩ := hball z hz
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hzs')]
    simp only [hg]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  · show (Complex.log (g zs) + (α : ℂ) * I).re = Real.log ‖h zs‖
    rw [hgzs]
    simp [← Complex.ofReal_log (norm_nonneg _)]
  · have h1 : HasDerivAt g (deriv h zs * Complex.exp (-(α * I))) zs :=
      (hdiffAt zs hzs).hasDerivAt.mul_const _
    have h2 := (h1.clog hslit).add_const (α * I)
    refine h2.congr_deriv ?_
    simp only [hg]
    have : Complex.exp (-(α * I)) ≠ 0 := Complex.exp_ne_zero _
    field_simp

/-! ### `ℓ'` on the unit circle -/

theorem deriv_ratio_circle {h : ℂ → ℂ} {θ : ℝ → ℝ} {θ' φ : ℝ}
    (hh : DifferentiableAt ℂ h (Complex.exp (φ * I)))
    (hθ : HasDerivAt θ θ' φ)
    (hcirc : ∀ᶠ t : ℝ in 𝓝 φ, h (Complex.exp ((t : ℂ) * I)) = Complex.exp ((2 * θ t : ℝ) * I)) :
    deriv h (Complex.exp (φ * I)) * (I * Complex.exp (φ * I)) =
      h (Complex.exp (φ * I)) * (2 * θ' * I) := by
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (I * Complex.exp (φ * I)) φ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const I
    have := h1.cexp
    simpa [mul_comm] using this
  have hL : HasDerivAt (fun t : ℝ => h (Complex.exp (t * I)))
      ((I * Complex.exp (φ * I)) • deriv h (Complex.exp (φ * I))) φ := by
    exact HasDerivAt.scomp φ (hh.hasDerivAt) hexp
  have hR : HasDerivAt (fun t : ℝ => Complex.exp ((2 * θ t : ℝ) * I))
      (Complex.exp ((2 * θ φ : ℝ) * I) * (2 * θ' * I)) φ := by
    have h1 : HasDerivAt (fun t : ℝ => ((2 * θ t : ℝ) : ℂ) * I) (2 * θ' * I) φ := by
      have := ((hθ.const_mul 2).ofReal_comp).mul_const I
      simpa using this
    exact h1.cexp
  have hR' : HasDerivAt (fun t : ℝ => h (Complex.exp (t * I)))
      (Complex.exp ((2 * θ φ : ℝ) * I) * (2 * θ' * I)) φ :=
    hR.congr_of_eventuallyEq (hcirc.mono fun t ht => ht)
  have := hL.unique hR'
  have hφ : h (Complex.exp (φ * I)) = Complex.exp ((2 * θ φ : ℝ) * I) := hcirc.self_of_nhds
  rw [hφ]
  simp only [smul_eq_mul] at this
  linear_combination this

/-- Consequence: `ℓ'(ζ*) = h'/h ≠ 0`. -/
theorem deriv_ratio_circle_ne {h : ℂ → ℂ} {θ : ℝ → ℝ} {θ' φ : ℝ}
    (hh : DifferentiableAt ℂ h (Complex.exp (φ * I)))
    (hθ : HasDerivAt θ θ' φ) (hθ' : θ' ≠ 0)
    (hcirc : ∀ᶠ t : ℝ in 𝓝 φ, h (Complex.exp ((t : ℂ) * I)) = Complex.exp ((2 * θ t : ℝ) * I)) :
    deriv h (Complex.exp (φ * I)) ≠ 0 ∧ ‖h (Complex.exp (φ * I))‖ = 1 := by
  have hφ : h (Complex.exp (φ * I)) = Complex.exp ((2 * θ φ : ℝ) * I) := hcirc.self_of_nhds
  have key := deriv_ratio_circle hh hθ hcirc
  refine ⟨?_, by rw [hφ]; exact Complex.norm_exp_ofReal_mul_I _⟩
  intro h0
  rw [h0, zero_mul, hφ] at key
  have : Complex.exp ((2 * θ φ : ℝ) * I) * (2 * θ' * I) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hθ')) Complex.I_ne_zero)
  exact this key.symm

/-! ### (f) the angle of the pair is not constant -/

/-- `cos θ` of the pair attached to the real root `μ`: `ρ = √(e3/μ)`, `cos θ = (e1 - μ)/(2ρ)`. -/
noncomputable def cosTheta (x : ℝ) (μ : ℝ → ℝ) (c : ℝ) : ℝ :=
  (e1c x c - μ c) / (2 * Real.sqrt (e3c x / μ c))

theorem exists_deriv_cosTheta_ne_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {p q : ℝ} (hpq : p < q)
    {μ : ℝ → ℝ} (hμd : ∀ c ∈ Set.Ioo p q, DifferentiableAt ℝ μ c)
    (hμpos : ∀ c ∈ Set.Ioo p q, 0 < μ c)
    (hμroot : ∀ c ∈ Set.Ioo p q, μ c ^ 3 - e1c x c * μ c ^ 2 + e2c x c * μ c - e3c x = 0) :
    ∃ c ∈ Set.Ioo p q, deriv (cosTheta x μ) c ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have he3 : 0 < e3c x := by unfold e3c; have : 0 < 1 - x := by linarith
                             positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ∀ c, ρ c = Real.sqrt (e3c x / μ c) := ⟨_, fun _ => rfl⟩
  have hρfun : ρ = fun c => Real.sqrt (e3c x / μ c) := funext hρ
  have hρpos : ∀ c ∈ Set.Ioo p q, 0 < ρ c := fun c hc => by
    rw [hρ]; exact Real.sqrt_pos.2 (div_pos he3 (hμpos c hc))
  have hρsq : ∀ c ∈ Set.Ioo p q, ρ c ^ 2 * μ c = e3c x := by
    intro c hc
    rw [hρ, Real.sq_sqrt (div_pos he3 (hμpos c hc)).le]
    field_simp [(hμpos c hc).ne']
  have hsd : ∀ c ∈ Set.Ioo p q, DifferentiableAt ℝ (fun c => Real.sqrt (e3c x / μ c)) c := by
    intro c hc
    have : DifferentiableAt ℝ (fun c => e3c x / μ c) c :=
      (differentiableAt_const _).div (hμd c hc) (hμpos c hc).ne'
    exact this.sqrt (div_pos he3 (hμpos c hc)).ne'
  have hρd : ∀ c ∈ Set.Ioo p q, DifferentiableAt ℝ ρ c := by
    intro c hc; rw [hρfun]; exact hsd c hc
  have hCd : ∀ c ∈ Set.Ioo p q, DifferentiableAt ℝ (cosTheta x μ) c := by
    intro c hc
    unfold cosTheta
    have h1 : DifferentiableAt ℝ (fun c => e1c x c - μ c) c := by
      unfold e1c
      exact ((by fun_prop : DifferentiableAt ℝ (fun c => x ^ 2 + x + 2 * c) c)).sub (hμd c hc)
    have hp := hρpos c hc
    rw [hρ] at hp
    exact h1.div ((hsd c hc).const_mul 2) (by positivity)
  -- cosTheta is constant on (p,q)
  have hconst : ∀ c ∈ Set.Ioo p q, cosTheta x μ c = cosTheta x μ ((p + q) / 2) := by
    have hmid : (p + q) / 2 ∈ Set.Ioo p q := ⟨by linarith, by linarith⟩
    intro c hc
    apply (convex_Ioo p q).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hCd y hy).differentiableWithinAt) _ hc hmid
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_Ioo hy]
    have := (hCd y hy).hasDerivAt
    rw [hcon y hy] at this
    rw [this.hasFDerivAt.fderiv]
    ext
    simp
  set C := cosTheta x μ ((p + q) / 2) with hC
  have hrel : ∀ c ∈ Set.Ioo p q, x ^ 2 + x + 2 * c - μ c = C * (2 * ρ c) := by
    intro c hc
    have h1 := hconst c hc
    unfold cosTheta at h1
    have hp := hρpos c hc
    rw [hρ] at hp ⊢
    have hr' : 2 * Real.sqrt (e3c x / μ c) ≠ 0 := by positivity
    rw [div_eq_iff hr'] at h1
    unfold e1c at h1
    exact h1
  refine theta_not_constant (x ^ 2 + x) (1 - x ^ 2) (2 * x * (1 - x)) C (e3c x) p q hpq ρ hρd hρpos
    ?_ ?_
  · intro c hc
    have hs := hρsq c hc
    have h1' := hrel c hc
    linear_combination ρ c ^ 2 * h1' + hs
  · intro c hc
    have hs := hρsq c hc
    have h1' := hrel c hc
    have hroot := hμroot c hc
    unfold e1c e2c at hroot
    have hm := (hμpos c hc).ne'
    have he2 : 1 - x ^ 2 + 2 * x * (1 - x) * c = ρ c ^ 2 + 2 * C * ρ c * μ c := by
      apply mul_left_cancel₀ hm
      linear_combination hroot + μ c ^ 2 * h1' - hs
    linear_combination ρ c * he2 + 2 * C * hs

/-- `θ = arccos (cos θ)` has nonzero derivative where `cos θ` does and `(cos θ)² < 1`. -/
theorem deriv_arccos_ne_zero {C : ℝ → ℝ} {c C' : ℝ} (hC : HasDerivAt C C' c) (hC' : C' ≠ 0)
    (hlt : C c ^ 2 < 1) :
    ∃ θ' : ℝ, θ' ≠ 0 ∧ HasDerivAt (fun t => Real.arccos (C t)) θ' c := by
  have h1 : C c ≠ -1 := by intro h; rw [h] at hlt; norm_num at hlt
  have h2 : C c ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
  have h := (Real.hasDerivAt_arccos h1 h2).comp c hC
  refine ⟨_, ?_, h⟩
  have hpos : 0 < Real.sqrt (1 - C c ^ 2) := Real.sqrt_pos.2 (by linarith)
  have : (-(1 / Real.sqrt (1 - C c ^ 2))) * C' ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (by positivity)) hC'
  exact this

end TwoModeFacts
end FixedEndCylinder
end SteinGate
