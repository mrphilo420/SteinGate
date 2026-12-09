/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Two-mode family, part 1: the cubic and analytic continuation of a simple root

This is item (c) of the analytic-family part of `TwoModeWindow` (see
`LeeYangFixedEndTwoModeFamily.lean` for the full interface).

* `cubic e1 e2 e3 Y = Y^3 - e1 Y^2 + e2 Y - e3` is the (rotated) characteristic cubic.
* `cubic_vieta`: three distinct roots determine the coefficients (Vieta).
* `cubicDeriv_of_roots`: at a root, `P'(a) = (a-b)(a-c)`.
* `exists_analytic_root`: if `e1 e2 e3` are analytic at `z0` and `Y0` is a *simple* root of
  `cubic (e1 z0) (e2 z0) (e3 z0)`, there is a function `lam` analytic at `z0` with
  `lam z0 = Y0` and `cubic (e1 z) (e2 z) (e3 z) (lam z) = 0` for `z` near `z0`.
  (Proof: the analytic-smooth inverse function theorem `ContDiffAt.to_localInverse` for
  `Φ(z, Y) = (z, cubic (e1 z) (e2 z) (e3 z) Y)`, evaluated at `(z, 0)`.)

No `sorry`, no `native_decide`.
-/
import Mathlib

namespace SteinGate
namespace FixedEndCylinder
namespace TwoModeFamily

open Complex Filter Topology
open scoped ContDiff

/-- The characteristic cubic `Y^3 - e1 Y^2 + e2 Y - e3`. -/
def cubic (e1 e2 e3 Y : ℂ) : ℂ := Y ^ 3 - e1 * Y ^ 2 + e2 * Y - e3

/-- Its derivative in `Y`. -/
def cubicDeriv (e1 e2 Y : ℂ) : ℂ := 3 * Y ^ 2 - 2 * e1 * Y + e2

/-- Vieta for three distinct roots of a monic cubic. -/
theorem cubic_vieta {e1 e2 e3 a b c : ℂ}
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    e1 = a + b + c ∧ e2 = a * b + a * c + b * c ∧ e3 = a * b * c := by
  unfold cubic at ha hb hc
  have A12 : a ^ 2 + a * b + b ^ 2 - e1 * (a + b) + e2 = 0 := by
    have h : (a - b) * (a ^ 2 + a * b + b ^ 2 - e1 * (a + b) + e2) = 0 := by
      linear_combination ha - hb
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)
  have A13 : a ^ 2 + a * c + c ^ 2 - e1 * (a + c) + e2 = 0 := by
    have h : (a - c) * (a ^ 2 + a * c + c ^ 2 - e1 * (a + c) + e2) = 0 := by
      linear_combination ha - hc
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hac)
  have he1 : e1 = a + b + c := by
    have h : (b - c) * (a + b + c - e1) = 0 := by linear_combination A12 - A13
    have := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hbc)
    linear_combination -this
  subst he1
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination A12
  · have he2 : e2 = a * b + a * c + b * c := by linear_combination A12
    subst he2
    linear_combination -ha

/-- At a root of a cubic with three distinct roots, `P'(a) = (a-b)(a-c)`. -/
theorem cubicDeriv_of_roots {e1 e2 e3 a b c : ℂ}
    (ha : cubic e1 e2 e3 a = 0) (hb : cubic e1 e2 e3 b = 0) (hc : cubic e1 e2 e3 c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cubicDeriv e1 e2 a = (a - b) * (a - c) := by
  obtain ⟨h1, h2, -⟩ := cubic_vieta ha hb hc hab hac hbc
  unfold cubicDeriv
  rw [h1, h2]
  ring

/-- **(c) Analytic continuation of a simple root.**  If `e1 e2 e3` are analytic at `z0` and `Y0`
is a simple root of the cubic at `z0`, then the root continues to a function analytic at `z0`. -/
theorem exists_analytic_root {e1 e2 e3 : ℂ → ℂ} {z0 Y0 : ℂ}
    (h1 : AnalyticAt ℂ e1 z0) (h2 : AnalyticAt ℂ e2 z0) (h3 : AnalyticAt ℂ e3 z0)
    (hroot : cubic (e1 z0) (e2 z0) (e3 z0) Y0 = 0)
    (hsimple : cubicDeriv (e1 z0) (e2 z0) Y0 ≠ 0) :
    ∃ lam : ℂ → ℂ, lam z0 = Y0 ∧ AnalyticAt ℂ lam z0 ∧
      ∀ᶠ z in 𝓝 z0, cubic (e1 z) (e2 z) (e3 z) (lam z) = 0 := by
  classical
  -- the polynomial `G(z, Y)` in product form
  let G : ℂ × ℂ → ℂ := fun p =>
    p.2 * p.2 * p.2 - e1 p.1 * (p.2 * p.2) + e2 p.1 * p.2 - e3 p.1
  have hGc : ∀ p : ℂ × ℂ, G p = cubic (e1 p.1) (e2 p.1) (e3 p.1) p.2 := by
    intro p; simp only [G, cubic]; ring
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, G p)
  -- smoothness
  have c1 : ContDiffAt ℂ ω (fun p : ℂ × ℂ => e1 p.1) (z0, Y0) :=
    h1.contDiffAt.comp (z0, Y0) contDiffAt_fst
  have c2 : ContDiffAt ℂ ω (fun p : ℂ × ℂ => e2 p.1) (z0, Y0) :=
    h2.contDiffAt.comp (z0, Y0) contDiffAt_fst
  have c3 : ContDiffAt ℂ ω (fun p : ℂ × ℂ => e3 p.1) (z0, Y0) :=
    h3.contDiffAt.comp (z0, Y0) contDiffAt_fst
  have cs : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.2) (z0, Y0) := contDiffAt_snd
  have hG : ContDiffAt ℂ ω G (z0, Y0) :=
    ((((cs.mul cs).mul cs).sub (c1.mul (cs.mul cs))).add (c2.mul cs)).sub c3
  have hΦ : ContDiffAt ℂ ω Φ (z0, Y0) := contDiffAt_fst.prodMk hG
  -- derivative
  have d1 : HasFDerivAt (fun p : ℂ × ℂ => e1 p.1)
      (deriv e1 z0 • ContinuousLinearMap.fst ℂ ℂ ℂ) (z0, Y0) :=
    (h1.differentiableAt.hasDerivAt).comp_hasFDerivAt (z0, Y0) (hasFDerivAt_fst)
  have d2 : HasFDerivAt (fun p : ℂ × ℂ => e2 p.1)
      (deriv e2 z0 • ContinuousLinearMap.fst ℂ ℂ ℂ) (z0, Y0) :=
    (h2.differentiableAt.hasDerivAt).comp_hasFDerivAt (z0, Y0) (hasFDerivAt_fst)
  have d3 : HasFDerivAt (fun p : ℂ × ℂ => e3 p.1)
      (deriv e3 z0 • ContinuousLinearMap.fst ℂ ℂ ℂ) (z0, Y0) :=
    (h3.differentiableAt.hasDerivAt).comp_hasFDerivAt (z0, Y0) (hasFDerivAt_fst)
  have ds : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) (z0, Y0) :=
    hasFDerivAt_snd
  set a : ℂ := -(deriv e1 z0) * Y0 ^ 2 + deriv e2 z0 * Y0 - deriv e3 z0 with ha_def
  set b : ℂ := cubicDeriv (e1 z0) (e2 z0) Y0 with hb_def
  have hGd : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) (z0, Y0) := by
    have := ((((ds.mul ds).mul ds).sub (d1.mul (ds.mul ds))).add (d2.mul ds)).sub d3
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_
    simp only [ha_def, hb_def, cubicDeriv, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.mul_apply]
    ring
  let Lc : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ)
  let Mc : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (b⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - a • ContinuousLinearMap.fst ℂ ℂ ℂ))
  have hLM : Function.LeftInverse Mc Lc := by
    rintro ⟨u, v⟩
    simp only [Lc, Mc, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    refine Prod.ext rfl ?_
    simp only
    field_simp
    ring
  have hML : Function.RightInverse Mc Lc := by
    rintro ⟨u, v⟩
    simp only [Lc, Mc, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    refine Prod.ext rfl ?_
    simp only
    field_simp
    ring
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.equivOfInverse Lc Mc hLM hML
  have hΦd : HasFDerivAt Φ (E : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z0, Y0) :=
    hasFDerivAt_fst.prodMk hGd
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ : ℂ × ℂ → ℂ × ℂ := hΦ.localInverse hΦd hn with hψ_def
  have hGpt : G (z0, Y0) = 0 := by rw [hGc]; exact hroot
  have hΦpt : Φ (z0, Y0) = (z0, 0) := by
    show (z0, G (z0, Y0)) = (z0, 0)
    rw [hGpt]
  have hψ0 : ψ (z0, 0) = (z0, Y0) := by
    have := hΦ.localInverse_apply_image hΦd hn
    rw [hΦpt] at this
    exact this
  have hψc : ContDiffAt ℂ ω ψ (z0, 0) := by
    have := hΦ.to_localInverse hΦd hn
    rw [hΦpt] at this
    exact this
  have hlam : ContDiffAt ℂ ω (fun z : ℂ => (ψ (z, 0)).2) z0 := by
    have hz : ContDiffAt ℂ ω (fun z : ℂ => ((z, (0 : ℂ)) : ℂ × ℂ)) z0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hz' : ContDiffAt ℂ ω ψ ((fun z : ℂ => ((z, (0 : ℂ)) : ℂ × ℂ)) z0) := hψc
    exact contDiffAt_snd.comp z0 (hz'.comp z0 hz)
  refine ⟨fun z => (ψ (z, 0)).2, ?_, hlam.analyticAt, ?_⟩
  · simp [hψ0]
  · have hev : ∀ᶠ y in 𝓝 (Φ (z0, Y0)), Φ (ψ y) = y :=
      (hΦ.hasStrictFDerivAt' hΦd hn).eventually_right_inverse
    rw [hΦpt] at hev
    have ht : Tendsto (fun z : ℂ => ((z, (0 : ℂ)) : ℂ × ℂ)) (𝓝 z0) (𝓝 (z0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto z0
    filter_upwards [ht.eventually hev] with z hz
    have h1' : (ψ (z, 0)).1 = z := congrArg Prod.fst hz
    have h2' : G (ψ (z, 0)) = 0 := congrArg Prod.snd hz
    rw [hGc, h1'] at h2'
    exact h2'

end TwoModeFamily
end FixedEndCylinder
end SteinGate
