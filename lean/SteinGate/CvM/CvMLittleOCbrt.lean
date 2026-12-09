/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `x^s = o(exp(b·x^{1/3}))`

Step H's middle-link Chernoff sum domination (`OPEN_OBLIGATIONS.md` Obligation #11, "(H) — what
remains", step 2's "count × worst-term" bound) needs the polynomial factor `K(n)·|H_{4^{K(n)}}|
~ n^{2d/3}·log n` to be beaten by `exp(−c·n^{1/3})` (the worst-term Chernoff decay, since
`n/4^{Kn n - 1} ~ 4n^{1/3}` for the `Kn` schedule of `CvMKnSchedule.lean`). Mathlib's
`isLittleO_rpow_exp_pos_mul_atTop` compares `x^s` against `exp(b·x)` directly — this file
reparametrizes it (via `IsLittleO.comp_tendsto` along `x ↦ x^{1/3}`) to compare against
`exp(b·x^{1/3})` instead.
-/
import Mathlib

namespace SteinGate

open Filter Asymptotics Real

/-- **`x^s = o(exp(b·x^{1/3}))`** as `x → ∞`, for any `s : ℝ` and `b > 0`. -/
theorem isLittleO_rpow_exp_cbrt_atTop (s : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ => x ^ s) =o[atTop] (fun x : ℝ => Real.exp (b * x ^ (1/3:ℝ))) := by
  have h1 : (fun y : ℝ => y ^ (3*s)) =o[atTop] (fun y : ℝ => Real.exp (b * y)) :=
    isLittleO_rpow_exp_pos_mul_atTop (3*s) hb
  have hk : Tendsto (fun x : ℝ => x ^ (1/3:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 := h1.comp_tendsto hk
  have heq : (fun x : ℝ => (x ^ (1/3:ℝ)) ^ (3*s)) =ᶠ[atTop] (fun x : ℝ => x ^ s) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [← Real.rpow_mul hx]
    congr 1
    ring
  have h3 := h2.congr' heq (Eq.eventuallyEq rfl)
  exact h3

end SteinGate
