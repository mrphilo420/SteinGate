/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 / Dudley Proposition 1.36: the `j = 0` case, core inequality

**Source.** R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), proof of Proposition 1.36
for `j = 0` (printed p. 49-50, PDF p. 62-63), read directly from the source PDF.

**What Dudley's proof does at this step.** For `j = 0`, `s := 2ε/3`, `p_{λ,n}(0) = (1-ε)^n`
(Proposition 1.35). Writing `(1-ε)^n = exp(-n·h(1-ε,ε))` and applying Lemma 1.37 with
`t := ε/(q-ε) → +∞` (`q := ε`, a boundary/limiting instance of the Lemma, using
`lim_{t→∞} g(t)/t = 1/4`), Dudley obtains
```
  (1-ε)^n ≤ exp(-λ²/(2ss') - nε/4),     λ² = nε².
```

**Reformulation used here.** The `t → +∞` limiting instance of Lemma 1.37 is proof-theoretically
awkward to formalize directly. Dividing the displayed inequality by `n` (using `λ²/n = ε²`)
shows it is *exactly equivalent* to the single-variable, `n`-independent claim
```
  -log(1-ε) ≥ ε²/(2ss') + ε/4,     s = 2ε/3, s' = 1-2ε/3, 0 ≤ ε < 1.
```
This file proves that claim directly and self-contained, sidestepping the limiting instance of
Lemma 1.37 entirely — independently verified via `/math-olympiad` before formalizing.

**Proof strategy.** Substituting `s=2ε/3`, `s'=1-2ε/3` and clearing denominators, the target is
equivalent to `-log(1-ε) ≥ ε(6-ε)/(2(3-2ε))`. Let
`φ(ε) := -log(1-ε) - ε(6-ε)/(2(3-2ε))`. Then `φ(0) = 0`, and differentiating (quotient rule on
the rational part, `d/dε[-log(1-ε)] = 1/(1-ε)`) gives, after clearing denominators over the
common factor `(1-ε)(3-2ε)²`, the remarkably clean closed form
```
  φ'(ε) = ε³ / ((1-ε)(3-2ε)²) ≥ 0   for 0 ≤ ε < 1,
```
with every intermediate term in the numerator cancelling exactly (verified independently by
`/math-olympiad`, a fresh-context solver, via direct differentiation and clearing denominators).
Since `φ(0)=0` and `φ'≥0` on `[0,1)`, `φ` is monotone nondecreasing there
(`monotoneOn_of_deriv_nonneg`), so `φ(ε) ≥ φ(0) = 0` for `ε ∈ [0,1)`, which is exactly the claim.
-/

import Mathlib

namespace SteinGate

open Real Set

/-- `φ(ε) := -log(1-ε) - ε(6-ε)/(2(3-2ε))`, the auxiliary function whose nonnegativity on
`[0,1)` is exactly Dudley's `j=0` bound `-log(1-ε) ≥ ε²/(2ss')+ε/4` (`s=2ε/3`, `s'=1-2ε/3`). -/
noncomputable def massartJ0Phi (ε : ℝ) : ℝ := -Real.log (1 - ε) - ε * (6 - ε) / (2 * (3 - 2 * ε))

theorem massartJ0Phi_hasDerivAt (ε : ℝ) (hε1 : ε < 1) :
    HasDerivAt massartJ0Phi (ε ^ 3 / ((1 - ε) * (3 - 2 * ε) ^ 2)) ε := by
  have h1 : (0:ℝ) < 1 - ε := by linarith
  have h3ne : (3:ℝ) - 2 * ε ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun x => -Real.log (1 - x)) (1 / (1 - ε)) ε := by
    have h := (((hasDerivAt_id ε).const_sub (1:ℝ)).log h1.ne').neg
    refine h.congr_deriv ?_
    simp only [id_eq]; ring
  have hnum : HasDerivAt (fun x : ℝ => x * (6 - x)) (6 - 2 * ε) ε := by
    have h := (hasDerivAt_id ε).mul ((hasDerivAt_const ε (6:ℝ)).sub (hasDerivAt_id ε))
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]; ring
  have hden : HasDerivAt (fun x : ℝ => 2 * (3 - 2 * x)) (-4:ℝ) ε := by
    have h := ((hasDerivAt_const ε (3:ℝ)).sub ((hasDerivAt_id ε).const_mul (2:ℝ))).const_mul (2:ℝ)
    refine h.congr_deriv ?_
    norm_num
  have h2D_ne : (2:ℝ) * (3 - 2 * ε) ≠ 0 := mul_ne_zero (by norm_num) h3ne
  have hrat := hnum.div hden (by positivity)
  have hcombine := hlog.sub hrat
  refine hcombine.congr_deriv ?_
  rw [div_sub_div _ _ h1.ne' (pow_ne_zero 2 h2D_ne),
    div_eq_div_iff (mul_ne_zero h1.ne' (pow_ne_zero 2 h2D_ne))
      (mul_ne_zero h1.ne' (pow_ne_zero 2 h3ne))]
  ring

theorem massartJ0Phi_zero : massartJ0Phi 0 = 0 := by unfold massartJ0Phi; norm_num

theorem massartJ0Phi_monotoneOn : MonotoneOn massartJ0Phi (Set.Ico (0:ℝ) 1) := by
  have hcont : ContinuousOn massartJ0Phi (Set.Ico (0:ℝ) 1) := by
    intro x hx
    exact (massartJ0Phi_hasDerivAt x hx.2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ massartJ0Phi (Set.Ioo (0:ℝ) 1) := by
    intro x hx
    exact (massartJ0Phi_hasDerivAt x hx.2).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ico (0:ℝ) 1), 0 ≤ deriv massartJ0Phi x := by
    rw [interior_Ico]
    intro x hx
    have hd := massartJ0Phi_hasDerivAt x hx.2
    rw [hd.deriv]
    have hxpos : (0:ℝ) < x := hx.1
    have h1 : (0:ℝ) < 1 - x := by linarith [hx.2]
    positivity
  exact monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
    (by rw [interior_Ico]; exact hdiff) hderiv_nonneg

/-- **The `j=0` core inequality** (Dudley p. 49-50 / PDF p. 62-63, reformulated to avoid the
`t→+∞` limiting instance of Lemma 1.37): for `0 ≤ ε < 1`, `-log(1-ε) ≥ ε(6-ε)/(2(3-2ε))`,
equivalently `-log(1-ε) ≥ ε²/(2ss')+ε/4` for `s=2ε/3`, `s'=1-2ε/3`. -/
theorem massart_j0_core (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε * (6 - ε) / (2 * (3 - 2 * ε)) ≤ -Real.log (1 - ε) := by
  have h0mem : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := Set.left_mem_Ico.mpr (by norm_num)
  have h := massartJ0Phi_monotoneOn h0mem (Set.mem_Ico.mpr ⟨hε0, hε1⟩) hε0
  rw [massartJ0Phi_zero] at h
  unfold massartJ0Phi at h
  linarith [h]

/-- Same statement in the exact `s, s'` shape Dudley's proof uses. -/
theorem massart_j0_core' (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / (2 * (2 * ε / 3) * (1 - 2 * ε / 3)) + ε / 4 ≤ -Real.log (1 - ε) := by
  have hkey := massart_j0_core ε hε0 hε1
  refine le_trans (le_of_eq ?_) hkey
  rcases eq_or_lt_of_le hε0 with h0 | h0
  · simp [← h0]
  · have h3 : (3:ℝ) - 2 * ε ≠ 0 := by linarith [hε1]
    have h0ne : ε ≠ 0 := h0.ne'
    have hden1 : (2:ℝ) * (2 * ε / 3) * (1 - 2 * ε / 3) ≠ 0 := by
      have : (1:ℝ) - 2 * ε / 3 ≠ 0 := by
        intro hc; apply h3; linarith [hc]
      positivity
    rw [div_add_div _ _ hden1 (by norm_num : (4:ℝ) ≠ 0),
      div_eq_div_iff (mul_ne_zero hden1 (by norm_num)) (mul_ne_zero (by norm_num) h3)]
    ring

end SteinGate
