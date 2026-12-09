/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M4: quasiconvexity in `λ` and quasiconcavity in `x`

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.4; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** The shape hypotheses needed to exchange the order of the
optimisation in the relaxed bound `massartG` of `MassartOptimization.lean`:

- `massartG_quasiconvex_lam` — `λ ↦ g(x,λ)` is quasiconvex on `(0,∞)`;
- `massartG_quasiconcave_x` — `x ↦ g(x,λ)` is quasiconcave on `(0, n(1-ε))`.

Both are proved by a single-crossing argument, not by concavity: `x ↦ g(x,λ)` is **not**
concave on that interval (its second derivative changes sign), so the hint that suggested
concavity is wrong and the file records the counterexample shape in its proof structure.

**Roadmap.**
- ✔ `quasiconvexOn_of_antitoneOn_of_monotoneOn`, `quasiconcaveOn_of_monotoneOn_of_antitoneOn`
  — the two gluing lemmas
- ✔ `massartG_quasiconvex_lam` — the `λ` single crossing at `λ = nε/x`
- ✔ `massartAuxH` and its sign analysis — the auxiliary one-variable function for the `x` crossing
- ✔ `massartG_quasiconcave_x` — the `x` single crossing
- ⏳ the minimax exchange and the final `e^{-2nε²}` assembly
-/
import SteinGate.MassartMartingale.MassartOptimization

open scoped NNReal ENNReal

namespace SteinGate
/-! ## Auxiliary gluing lemmas: monotonicity on two sides gives quasiconvexity/concavity -/

/-- A function that is antitone on `(0, L]` and monotone on `[L, ∞)` is quasiconvex on `(0, ∞)`. -/
lemma quasiconvexOn_of_antitoneOn_of_monotoneOn {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hanti : AntitoneOn f (Set.Ioc 0 L)) (hmono : MonotoneOn f (Set.Ici L)) :
    QuasiconvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have key : ∀ {x y a b : ℝ}, 0 < x → 0 < y → x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a * x + b * y) ≤ max (f x) (f y) := by
    intro x y a b hx0 hy0 hxy ha hb hab
    have hz_pos : 0 < a * x + b * y := by
      have hm : 0 < min x y := lt_min hx0 hy0
      have h1 : a * min x y ≤ a * x := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
      have h2 : b * min x y ≤ b * y := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
      nlinarith
    have hxz : x ≤ a * x + b * y := by
      have h : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
      have h2 : 0 ≤ b * (y - x) := mul_nonneg hb (sub_nonneg.mpr hxy)
      linarith
    have hzy : a * x + b * y ≤ y := by
      have h : y - (a * x + b * y) = a * (y - x) := by linear_combination (-y) * hab
      have h2 : 0 ≤ a * (y - x) := mul_nonneg ha (sub_nonneg.mpr hxy)
      linarith
    by_cases hcase : a * x + b * y ≤ L
    · have hx_mem : x ∈ Set.Ioc 0 L := ⟨hx0, le_trans hxz hcase⟩
      have hz_mem : a * x + b * y ∈ Set.Ioc 0 L := ⟨hz_pos, hcase⟩
      exact le_trans (hanti hx_mem hz_mem hxz) (le_max_left _ _)
    · push Not at hcase
      have hz_mem : a * x + b * y ∈ Set.Ici L := le_of_lt hcase
      have hy_mem : y ∈ Set.Ici L := le_trans (le_of_lt hcase) hzy
      exact le_trans (hmono hz_mem hy_mem hzy) (le_max_right _ _)
  by_cases hxy : x ≤ y
  · exact key hx0 hy0 hxy ha hb hab
  · push Not at hxy
    have h := key hy0 hx0 hxy.le hb ha (by linarith)
    rw [max_comm] at h
    rwa [show b * y + a * x = a * x + b * y by rw [add_comm]] at h

/-- A function that is monotone on `[a, m]` and antitone on `[m, b]` is quasiconcave on `(a, b)`. -/
lemma quasiconcaveOn_of_monotoneOn_of_antitoneOn {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a < b) (ham : a ≤ m) (hmb : m ≤ b)
    (hmono : MonotoneOn f (Set.Icc a m)) (hanti : AntitoneOn f (Set.Ico m b)) :
    QuasiconcaveOn ℝ (Set.Ioo a b) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Ioo a b, ?_⟩
  intro x hx y hy c d hc hd hcd
  have hmain : ∀ {x y c d : ℝ}, x ∈ Set.Ioo a b → y ∈ Set.Ioo a b → x ≤ y →
      0 ≤ c → 0 ≤ d → c + d = 1 → min (f x) (f y) ≤ f (c * x + d * y) := by
    intro x y c d hx hy hxy hc hd hcd
    have hzmem : c * x + d * y ∈ Set.Ioo a b := convex_Ioo a b hx hy hc hd hcd
    have hxz : x ≤ c * x + d * y := by
      have h : c * x + d * y - x = d * (y - x) := by linear_combination x * hcd
      have h2 : 0 ≤ d * (y - x) := mul_nonneg hd (sub_nonneg.mpr hxy)
      linarith
    have hzy : c * x + d * y ≤ y := by
      have h : y - (c * x + d * y) = c * (y - x) := by linear_combination (-y) * hcd
      have h2 : 0 ≤ c * (y - x) := mul_nonneg hc (sub_nonneg.mpr hxy)
      linarith
    by_cases hcase : c * x + d * y ≤ m
    · have hx_mem : x ∈ Set.Icc a m := ⟨hx.1.le, le_trans hxz hcase⟩
      have hz_mem : c * x + d * y ∈ Set.Icc a m := ⟨hzmem.1.le, hcase⟩
      exact le_trans (min_le_left _ _) (hmono hx_mem hz_mem hxz)
    · push Not at hcase
      have hz_mem : c * x + d * y ∈ Set.Ico m b := ⟨hcase.le, hzmem.2⟩
      have hy_mem : y ∈ Set.Ico m b := ⟨le_trans hcase.le hzy, hy.2⟩
      exact le_trans (min_le_right _ _) (hanti hz_mem hy_mem hzy)
  by_cases hxy : x ≤ y
  · exact hmain hx hy hxy hc hd hcd
  · push Not at hxy
    have h := hmain hy hx hxy.le hd hc (by linarith)
    rw [min_comm] at h
    rwa [show d * y + c * x = c * x + d * y by rw [add_comm]] at h

/-! ## Part 1: `lam ↦ massartG n ε x lam` is quasiconvex on `(0, ∞)` -/

lemma continuousOn_massartG_lam {n ε x : ℝ} (hr : 0 < 1 - ε - x / n) :
    ContinuousOn (fun lam : ℝ => massartG n ε x lam) (Set.Ici (0 : ℝ)) := by
  have h1 : ContinuousOn (fun lam : ℝ => n * Real.log (1 + lam)) (Set.Ici (0 : ℝ)) := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.log (f := fun lam : ℝ => 1 + lam)
    · fun_prop
    · intro lam hlam
      have hlam' : (0:ℝ) ≤ lam := hlam
      have h : (0:ℝ) < 1 + lam := by linarith
      exact ne_of_gt h
  have h2 : ContinuousOn (fun lam : ℝ => (n - x) * Real.log (1 + lam / (1 - ε - x / n)))
      (Set.Ici (0 : ℝ)) := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.log (f := fun lam : ℝ => 1 + lam / (1 - ε - x / n))
    · fun_prop
    · intro lam hlam
      have hlam' : (0:ℝ) ≤ lam := hlam
      have hdiv : 0 ≤ lam / (1 - ε - x / n) := div_nonneg hlam' hr.le
      have h : (0:ℝ) < 1 + lam / (1 - ε - x / n) := by linarith
      exact ne_of_gt h
  have h3 : ContinuousOn (fun lam : ℝ => n * Real.log (1 + lam) - (n - x) * Real.log (1 + lam / (1 - ε - x / n)))
      (Set.Ici (0 : ℝ)) := h1.sub h2
  simpa [massartG] using h3

lemma hasDerivAt_massartG_lam {n ε x lam : ℝ}
    (h1 : 1 + lam ≠ 0) (hr : 1 - ε - x / n ≠ 0) (hrl : 1 - ε - x / n + lam ≠ 0) :
    HasDerivAt (fun lam => massartG n ε x lam)
      (n / (1 + lam) - (n - x) / (1 - ε - x / n + lam)) lam := by
  have hlog1 : HasDerivAt (fun lam : ℝ => Real.log (1 + lam)) (1 + lam)⁻¹ lam := by
    have h := (Real.hasDerivAt_log h1).comp lam ((hasDerivAt_id lam).const_add 1)
    simpa [Function.comp_def] using h
  have hne : 1 + lam / (1 - ε - x / n) ≠ 0 := by
    have h : 1 + lam / (1 - ε - x / n) = (1 - ε - x / n + lam) / (1 - ε - x / n) := by
      field_simp
    rw [h]
    exact div_ne_zero hrl hr
  have hlog2 : HasDerivAt (fun lam : ℝ => Real.log (1 + lam / (1 - ε - x / n)))
      ((1 / (1 - ε - x / n)) / (1 + lam / (1 - ε - x / n))) lam := by
    have hinner : HasDerivAt (fun lam : ℝ => 1 + lam / (1 - ε - x / n))
        (1 / (1 - ε - x / n)) lam := by
      have h := (hasDerivAt_id lam).div_const (1 - ε - x / n)
      simpa using h.const_add 1
    exact hinner.log hne
  have h := (hlog1.const_mul n).sub (hlog2.const_mul (n - x))
  have h' : HasDerivAt (fun y : ℝ => n * Real.log (1 + y) - (n - x) * Real.log (1 + y / (1 - ε - x / n)))
      (n * (1 + lam)⁻¹ - (n - x) * ((1 / (1 - ε - x / n)) / (1 + lam / (1 - ε - x / n)))) lam := h
  have hfun : (fun y : ℝ => n * Real.log (1 + y) - (n - x) * Real.log (1 + y / (1 - ε - x / n)))
      = fun lam => massartG n ε x lam := by
    funext y; simp [massartG]
  rw [hfun] at h'
  have heq : n * (1 + lam)⁻¹ - (n - x) * ((1 / (1 - ε - x / n)) / (1 + lam / (1 - ε - x / n)))
      = n / (1 + lam) - (n - x) / (1 - ε - x / n + lam) := by
    field_simp
  rw [heq] at h'
  exact h'

lemma massartG_deriv_lam_eq {n ε x lam : ℝ} (hn : n ≠ 0)
    (h1 : 1 + lam ≠ 0) (hrl : 1 - ε - x / n + lam ≠ 0) :
    n / (1 + lam) - (n - x) / (1 - ε - x / n + lam)
      = (x * lam - n * ε) / ((1 + lam) * (1 - ε - x / n + lam)) := by
  rw [div_sub_div _ _ h1 hrl]
  congr 1
  field_simp
  ring

lemma massartG_antitoneOn_lam {n ε x : ℝ} (hn : 0 < n) (hε : 0 < ε) (hx0 : 0 < x)
    (hr : 0 < 1 - ε - x / n) :
    AntitoneOn (fun lam => massartG n ε x lam) (Set.Ioc 0 (n * ε / x)) := by
  have hL : 0 < n * ε / x := div_pos (mul_pos hn hε) hx0
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 (n * ε / x))
  · exact (continuousOn_massartG_lam hr).mono (fun y hy => hy.1.le)
  · intro lam hlam
    rw [interior_Ioc] at hlam
    have hpos : (0:ℝ) < 1 + lam := by linarith [hlam.1]
    have h1 : 1 + lam ≠ 0 := ne_of_gt hpos
    have hr' : 1 - ε - x / n ≠ 0 := ne_of_gt hr
    have hrlpos : (0:ℝ) < 1 - ε - x / n + lam := by linarith [hlam.1]
    have hrl : 1 - ε - x / n + lam ≠ 0 := ne_of_gt hrlpos
    exact (hasDerivAt_massartG_lam h1 hr' hrl).hasDerivWithinAt
  · intro lam hlam
    rw [interior_Ioc] at hlam
    have hpos : (0:ℝ) < 1 + lam := by linarith [hlam.1]
    have h1 : 1 + lam ≠ 0 := ne_of_gt hpos
    have hrlpos : (0:ℝ) < 1 - ε - x / n + lam := by linarith [hlam.1]
    have hrl : 1 - ε - x / n + lam ≠ 0 := ne_of_gt hrlpos
    rw [massartG_deriv_lam_eq (ne_of_gt hn) h1 hrl]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hxL : x * (n * ε / x) = n * ε := by field_simp
      have hle : x * lam ≤ n * ε := by
        calc x * lam ≤ x * (n * ε / x) := mul_le_mul_of_nonneg_left hlam.2.le hx0.le
          _ = n * ε := hxL
      linarith
    · exact (mul_pos hpos hrlpos).le

lemma massartG_monotoneOn_lam {n ε x : ℝ} (hn : 0 < n) (hε : 0 < ε) (hx0 : 0 < x)
    (hr : 0 < 1 - ε - x / n) :
    MonotoneOn (fun lam => massartG n ε x lam) (Set.Ici (n * ε / x)) := by
  have hL : 0 < n * ε / x := div_pos (mul_pos hn hε) hx0
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (n * ε / x))
  · exact (continuousOn_massartG_lam hr).mono (fun y hy => le_trans hL.le hy)
  · intro lam hlam
    rw [interior_Ici] at hlam
    have hlL : n * ε / x < lam := hlam
    have hpos : (0:ℝ) < 1 + lam := by linarith
    have h1 : 1 + lam ≠ 0 := ne_of_gt hpos
    have hr' : 1 - ε - x / n ≠ 0 := ne_of_gt hr
    have hrlpos : (0:ℝ) < 1 - ε - x / n + lam := by linarith
    have hrl : 1 - ε - x / n + lam ≠ 0 := ne_of_gt hrlpos
    exact (hasDerivAt_massartG_lam h1 hr' hrl).hasDerivWithinAt
  · intro lam hlam
    rw [interior_Ici] at hlam
    have hlL : n * ε / x < lam := hlam
    have hpos : (0:ℝ) < 1 + lam := by linarith
    have h1 : 1 + lam ≠ 0 := ne_of_gt hpos
    have hrlpos : (0:ℝ) < 1 - ε - x / n + lam := by linarith
    have hrl : 1 - ε - x / n + lam ≠ 0 := ne_of_gt hrlpos
    rw [massartG_deriv_lam_eq (ne_of_gt hn) h1 hrl]
    apply div_nonneg
    · have hxL : x * (n * ε / x) = n * ε := by field_simp
      have hle : n * ε ≤ x * lam := by
        calc n * ε = x * (n * ε / x) := hxL.symm
          _ ≤ x * lam := mul_le_mul_of_nonneg_left hlam.le hx0.le
      linarith
    · exact (mul_pos hpos hrlpos).le

/-- `lam ↦ massartG n ε x lam` is quasiconvex on `(0, ∞)`. -/
theorem massartG_quasiconvex_lam {n ε x : ℝ} (hn : 0 < n) (hε : 0 < ε) (hx0 : 0 < x)
    (hx1 : x < n) (hr : 0 < 1 - x / n - ε) :
    QuasiconvexOn ℝ (Set.Ioi (0 : ℝ)) (fun lam => massartG n ε x lam) := by
  have hr' : 0 < 1 - ε - x / n := by linarith
  have hL : 0 < n * ε / x := div_pos (mul_pos hn hε) hx0
  exact quasiconvexOn_of_antitoneOn_of_monotoneOn hL
    (massartG_antitoneOn_lam hn hε hx0 hr') (massartG_monotoneOn_lam hn hε hx0 hr')


/-! ## Part 2: `x ↦ massartG n ε x lam` is quasiconcave on `(0, n * (1 - ε))` -/

noncomputable def massartAuxH (α t : ℝ) : ℝ :=
  Real.log (1 + t) - t * (1 + α * t) / (1 + t)

lemma massartAuxH_zero (α : ℝ) : massartAuxH α 0 = 0 := by
  simp [massartAuxH]

lemma continuousOn_massartAuxH {α : ℝ} {s : Set ℝ} (hs : ∀ t ∈ s, 0 < 1 + t) :
    ContinuousOn (fun t => massartAuxH α t) s := by
  unfold massartAuxH
  apply ContinuousOn.sub
  · exact ContinuousOn.log (by fun_prop) (fun t ht => ne_of_gt (hs t ht))
  · apply ContinuousOn.div
    · exact continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · exact continuousOn_const.add continuousOn_id
    · intro t ht; exact ne_of_gt (hs t ht)

lemma hasDerivAt_massartAuxH {α t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun t => massartAuxH α t) (t * ((1 - 2*α) - α*t) / (1 + t)^2) t := by
  unfold massartAuxH
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1+t)⁻¹) t := by
    have h := (Real.hasDerivAt_log ht).comp t ((hasDerivAt_id t).const_add 1)
    simpa [Function.comp_def] using h
  have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have hnum : HasDerivAt (fun t : ℝ => t * (1 + α * t)) (1 * (1 + α * t) + t * (α * 1)) t := by
    have h2 : HasDerivAt (fun t : ℝ => 1 + α * t) (α * 1) t := by
      have h := (hasDerivAt_id t).const_mul α
      simpa using h.const_add 1
    exact (hasDerivAt_id t).mul h2
  have hquot : HasDerivAt (fun t : ℝ => t * (1 + α * t) / (1 + t))
      (((1 * (1 + α * t) + t * (α * 1)) * (1 + t) - t * (1 + α * t) * 1) / (1 + t)^2) t := hnum.div hden ht
  have h := hlog.sub hquot
  have heq : (1+t)⁻¹ - (((1 * (1 + α * t) + t * (α * 1)) * (1 + t) - t * (1 + α * t) * 1) / (1 + t)^2)
      = t * ((1 - 2*α) - α*t) / (1 + t)^2 := by
    field_simp
    ring
  rw [heq] at h
  exact h

lemma massartAuxH_sign_of_lt_half {α : ℝ} (hα0 : 0 < α) (hα : α < 1/2) :
    ∃ t0 : ℝ, 0 < t0 ∧ (∀ t, 0 < t → t < t0 → 0 < massartAuxH α t) ∧
      (∀ t, t0 < t → massartAuxH α t < 0) := by
  set tstar := (1 - 2*α)/α with hts
  have htstar : 0 < tstar := div_pos (by linarith) hα0
  have hαtstar : α * tstar = 1 - 2*α := by
    rw [hts]; field_simp
  have hmono : StrictMonoOn (fun t => massartAuxH α t) (Set.Icc 0 tstar) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tstar)
    · exact continuousOn_massartAuxH (fun t ht => by have : (0:ℝ) ≤ t := ht.1; linarith)
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : (0:ℝ) < 1 + t := by linarith [ht.1]
      exact (hasDerivAt_massartAuxH (ne_of_gt ht')).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : (0:ℝ) < t := ht.1
      have ht2 : t < tstar := ht.2
      have hnum : 0 < (1 - 2*α) - α*t := by
        have h2 : α * t < α * tstar := mul_lt_mul_of_pos_left ht2 hα0
        linarith
      exact div_pos (mul_pos ht1 hnum) (by positivity)
  have hanti : StrictAntiOn (fun t => massartAuxH α t) (Set.Ici tstar) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici tstar)
    · exact continuousOn_massartAuxH (fun t ht => by
        have h : (0:ℝ) ≤ t := le_trans htstar.le ht
        linarith)
    · intro t ht
      rw [interior_Ici] at ht
      have htt : tstar < t := ht
      have ht' : (0:ℝ) < 1 + t := by linarith [htstar]
      exact (hasDerivAt_massartAuxH (ne_of_gt ht')).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : tstar < t := ht
      have htpos : (0:ℝ) < t := lt_trans htstar ht1
      have hnum : (1 - 2*α) - α*t < 0 := by
        have h2 : α * tstar < α * t := mul_lt_mul_of_pos_left ht1 hα0
        linarith
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg htpos hnum) (by positivity)
  have hBtstar : 0 < massartAuxH α tstar := by
    have h := hmono (Set.mem_Icc.mpr ⟨le_rfl, htstar.le⟩) (Set.mem_Icc.mpr ⟨htstar.le, le_rfl⟩) htstar
    simp only [massartAuxH_zero] at h
    exact h
  set T := 64/α^2 with hTdef
  have hα2 : (0:ℝ) < α^2 := by positivity
  have hT1 : (1:ℝ) ≤ T := by
    rw [hTdef, le_div_iff₀ hα2]; nlinarith
  have hTgt : tstar < T := by
    rw [hts, hTdef, div_lt_div_iff₀ hα0 hα2]
    nlinarith
  have hTpos : 0 < T := lt_trans htstar hTgt
  have hsqrtT : Real.sqrt T = 8/α := by
    rw [hTdef]
    rw [show (64:ℝ)/α^2 = (8/α)^2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hBT : massartAuxH α T < 0 := by
    have hlog : Real.log (1 + T) ≤ 1 + 2*Real.sqrt T := by
      have h1 : Real.log (1 + T) ≤ Real.log (2*T) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log (2*T) = Real.log 2 + Real.log T :=
        Real.log_mul (by norm_num) (ne_of_gt hTpos)
      have h3 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
      have h4 : Real.log T ≤ 2*Real.sqrt T := by
        have h := Real.log_le_rpow_div hTpos.le (by norm_num : (0:ℝ) < 1/2)
        rw [← Real.sqrt_eq_rpow] at h
        have h5 : Real.sqrt T / (1/2) = 2 * Real.sqrt T := by field_simp
        linarith
      linarith
    have hfrac : α*T/2 ≤ T*(1 + α*T)/(1+T) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 1+T)]
      have hdiff : 0 ≤ T*(1 + α*T) - α*T/2*(1+T) := by
        have heq : T*(1 + α*T) - α*T/2*(1+T) = T*(1 - α/2 + α*T/2) := by ring
        rw [heq]
        apply mul_nonneg hTpos.le
        have h2 : 0 < α*T/2 := by positivity
        linarith
      linarith
    have hval : α*T/2 = 32/α := by
      rw [hTdef]; field_simp; ring
    have : (0:ℝ) < α*T/2 - (1 + 2*Real.sqrt T) := by
      rw [hval, hsqrtT]
      have h1 : (0:ℝ) < 1/α := by positivity
      have h2 : (1:ℝ) < 16/α := by
        rw [lt_div_iff₀ hα0]; linarith
      have : 32/α - (1 + 2*(8/α)) = 16/α - 1 := by ring
      linarith
    unfold massartAuxH
    linarith
  have hcont : ContinuousOn (fun t => massartAuxH α t) (Set.Icc tstar T) :=
    continuousOn_massartAuxH (fun t ht => by have : (0:ℝ) ≤ t := le_trans htstar.le ht.1; linarith)
  have hIVT : (0:ℝ) ∈ massartAuxH α '' Set.Icc tstar T := by
    have := intermediate_value_Icc' hTgt.le hcont
    apply this
    exact Set.mem_Icc.mpr ⟨hBT.le, hBtstar.le⟩
  obtain ⟨t0, ht0mem, ht0eq⟩ := hIVT
  have ht0star : tstar < t0 := by
    rcases lt_or_eq_of_le ht0mem.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht0eq; linarith
  have ht0T : t0 < T := by
    rcases lt_or_eq_of_le ht0mem.2 with h | h
    · exact h
    · exfalso; rw [h] at ht0eq; linarith
  refine ⟨t0, lt_trans htstar ht0star, ?_, ?_⟩
  · intro t ht0 htlt
    by_cases hle : t ≤ tstar
    · have := hmono (a := (0:ℝ)) (Set.mem_Icc.mpr ⟨le_rfl, htstar.le⟩)
        (b := t) (Set.mem_Icc.mpr ⟨ht0.le, hle⟩) ht0
      simp only [massartAuxH_zero] at this
      exact this
    · push Not at hle
      have hh : massartAuxH α t0 < massartAuxH α t :=
        hanti (Set.mem_Ici.mpr hle.le) (Set.mem_Ici.mpr ht0star.le) htlt
      rw [ht0eq] at hh
      exact hh
  · intro t ht
    have h1 : tstar ≤ t := le_trans ht0star.le ht.le
    have hh : massartAuxH α t < massartAuxH α t0 :=
      hanti (Set.mem_Ici.mpr ht0star.le) (Set.mem_Ici.mpr h1) ht
    rw [ht0eq] at hh
    exact hh


/-- `massartAuxH α` is nonpositive on `(0, ∞)` when `α ≥ 1/2`. -/
lemma massartAuxH_nonpos_of_half_le {α : ℝ} (hα : (1:ℝ)/2 ≤ α) :
    ∀ t, 0 < t → massartAuxH α t ≤ 0 := by
  have hcont : ContinuousOn (fun t => massartAuxH α t) (Set.Ici (0:ℝ)) :=
    continuousOn_massartAuxH (fun t ht => by have : (0:ℝ) ≤ t := ht; linarith)
  have hderiv : ∀ t ∈ interior (Set.Ici (0:ℝ)), HasDerivWithinAt (fun t => massartAuxH α t)
      (t * ((1 - 2*α) - α*t) / (1 + t)^2) (interior (Set.Ici (0:ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht' : (0:ℝ) < t := ht
    exact (hasDerivAt_massartAuxH (by linarith : (1:ℝ) + t ≠ 0)).hasDerivWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici (0:ℝ)), t * ((1 - 2*α) - α*t) / (1 + t)^2 ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 : (0:ℝ) < t := ht
    have h2 : (1 - 2*α) - α*t ≤ 0 := by nlinarith
    have h3 : (0:ℝ) < (1+t)^2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le h2) h3.le
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) hcont hderiv hnonpos
  intro t ht
  have h := hanti (a := (0:ℝ)) (Set.mem_Ici.mpr le_rfl) (b := t) (Set.mem_Ici.mpr ht.le) ht.le
  simp only [massartAuxH_zero] at h
  exact h

lemma massartAuxH_sign_cases {α : ℝ} (hα : 0 < α) :
    (∀ t, 0 < t → massartAuxH α t ≤ 0) ∨
    ∃ t0 : ℝ, 0 < t0 ∧ (∀ t, 0 < t → t < t0 → 0 < massartAuxH α t) ∧
      (∀ t, t0 < t → massartAuxH α t < 0) := by
  by_cases h : (1:ℝ)/2 ≤ α
  · exact Or.inl (massartAuxH_nonpos_of_half_le h)
  · push Not at h
    exact Or.inr (massartAuxH_sign_of_lt_half hα h)

lemma continuousOn_massartG_x {n ε lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    ContinuousOn (fun x => massartG n ε x lam) (Set.Ico 0 (n*(1-ε))) := by
  have hden_ne : ∀ x ∈ Set.Ico 0 (n*(1-ε)), 1 - ε - x/n ≠ 0 := by
    intro x hx
    have hK : 0 < n*(1-ε) - x := by linarith [hx.2]
    have hr : (0:ℝ) < 1-ε-x/n := by
      have h : 1-ε-x/n = (n*(1-ε)-x)/n := by field_simp
      rw [h]; exact div_pos hK hn
    exact ne_of_gt hr
  have hden_cont : ContinuousOn (fun x : ℝ => 1 - ε - x/n) (Set.Ico 0 (n*(1-ε))) := by fun_prop
  have hdiv : ContinuousOn (fun x : ℝ => lam/(1-ε-x/n)) (Set.Ico 0 (n*(1-ε))) :=
    continuousOn_const.div hden_cont hden_ne
  have hinner : ContinuousOn (fun x : ℝ => 1 + lam/(1-ε-x/n)) (Set.Ico 0 (n*(1-ε))) :=
    continuousOn_const.add hdiv
  have hinner_ne : ∀ x ∈ Set.Ico 0 (n*(1-ε)), 1 + lam/(1-ε-x/n) ≠ 0 := by
    intro x hx
    have hr : (0:ℝ) < 1-ε-x/n := by
      have hK : 0 < n*(1-ε) - x := by linarith [hx.2]
      have h : 1-ε-x/n = (n*(1-ε)-x)/n := by field_simp
      rw [h]; exact div_pos hK hn
    have h2 : 0 ≤ lam/(1-ε-x/n) := div_nonneg hlam.le hr.le
    have : (0:ℝ) < 1 + lam/(1-ε-x/n) := by linarith
    exact ne_of_gt this
  unfold massartG
  apply ContinuousOn.sub
  · exact continuousOn_const
  · apply ContinuousOn.mul
    · exact continuousOn_const.sub continuousOn_id
    · exact ContinuousOn.log hinner hinner_ne

/-- The derivative of `massartG` in the `x` variable. -/
lemma hasDerivAt_massartG_x {n ε lam x : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hK : 0 < n*(1-ε)-x) :
    HasDerivAt (fun x => massartG n ε x lam)
      (Real.log (1 + lam/(1-ε-x/n)) - (n-x)*lam/(n*(1-ε-x/n)*(1-ε-x/n+lam))) x := by
  have hr : 0 < 1 - ε - x/n := by
    have h : 1 - ε - x/n = (n*(1-ε)-x)/n := by field_simp
    rw [h]; exact div_pos hK hn
  have hrne : 1 - ε - x/n ≠ 0 := ne_of_gt hr
  have hden : HasDerivAt (fun x : ℝ => 1 - ε - x/n) (-(1/n)) x := by
    have h : HasDerivAt (fun x : ℝ => x/n) (1/n) x := (hasDerivAt_id x).div_const n
    have h2 := h.const_sub (1 - ε)
    simpa using h2
  have hdiv : HasDerivAt (fun x : ℝ => lam/(1-ε-x/n))
      ((0*(1-ε-x/n) - lam*(-(1/n)))/(1-ε-x/n)^2) x :=
    (hasDerivAt_const x lam).div hden hrne
  have hinner : HasDerivAt (fun x : ℝ => 1 + lam/(1-ε-x/n))
      ((0*(1-ε-x/n) - lam*(-(1/n)))/(1-ε-x/n)^2) x := hdiv.const_add 1
  have hinner_ne : 1 + lam/(1-ε-x/n) ≠ 0 := by
    have hpos : (0:ℝ) < 1 + lam/(1-ε-x/n) := by
      have h2 : 0 ≤ lam/(1-ε-x/n) := div_nonneg hlam.le hr.le
      linarith
    exact ne_of_gt hpos
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + lam/(1-ε-x/n)))
      (((0*(1-ε-x/n) - lam*(-(1/n)))/(1-ε-x/n)^2)/(1+lam/(1-ε-x/n))) x :=
    hinner.log hinner_ne
  have hnx : HasDerivAt (fun x : ℝ => n - x) (-1) x := (hasDerivAt_id x).const_sub n
  have hprod := hnx.mul hlog
  have hconst : HasDerivAt (fun x : ℝ => n * Real.log (1 + lam)) 0 x := hasDerivAt_const x _
  have hsub := hconst.sub hprod
  have h' : HasDerivAt (fun x : ℝ => n * Real.log (1 + lam) - (n - x) * Real.log (1 + lam / (1 - ε - x / n)))
      (0 - ((-1) * Real.log (1 + lam/(1-ε-x/n)) + (n - x) * (((0*(1-ε-x/n) - lam*(-(1/n)))/(1-ε-x/n)^2)/(1+lam/(1-ε-x/n))))) x := hsub
  have hfun : (fun x : ℝ => n * Real.log (1 + lam) - (n - x) * Real.log (1 + lam / (1 - ε - x / n)))
      = fun x => massartG n ε x lam := by funext y; simp [massartG]
  rw [hfun] at h'
  have hD : ((0*(1-ε-x/n) - lam*(-(1/n)))/(1-ε-x/n)^2)/(1+lam/(1-ε-x/n))
      = lam/(n*(1-ε-x/n)*(1-ε-x/n+lam)) := by
    have h2 : 1 + lam/(1-ε-x/n) = (1-ε-x/n+lam)/(1-ε-x/n) := by
      rw [add_div, div_self hrne]
    rw [h2]
    have hrl : 1-ε-x/n+lam ≠ 0 := by
      have : (0:ℝ) < 1-ε-x/n+lam := by linarith
      exact ne_of_gt this
    field_simp
    ring
  rw [hD] at h'
  have heq : (0 - ((-1) * Real.log (1 + lam/(1-ε-x/n)) + (n - x) * (lam/(n*(1-ε-x/n)*(1-ε-x/n+lam)))))
      = Real.log (1 + lam/(1-ε-x/n)) - (n-x)*lam/(n*(1-ε-x/n)*(1-ε-x/n+lam)) := by ring
  rw [heq] at h'
  exact h'

/-- The derivative of `massartG` in `x` equals `massartAuxH α` composed with an affine change of variable. -/
lemma massartG_deriv_x_eq {n ε lam x : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hK : 0 < n*(1-ε) - x) :
    Real.log (1 + lam/(1-ε-x/n)) - (n-x)*lam/(n*(1-ε-x/n)*(1-ε-x/n+lam))
      = massartAuxH (ε/lam) (lam/(1-ε-x/n)) := by
  have hr : 0 < 1 - ε - x/n := by
    have h : 1 - ε - x/n = (n*(1-ε)-x)/n := by field_simp
    rw [h]; exact div_pos hK hn
  have hrl : 1 - ε - x/n + lam ≠ 0 := by
    have : (0:ℝ) < 1 - ε - x/n + lam := by linarith
    exact ne_of_gt this
  unfold massartAuxH
  congr 1
  field_simp
  ring

/-- `x ↦ massartG n ε x lam` is quasiconcave on `(0, n * (1 - ε))`. -/
theorem massartG_quasiconcave_x {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    QuasiconcaveOn ℝ (Set.Ioo (0 : ℝ) (n * (1 - ε))) (fun x => massartG n ε x lam) := by
  set K := n * (1 - ε) with hKdef
  have hKpos : 0 < K := mul_pos hn (by linarith)
  have hαpos : 0 < ε / lam := div_pos hε hlam
  have hr_of : ∀ x ∈ Set.Ioo 0 K, 0 < 1 - ε - x/n := by
    intro x hx
    have hK : 0 < n*(1-ε) - x := by rw [← hKdef]; linarith [hx.2]
    have h : 1 - ε - x/n = (n*(1-ε)-x)/n := by field_simp
    rw [h]; exact div_pos hK hn
  have hderiv : ∀ x ∈ Set.Ioo 0 K, HasDerivAt (fun x => massartG n ε x lam)
      (massartAuxH (ε/lam) (lam/(1-ε-x/n))) x := by
    intro x hx
    have hK : 0 < n*(1-ε) - x := by rw [← hKdef]; linarith [hx.2]
    have h := hasDerivAt_massartG_x hn hlam hK
    rw [massartG_deriv_x_eq hn hlam hK] at h
    exact h
  have hcont : ContinuousOn (fun x => massartG n ε x lam) (Set.Ico 0 K) := by
    have h : ContinuousOn (fun x => massartG n ε x lam) (Set.Ico 0 (n*(1-ε))) :=
      continuousOn_massartG_x hn hlam
    simpa [hKdef] using h
  rcases massartAuxH_sign_cases hαpos with hnonpos | ⟨t0, ht0pos, hpos, hneg⟩
  · have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Ioo 0 K) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 K)
      · exact hcont.mono (fun x hx => ⟨hx.1.le, hx.2⟩)
      · intro x hx
        rw [isOpen_Ioo.interior_eq] at hx
        exact (hderiv x hx).hasDerivWithinAt
      · intro x hx
        rw [isOpen_Ioo.interior_eq] at hx
        exact hnonpos _ (div_pos hlam (hr_of x hx))
    exact hanti.quasiconcaveOn (convex_Ioo 0 K)
  · set x0 := K - n*lam/t0 with hx0def
    have hx0ltK : x0 < K := by
      have hpos' : 0 < n*lam/t0 := div_pos (mul_pos hn hlam) ht0pos
      rw [hx0def]; linarith
    have hiff : ∀ x ∈ Set.Ioo 0 K, (lam/(1-ε-x/n) < t0 ↔ x < x0) := by
      intro x hx
      have hr : 0 < 1 - ε - x/n := hr_of x hx
      have hrK : 1 - ε - x/n = (K-x)/n := by rw [hKdef]; field_simp
      have step : lam/(1-ε-x/n) < t0 ↔ lam * n < t0 * (K-x) := by
        rw [div_lt_iff₀ hr, hrK, show t0 * ((K-x)/n) = t0*(K-x)/n by ring, lt_div_iff₀ hn]
      rw [step, hx0def]
      constructor
      · intro h
        have h2 : n*lam/t0 < K - x := by
          rw [div_lt_iff₀ ht0pos]
          nlinarith
        linarith
      · intro h
        have h2 : n*lam/t0 < K - x := by linarith
        rw [div_lt_iff₀ ht0pos] at h2
        nlinarith
    have hiff' : ∀ x ∈ Set.Ioo 0 K, (t0 < lam/(1-ε-x/n) ↔ x0 < x) := by
      intro x hx
      have hr : 0 < 1 - ε - x/n := hr_of x hx
      have hrK : 1 - ε - x/n = (K-x)/n := by rw [hKdef]; field_simp
      have step : t0 < lam/(1-ε-x/n) ↔ t0 * (K-x) < lam * n := by
        rw [lt_div_iff₀ hr, hrK, show t0 * ((K-x)/n) = t0*(K-x)/n by ring, div_lt_iff₀ hn]
      rw [step, hx0def]
      constructor
      · intro h
        have h2 : K - x < n*lam/t0 := by
          rw [lt_div_iff₀ ht0pos]
          nlinarith
        linarith
      · intro h
        have h2 : K - x < n*lam/t0 := by linarith
        rw [lt_div_iff₀ ht0pos] at h2
        nlinarith
    by_cases hx0pos : 0 < x0
    · have hmono : MonotoneOn (fun x => massartG n ε x lam) (Set.Icc 0 x0) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x0)
        · exact hcont.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hx0ltK⟩)
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1, lt_trans hx.2 hx0ltK⟩).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hmem : x ∈ Set.Ioo 0 K := ⟨hx.1, lt_trans hx.2 hx0ltK⟩
          have hlt : lam/(1-ε-x/n) < t0 := (hiff x hmem).mpr hx.2
          exact le_of_lt (hpos _ (div_pos hlam (hr_of x hmem)) hlt)
      have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Ico x0 K) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico x0 K)
        · exact hcont.mono (fun x hx => ⟨le_trans hx0pos.le hx.1, hx.2⟩)
        · intro x hx
          rw [interior_Ico] at hx
          exact (hderiv x ⟨lt_trans hx0pos hx.1, hx.2⟩).hasDerivWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          have hmem : x ∈ Set.Ioo 0 K := ⟨lt_trans hx0pos hx.1, hx.2⟩
          have hlt : t0 < lam/(1-ε-x/n) := (hiff' x hmem).mpr hx.1
          exact (hneg _ hlt).le
      exact quasiconcaveOn_of_monotoneOn_of_antitoneOn hKpos hx0pos.le hx0ltK.le hmono hanti
    · push Not at hx0pos
      have hanti : AntitoneOn (fun x => massartG n ε x lam) (Set.Ioo 0 K) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 K)
        · exact hcont.mono (fun x hx => ⟨hx.1.le, hx.2⟩)
        · intro x hx
          rw [isOpen_Ioo.interior_eq] at hx
          exact (hderiv x hx).hasDerivWithinAt
        · intro x hx
          rw [isOpen_Ioo.interior_eq] at hx
          have hmem : x ∈ Set.Ioo 0 K := hx
          have hx0ltx : x0 < x := lt_of_le_of_lt hx0pos hx.1
          have hlt : t0 < lam/(1-ε-x/n) := (hiff' x hmem).mpr hx0ltx
          exact (hneg _ hlt).le
      exact hanti.quasiconcaveOn (convex_Ioo 0 K)

end SteinGate
