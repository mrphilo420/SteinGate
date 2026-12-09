/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Continuity and Differentiability of Solution Map (Pražák 2024, Sections 5 & 6)

This file formalizes continuous dependence on initial data (Theorem 18) and differentiability of the solution map
with respect to initial data `w`, satisfying the first variation equation $u' = \nabla_x f(t, \tilde x(t)) u$ (Theorem 20).

Both statements are proved in a Lipschitz-integrable setting on a compact interval `[a,b]`
(see the individual docstrings for the exact hypotheses); the solution map is a hypothesis family
`φ x0` of Carathéodory solutions through `(t0, x0)`.  Neither statement is closed by a free witness.

## Roadmap
* solution_map_lipschitz_estimate — ✔ (Gronwall estimate for the solution map)
* solution_map_continuity — ✔ (Lipschitz in `x0` and jointly continuous in `(t, x0)`)
* first_variation_equation_differentiability — ✔ (directional derivative of the solution map
  in direction `w` equals the solution of the first variation equation)
-/
import Mathlib
import SteinGate.Caratheodory.UniquenessGronwall

namespace SteinGate

open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology ENNReal

/-- `ACOnInterval` is stable under scalar multiplication. -/
private lemma acOnInterval_smul {n : ℕ} (c : ℝ) (x : ℝ → (Fin n → ℝ)) (I : Set ℝ)
    (hx : ACOnInterval x I) : ACOnInterval (fun t => c • x t) I := by
  intro ε hε
  have hpos : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hx (ε / (|c| + 1)) (by positivity)
  refine ⟨δ, hδ, fun k a b hab hpair hlen => ?_⟩
  have h1 := h k a b hab hpair hlen
  calc ∑ i, ‖c • x (b i) - c • x (a i)‖ = |c| * ∑ i, ‖x (b i) - x (a i)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith [abs_nonneg c]

/-- Inhomogeneous version of `norm_sub_le_integral_of_deriv_bound`: a.e. bound
`‖v'‖ ≤ ρ‖v‖ + κ`. -/
lemma norm_sub_le_integral_of_deriv_bound_inhom {n : ℕ} {v : ℝ → (Fin n → ℝ)} {a b : ℝ}
    (hab : a ≤ b) (hAC : ACOnInterval v (Icc a b)) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Icc a b)) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h_deriv_bound : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ v', HasDerivAt v v' t → ‖v'‖ ≤ ρ t * ‖v t‖ + κ)
    {s1 s2 : ℝ} (hs1 : s1 ∈ Icc a b) (hs2 : s2 ∈ Icc a b) (h12 : s1 ≤ s2) :
    ‖v s2 - v s1‖ ≤ (∫ u in s1..s2, ρ u * ‖v u‖) + κ * (s2 - s1) := by
  have hsub : Icc s1 s2 ⊆ Icc a b := fun r hr => ⟨le_trans hs1.1 hr.1, le_trans hr.2 hs2.2⟩
  have hAC_K : ACOnInterval v (Icc s1 s2) := hAC.mono hsub
  have hvec_K : AbsolutelyContinuousOnInterval v s1 s2 :=
    ACOnInterval_implies_absolutelyContinuousOnInterval v (Icc s1 s2) ordConnected_Icc hAC_K
      s1 s2 (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
  have hv_diff : ∀ᵐ t ∂(volume.restrict (Icc s1 s2)), DifferentiableAt ℝ v t :=
    (ae_restrict_of_ae_restrict_of_subset hsub) (ae_differentiableAt_of_acOnInterval hab hAC)
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Icc s1 s2)), ‖deriv v t‖ ≤ ρ t * ‖v t‖ + κ := by
    filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub) h_deriv_bound, hv_diff]
      with t hb hd
    exact hb (deriv v t) hd.hasDerivAt
  have hρ_ii : IntervalIntegrable ρ volume s1 s2 := by
    rw [intervalIntegrable_iff]
    exact hρ_int.mono_set (uIoc_subset_uIcc.trans (by rw [uIcc_of_le h12]; exact hsub))
  have hcont_v : ContinuousOn v (uIcc s1 s2) :=
    (ac_implies_continuous v (Icc s1 s2) hAC_K).mono (by rw [uIcc_of_le h12])
  have hρv_ii : IntervalIntegrable (fun u => ρ u * ‖v u‖) volume s1 s2 :=
    hρ_ii.mul_continuousOn hcont_v.norm
  have hg_ii : IntervalIntegrable (fun u => ρ u * ‖v u‖ + κ) volume s1 s2 :=
    hρv_ii.add intervalIntegrable_const
  have hint_eq : (∫ u in s1..s2, (ρ u * ‖v u‖ + κ)) =
      (∫ u in s1..s2, ρ u * ‖v u‖) + κ * (s2 - s1) := by
    rw [intervalIntegral.integral_add hρv_ii intervalIntegrable_const]
    simp [mul_comm]
  have hint_nonneg : 0 ≤ (∫ u in s1..s2, (ρ u * ‖v u‖ + κ)) :=
    intervalIntegral.integral_nonneg h12
      (fun u hu => add_nonneg (mul_nonneg (hρ_nonneg u (hsub hu)) (norm_nonneg _)) hκ)
  rw [← hint_eq]
  rw [pi_norm_le_iff_of_nonneg hint_nonneg]
  intro k
  have hcomp : AbsolutelyContinuousOnInterval (fun t => v t k) s1 s2 :=
    absolutelyContinuousOnInterval_apply v s1 s2 hvec_K k
  have hftc : (∫ u in s1..s2, deriv (fun t => v t k) u) = v s2 k - v s1 k :=
    hcomp.integral_deriv_eq_sub
  have hk : ‖(v s2 - v s1) k‖ = ‖v s2 k - v s1 k‖ := rfl
  rw [hk, ← hftc]
  calc ‖∫ u in s1..s2, deriv (fun t => v t k) u‖
      ≤ ∫ u in s1..s2, ‖deriv (fun t => v t k) u‖ :=
        intervalIntegral.norm_integral_le_integral_norm h12
    _ ≤ ∫ u in s1..s2, (ρ u * ‖v u‖ + κ) := by
        refine intervalIntegral.integral_mono_ae_restrict h12 (hcomp.intervalIntegrable_deriv.norm)
          hg_ii ?_
        filter_upwards [hderiv_ae, hv_diff] with u hb hd
        have hdpi : ∀ i, DifferentiableAt ℝ (fun t => v t i) u := fun i => (differentiableAt_pi.mp hd) i
        have hderiv_eq : deriv (fun t => v t k) u = (deriv v u) k :=
          (congr_fun (deriv_pi hdpi) k).symm
        rw [hderiv_eq]
        calc ‖(deriv v u) k‖ ≤ ‖deriv v u‖ := norm_le_pi_norm _ k
          _ ≤ ρ u * ‖v u‖ + κ := hb

/-- Inhomogeneous differential Gronwall inequality on a compact interval: if `v` is AC on
`[a,b]` with a.e. `‖v'‖ ≤ ρ‖v‖ + κ`, then
`‖v t‖ ≤ (‖v t0‖ + κ (b - a)) · exp (∫_a^b ρ)` for `t, t0 ∈ [a,b]`. -/
lemma gronwall_differential_inhom {n : ℕ} {v : ℝ → (Fin n → ℝ)} {a b : ℝ}
    (hab : a ≤ b) (hAC : ACOnInterval v (Icc a b)) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Icc a b)) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h_deriv_bound : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ v', HasDerivAt v v' t → ‖v'‖ ≤ ρ t * ‖v t‖ + κ)
    {t0 : ℝ} (ht0 : t0 ∈ Icc a b) :
    ∀ t ∈ Icc a b, ‖v t‖ ≤ (‖v t0‖ + κ * (b - a)) * exp (∫ s in a..b, ρ s) := by
  intro t ht
  have hρ_ii : IntervalIntegrable ρ volume a b := by
    rw [intervalIntegrable_iff, uIoc_of_le hab]
    exact hρ_int.mono_set Ioc_subset_Icc_self
  have hρ0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] ρ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => hρ_nonneg x (Ioc_subset_Icc_self hx)
  have hmono : ∀ {s r : ℝ}, a ≤ s → s ≤ r → r ≤ b →
      0 ≤ (∫ x in s..r, ρ x) ∧ (∫ x in s..r, ρ x) ≤ ∫ x in a..b, ρ x := by
    intro s r has hsr hrb
    refine ⟨intervalIntegral.integral_nonneg hsr fun x hx =>
      hρ_nonneg x ⟨has.trans hx.1, hx.2.trans hrb⟩, ?_⟩
    exact intervalIntegral.integral_mono_interval has hsr hrb hρ0 hρ_ii
  have hκab : 0 ≤ κ * (b - a) := mul_nonneg hκ (sub_nonneg.2 hab)
  rcases le_total t0 t with h0t | ht0'
  · have hIcc : Icc t0 t ⊆ Icc a b := fun s hs => ⟨ht0.1.trans hs.1, hs.2.trans ht.2⟩
    have hAC_K : ACOnInterval v (Icc t0 t) := hAC.mono hIcc
    have hcont : ContinuousOn (fun s => ‖v s‖) (Icc t0 t) :=
      (ac_implies_continuous v (Icc t0 t) hAC_K).norm
    have hbd : ∀ s ∈ Icc t0 t, ‖v s‖ ≤ (‖v t0‖ + κ * (t - t0)) + (∫ u in t0..s, ρ u * ‖v u‖) := by
      intro s hs
      have hsub := norm_sub_le_integral_of_deriv_bound_inhom hab hAC hρ_nonneg hρ_int hκ
        h_deriv_bound (hIcc (left_mem_Icc.mpr h0t)) (hIcc hs) hs.1
      have hκs : κ * (s - t0) ≤ κ * (t - t0) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hκ
      calc ‖v s‖ = ‖v t0 + (v s - v t0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v t0‖ + ‖v s - v t0‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hc0 : 0 ≤ ‖v t0‖ + κ * (t - t0) :=
      add_nonneg (norm_nonneg _) (mul_nonneg hκ (sub_nonneg.2 h0t))
    have hcore := gronwall_integral_inequality_forward (u := fun s => ‖v s‖) (ρ := ρ)
      (a := t0) (b := t) (c := ‖v t0‖ + κ * (t - t0)) h0t hc0 hcont
      (fun s hs => hρ_nonneg s (hIcc hs)) (fun s hs => norm_nonneg _) (hρ_int.mono_set hIcc) hbd
    have h1 := hcore t ⟨h0t, le_rfl⟩
    have hm := hmono ht0.1 h0t ht.2
    have hc : ‖v t0‖ + κ * (t - t0) ≤ ‖v t0‖ + κ * (b - a) := by
      have : κ * (t - t0) ≤ κ * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2, ht0.1]) hκ
      linarith
    calc ‖v t‖ ≤ _ := h1
      _ ≤ (‖v t0‖ + κ * (b - a)) * exp (∫ s in a..b, ρ s) :=
          mul_le_mul hc (Real.exp_le_exp.2 hm.2) (Real.exp_pos _).le
            (add_nonneg (norm_nonneg _) hκab)
  · have hIcc : Icc t t0 ⊆ Icc a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans ht0.2⟩
    have hAC_K : ACOnInterval v (Icc t t0) := hAC.mono hIcc
    have hcont : ContinuousOn (fun s => ‖v s‖) (Icc t t0) :=
      (ac_implies_continuous v (Icc t t0) hAC_K).norm
    have hbd : ∀ s ∈ Icc t t0, ‖v s‖ ≤ (‖v t0‖ + κ * (t0 - t)) + (∫ u in s..t0, ρ u * ‖v u‖) := by
      intro s hs
      have hsub := norm_sub_le_integral_of_deriv_bound_inhom hab hAC hρ_nonneg hρ_int hκ
        h_deriv_bound (hIcc hs) (hIcc (right_mem_Icc.mpr ht0')) hs.2
      have hκs : κ * (t0 - s) ≤ κ * (t0 - t) := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hκ
      have h2 : ‖v s - v t0‖ ≤ (∫ u in s..t0, ρ u * ‖v u‖) + κ * (t0 - s) := by
        rw [norm_sub_rev]; exact hsub
      calc ‖v s‖ = ‖v t0 + (v s - v t0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v t0‖ + ‖v s - v t0‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hc0 : 0 ≤ ‖v t0‖ + κ * (t0 - t) :=
      add_nonneg (norm_nonneg _) (mul_nonneg hκ (sub_nonneg.2 ht0'))
    have hcore := gronwall_integral_inequality_backward (u := fun s => ‖v s‖) (ρ := ρ)
      (a := t) (b := t0) (c := ‖v t0‖ + κ * (t0 - t)) ht0' hc0 hcont
      (fun s hs => hρ_nonneg s (hIcc hs)) (fun s hs => norm_nonneg _) (hρ_int.mono_set hIcc) hbd
    have h1 := hcore t ⟨le_rfl, ht0'⟩
    have hm := hmono ht.1 ht0' ht0.2
    have hc : ‖v t0‖ + κ * (t0 - t) ≤ ‖v t0‖ + κ * (b - a) := by
      have : κ * (t0 - t) ≤ κ * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1, ht0.2]) hκ
      linarith
    calc ‖v t‖ ≤ _ := h1
      _ ≤ (‖v t0‖ + κ * (b - a)) * exp (∫ s in a..b, ρ s) :=
          mul_le_mul hc (Real.exp_le_exp.2 hm.2) (Real.exp_pos _).le
            (add_nonneg (norm_nonneg _) hκab)

/-- Gronwall (Lipschitz-dependence) estimate for two Carathéodory solutions on a compact interval
`[a,b]` when `f(t,·)` is `ρ(t)`-Lipschitz on `Ω_t` with `0 ≤ ρ ∈ L¹`:
`‖x t - y t‖ ≤ ‖x t0 - y t0‖ · exp (∫_a^b ρ)`.  In particular two solutions with the same value at
`t0` coincide on `[a,b]` (uniqueness on the interval `I = [a,b]`). -/
theorem solution_map_lipschitz_estimate {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) {a b t0 : ℝ} (hab : a ≤ b) (ht0 : t0 ∈ Icc a b)
    (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, (t, x) ∈ Ω → (t, y) ∈ Ω → ‖f (t, x) - f (t, y)‖ ≤ ρ t * ‖x - y‖)
    {x y : ℝ → (Fin n → ℝ)} (hx : IsCaratheodorySolution f Ω x (Icc a b))
    (hy : IsCaratheodorySolution f Ω y (Icc a b)) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ ‖x t0 - y t0‖ * exp (∫ s in a..b, ρ s) := by
  have hACv : ACOnInterval (fun t => x t - y t) (Icc a b) :=
    ACOnInterval.sub x y _ (hx.2.1 _ isCompact_Icc le_rfl) (hy.2.1 _ isCompact_Icc le_rfl)
  have hb : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ v', HasDerivAt (fun t => x t - y t) v' t →
      ‖v'‖ ≤ ρ t * ‖x t - y t‖ + 0 := by
    filter_upwards [hx.2.2, hy.2.2, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 v' hv'
    have := hv'.unique (h1.sub h2)
    rw [this, add_zero]
    exact hLip t h3 _ _ (hx.1 t h3) (hy.1 t h3)
  have := gronwall_differential_inhom hab hACv hρ_nonneg hρ_int (le_refl 0) hb ht0
  simpa using this

/-- **Pražák Theorem 18 (continuous dependence on the initial condition), Lipschitz-integrable
form.**

Hypotheses: `[a,b]` is a compact interval containing `t0`; for `t ∈ [a,b]` the map `f(t,·)` is
`ρ(t)`-Lipschitz between points of `Ω_t`, with `0 ≤ ρ ∈ L¹[a,b]`; and for every initial value `x0`
the function `φ x0` is a Carathéodory solution on `I = [a,b]` with `φ x0 t0 = x0`.  (Existence of
this family is a hypothesis; uniqueness on `I` is *derived* from Gronwall, not assumed.)

Conclusion: the solution map `(t, x0) ↦ φ x0 t` is Lipschitz in `x0`, uniformly in `t ∈ [a,b]`,
with constant `exp (∫_a^b ρ)`, and is jointly continuous on `[a,b] × ℝⁿ`.  The map `φ` is the
actual solution map (not a free function).  Openness of the maximal domain `D(φ)` for the
general (non-Lipschitz, local-uniqueness) case of Pražák's theorem is *not* covered here. -/
theorem solution_map_continuity {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) {a b t0 : ℝ} (hab : a ≤ b) (ht0 : t0 ∈ Icc a b)
    (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, (t, x) ∈ Ω → (t, y) ∈ Ω → ‖f (t, x) - f (t, y)‖ ≤ ρ t * ‖x - y‖)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (hφ : ∀ x0, IsCaratheodorySolution f Ω (φ x0) (Icc a b) ∧ φ x0 t0 = x0) :
    (∀ x0 y0, ∀ t ∈ Icc a b, ‖φ x0 t - φ y0 t‖ ≤ ‖x0 - y0‖ * exp (∫ s in a..b, ρ s)) ∧
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) => φ p.2 p.1) (Icc a b ×ˢ univ) := by
  have hest : ∀ x0 y0, ∀ t ∈ Icc a b, ‖φ x0 t - φ y0 t‖ ≤ ‖x0 - y0‖ * exp (∫ s in a..b, ρ s) := by
    intro x0 y0 t ht
    have := solution_map_lipschitz_estimate f Ω hab ht0 ρ hρ_nonneg hρ_int hLip (hφ x0).1
      (hφ y0).1 t ht
    rwa [(hφ x0).2, (hφ y0).2] at this
  refine ⟨hest, ?_⟩
  set C := exp (∫ s in a..b, ρ s) with hC
  have hCpos : 0 < C := Real.exp_pos _
  have hcontt : ∀ x0, ContinuousOn (φ x0) (Icc a b) := fun x0 =>
    ac_implies_continuous _ _ ((hφ x0).1.2.1 _ isCompact_Icc le_rfl)
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.1 (hcontt x t ht) (ε / 2) (by linarith)
  refine ⟨min δ1 (ε / 2 / C), lt_min hδ1 (by positivity), ?_⟩
  rintro ⟨s, y⟩ ⟨hs, -⟩ hd
  have hd' := hd
  rw [Prod.dist_eq, max_lt_iff] at hd'
  obtain ⟨hds, hdy⟩ := hd'
  have e1 : dist (φ x s) (φ x t) < ε / 2 := h1 hs (lt_of_lt_of_le hds (min_le_left _ _))
  have hyx : ‖y - x‖ < ε / 2 / C := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hdy (min_le_right _ _)
  have e2 : ‖φ y s - φ x s‖ < ε / 2 := by
    have := hest y x s hs
    have h3 : ‖y - x‖ * C < ε / 2 := by
      calc ‖y - x‖ * C < ε / 2 / C * C := mul_lt_mul_of_pos_right hyx hCpos
        _ = ε / 2 := by field_simp
    linarith
  show dist (φ y s) (φ x t) < ε
  calc dist (φ y s) (φ x t) ≤ dist (φ y s) (φ x s) + dist (φ x s) (φ x t) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_eq_norm]; exact add_lt_add e2 e1
    _ = ε := by ring

/-- **Pražák Theorem 20 (first variation equation), directional-derivative form.**

Hypotheses: as in `solution_map_continuity` with `Ω = [a,b] × ℝⁿ` (so `f(t,·)` is globally
`ρ(t)`-Lipschitz, `0 ≤ ρ ∈ L¹[a,b]`), and `φ x0` is the solution through `(t0, x0)` on `[a,b]`
for every `x0`.  Fix the reference solution `x̃ = φ x0` and a direction `w`.  Assume
* (`hunif`) `f(τ,·)` is differentiable at `x̃ τ` with derivative `A τ = D_x f(τ, x̃ τ)`
  (`fderiv`), *uniformly in `τ ∈ [a,b]`*: for every `ε > 0` there is `η > 0` such that
  `‖f(τ,y) - f(τ,x̃ τ) - A τ (y - x̃ τ)‖ ≤ ε ‖y - x̃ τ‖` whenever `‖y - x̃ τ‖ < η`
  (this holds e.g. when `f ∈ C¹` in `x` with `D_x f` continuous on a compact set);
* `u` is a Carathéodory solution on `[a,b]` of the first variation equation
  `u' = D_x f(t, x̃ t) u`, `u t0 = w`.  (Existence of `u` is a hypothesis; it is not proved here
  because it requires the time-dependent linear existence theorem.)

Conclusion: for every `t ∈ [a,b]` the difference quotients of the solution map in direction `w`
converge to `u t`, i.e. `∂_w φ(t, t0, x0) = u(t)`. -/
theorem first_variation_equation_differentiability {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) {a b t0 : ℝ} (hab : a ≤ b) (ht0 : t0 ∈ Icc a b)
    (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖f (t, x) - f (t, y)‖ ≤ ρ t * ‖x - y‖)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (hφ : ∀ x0, IsCaratheodorySolution f (Icc a b ×ˢ univ) (φ x0) (Icc a b) ∧ φ x0 t0 = x0)
    (x0 w : Fin n → ℝ)
    (hunif : ∀ ε > 0, ∃ η > 0, ∀ τ ∈ Icc a b, ∀ y, ‖y - φ x0 τ‖ < η →
      ‖f (τ, y) - f (τ, φ x0 τ) - fderiv ℝ (fun z => f (τ, z)) (φ x0 τ) (y - φ x0 τ)‖
        ≤ ε * ‖y - φ x0 τ‖)
    (u : ℝ → (Fin n → ℝ))
    (hu : IsCaratheodorySolution
        (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ (fun z => f (p.1, z)) (φ x0 p.1) p.2)
        (Icc a b ×ˢ univ) u (Icc a b) ∧ u t0 = w) :
    ∀ t ∈ Icc a b,
      Tendsto (fun s : ℝ => s⁻¹ • (φ (x0 + s • w) t - φ x0 t)) (𝓝[≠] 0) (𝓝 (u t)) := by
  intro t ht
  set C := exp (∫ s in a..b, ρ s) with hC
  have hCpos : 0 < C := Real.exp_pos _
  have hLip' : ∀ t ∈ Icc a b, ∀ x y, (t, x) ∈ Icc a b ×ˢ (univ : Set (Fin n → ℝ)) →
      (t, y) ∈ Icc a b ×ˢ (univ : Set (Fin n → ℝ)) → ‖f (t, x) - f (t, y)‖ ≤ ρ t * ‖x - y‖ :=
    fun t ht x y _ _ => hLip t ht x y
  set A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun τ => fderiv ℝ (fun z => f (τ, z)) (φ x0 τ) with hA
  have hAnorm : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ ρ τ := by
    intro τ hτ
    refine norm_fderiv_le_of_lip' ℝ (hρ_nonneg τ hτ) (Filter.Eventually.of_forall fun y => ?_)
    exact hLip τ hτ y _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K : ℝ := (‖w‖ + 1) * C * C * (b - a + 1) with hK
  have hKpos : 0 < K := by
    have : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨η, hη, hηprop⟩ := hunif (ε / (2 * K)) (by positivity)
  refine ⟨η / ((‖w‖ + 1) * C), by positivity, ?_⟩
  intro s hs0 hs
  have hs0' : s ≠ 0 := hs0
  have hsabs : |s| < η / ((‖w‖ + 1) * C) := by simpa [Real.dist_eq] using hs
  have hspos : 0 < |s| := abs_pos.2 hs0'
  set ε1 : ℝ := ε / (2 * K) with hε1
  have hε1pos : 0 < ε1 := by positivity
  set xs := φ (x0 + s • w) with hxs
  set xt := φ x0 with hxt
  -- Lipschitz bound on the difference of the two solutions
  have hdiff : ∀ τ ∈ Icc a b, ‖xs τ - xt τ‖ ≤ |s| * ‖w‖ * C := by
    intro τ hτ
    have := solution_map_lipschitz_estimate f (Icc a b ×ˢ univ) hab ht0 ρ hρ_nonneg hρ_int hLip'
      (hφ (x0 + s • w)).1 (hφ x0).1 τ hτ
    rw [(hφ (x0 + s • w)).2, (hφ x0).2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
    exact this
  have hsw : |s| * ‖w‖ * C < η := by
    have h1 : |s| * ((‖w‖ + 1) * C) < η := by
      have := mul_lt_mul_of_pos_right hsabs (by positivity : 0 < (‖w‖ + 1) * C)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : |s| * ‖w‖ * C ≤ |s| * ((‖w‖ + 1) * C) := by
      have : 0 ≤ |s| * C := by positivity
      nlinarith
    linarith
  set κ : ℝ := ε1 * (|s| * ‖w‖ * C) with hκ
  have hκnn : 0 ≤ κ := by positivity
  -- the remainder
  set R : ℝ → (Fin n → ℝ) := fun τ => xs τ - xt τ - s • u τ with hR
  have hACR : ACOnInterval R (Icc a b) := by
    refine ACOnInterval.sub _ _ _ (ACOnInterval.sub _ _ _ ?_ ?_) (acOnInterval_smul s _ _ ?_)
    · exact (hφ (x0 + s • w)).1.2.1 _ isCompact_Icc le_rfl
    · exact (hφ x0).1.2.1 _ isCompact_Icc le_rfl
    · exact hu.1.2.1 _ isCompact_Icc le_rfl
  have hR0 : R t0 = 0 := by
    simp only [hR, hxs, hxt, (hφ (x0 + s • w)).2, (hφ x0).2, hu.2]
    abel
  have hbound : ∀ᵐ τ ∂(volume.restrict (Icc a b)), ∀ v', HasDerivAt R v' τ →
      ‖v'‖ ≤ ρ τ * ‖R τ‖ + κ := by
    filter_upwards [(hφ (x0 + s • w)).1.2.2, (hφ x0).1.2.2, hu.1.2.2,
      ae_restrict_mem measurableSet_Icc] with τ h1 h2 h3 hτ v' hv'
    have h3' : HasDerivAt u (A τ (u τ)) τ := h3
    have hd := (h1.sub h2).sub (h3'.const_smul s)
    have hveq : v' = f (τ, xs τ) - f (τ, xt τ) - s • A τ (u τ) := hv'.unique hd
    have hsplit : v' = A τ (R τ) + (f (τ, xs τ) - f (τ, xt τ) - A τ (xs τ - xt τ)) := by
      rw [hveq]
      simp only [hR, map_sub, map_smul]
      abel
    have hAR : ‖A τ (R τ)‖ ≤ ρ τ * ‖R τ‖ :=
      (A τ).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hAnorm τ hτ) (norm_nonneg _))
    have hxdiff := hdiff τ hτ
    have herr := hηprop τ hτ (xs τ) (lt_of_le_of_lt hxdiff hsw)
    have herr' : ‖f (τ, xs τ) - f (τ, xt τ) - A τ (xs τ - xt τ)‖ ≤ κ := by
      calc _ ≤ ε1 * ‖xs τ - xt τ‖ := herr
        _ ≤ ε1 * (|s| * ‖w‖ * C) := mul_le_mul_of_nonneg_left hxdiff hε1pos.le
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hAR herr')
  have hG := gronwall_differential_inhom hab hACR hρ_nonneg hρ_int hκnn hbound ht0 t ht
  rw [hR0, norm_zero, zero_add] at hG
  -- conclude
  have hq : s⁻¹ • (xs t - xt t) - u t = s⁻¹ • R t := by
    simp only [hR, smul_sub, smul_smul, inv_mul_cancel₀ hs0', one_smul]
  have hRbd : ‖R t‖ ≤ |s| * (ε / 2) := by
    have h1 : κ * (b - a) * C = |s| * (ε1 * ‖w‖ * C * C * (b - a)) := by
      simp only [hκ]; ring
    have h2 : ε1 * ‖w‖ * C * C * (b - a) ≤ ε1 * K := by
      have : ‖w‖ * C * C * (b - a) ≤ K := by
        simp only [hK]
        have : 0 ≤ C * C := by positivity
        nlinarith [norm_nonneg w, mul_nonneg this (norm_nonneg w)]
      nlinarith
    have h3 : ε1 * K = ε / 2 := by simp only [hε1]; field_simp
    calc ‖R t‖ ≤ κ * (b - a) * C := hG
      _ = |s| * (ε1 * ‖w‖ * C * C * (b - a)) := h1
      _ ≤ |s| * (ε / 2) := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hspos.le
  rw [dist_eq_norm, hq, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |s|⁻¹ * ‖R t‖ ≤ |s|⁻¹ * (|s| * (ε / 2)) := mul_le_mul_of_nonneg_left hRbd (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end SteinGate
