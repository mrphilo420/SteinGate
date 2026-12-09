/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Uniqueness and Gronwall–Osgood Inequalities (Pražák 2024, Section 4)

This file formalizes Gronwall's inequality (Lemmas 11 & 12), generalized Lipschitz uniqueness (Theorem 13),
Osgood's uniqueness theorem (Theorem 14), and non-uniqueness under integral convergence (Proposition 15).

## Roadmap
* gronwall_integral_inequality — ✔ (signed forward/backward cores + absolute value)
* gronwall_differential_inequality — ✔
* caratheodory_generalized_lipschitz_uniqueness — ✔ (restated: per-cylinder local Lipschitz)
* osgood_uniqueness_theorem — ✔ (restated: Osgood bound `k·ω` added)
* osgood_nonuniqueness_counterexample — ✔ (restated: solution on `[0, T)`)
-/
import Mathlib
import SteinGate.Caratheodory.CaratheodoryConditions

namespace SteinGate

open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology ENNReal

/-- The difference of two absolutely continuous functions (in the ε-δ sense of `ACOnInterval`)
    is absolutely continuous. -/
lemma ACOnInterval.sub {n : ℕ} (x y : ℝ → (Fin n → ℝ)) (I : Set ℝ)
    (hx : ACOnInterval x I) (hy : ACOnInterval y I) :
    ACOnInterval (fun t => x t - y t) I := by
  intro ε hε
  rcases hx (ε / 2) (by linarith) with ⟨δ₁, hδ₁, h₁⟩
  rcases hy (ε / 2) (by linarith) with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro k a b hab hpair hlen
  have hlen₁ : (∑ i, (b i - a i)) < δ₁ := lt_of_lt_of_le hlen (min_le_left _ _)
  have hlen₂ : (∑ i, (b i - a i)) < δ₂ := lt_of_lt_of_le hlen (min_le_right _ _)
  calc
    (∑ i, ‖(x (b i) - y (b i)) - (x (a i) - y (a i))‖)
        ≤ (∑ i, (‖x (b i) - x (a i)‖ + ‖y (b i) - y (a i)‖)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : (x (b i) - y (b i)) - (x (a i) - y (a i)) =
              (x (b i) - x (a i)) - (y (b i) - y (a i)) := by abel
          rw [hsub]
          exact norm_sub_le _ _
    _ = (∑ i, ‖x (b i) - x (a i)‖) + (∑ i, ‖y (b i) - y (a i)‖) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ε / 2 + ε / 2 := add_le_add (h₁ k a b hab hpair hlen₁) (h₂ k a b hab hpair hlen₂)
    _ = ε := by ring

/-- Adding a constant preserves absolute continuity (in the ε-δ sense of `ACOnInterval`). -/
lemma ACOnInterval.add_const {n : ℕ} (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) (c : Fin n → ℝ)
    (hx : ACOnInterval x I) : ACOnInterval (fun t => x t + c) I := by
  intro ε hε
  rcases hx ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro k a b hab hpair hlen
  have hsum := h k a b hab hpair hlen
  calc
    (∑ i, ‖(x (b i) + c) - (x (a i) + c)‖) = (∑ i, ‖x (b i) - x (a i)‖) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : (x (b i) + c) - (x (a i) + c) = x (b i) - x (a i) := by abel
      rw [hsub]
    _ ≤ ε := hsum

/-- Absolute continuity (in the ε-δ sense of `ACOnInterval`) restricts to subsets. -/
lemma ACOnInterval.mono {n : ℕ} {x : ℝ → (Fin n → ℝ)} {I J : Set ℝ} (hx : ACOnInterval x I)
    (hJI : J ⊆ I) : ACOnInterval x J := by
  intro ε hε
  rcases hx ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun k a b hab hpair hlen => h k a b ?_ hpair hlen⟩
  intro i
  exact ⟨hJI (hab i).1, hJI (hab i).2.1, (hab i).2.2⟩

/-- The exponential of an absolutely continuous function is absolutely continuous:
    `exp` is locally Lipschitz and `g` is bounded on `uIcc a b`. -/
lemma exp_comp_absolutelyContinuousOnInterval {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (g x)) a b := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  have hmap : MapsTo g (uIcc a b) (Icc (-C) C) := by
    intro x hx
    have hnorm := hC x hx
    rw [Real.norm_eq_abs] at hnorm
    exact abs_le.mp hnorm
  have hcd : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := by
    exact (contDiff_exp (n := ⊤)).contDiffOn.of_le (by simp)
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap hg

/-- The constant function is absolutely continuous. -/
lemma const_absolutelyContinuousOnInterval (c : ℝ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro E hE hlen
  simp [hε]

/-- Pražák Lemma 11, forward direction on a compact interval (`t ≥ a`): if
    `u(t) ≤ c + ∫ s in a..t, ρ(s)·u(s)` for all `t ∈ [a, b]` with `u, ρ ≥ 0` and `ρ ∈ L¹`,
    then `u(t) ≤ c·exp(∫ s in a..t, ρ s)`. -/
lemma gronwall_integral_inequality_forward {u ρ : ℝ → ℝ} {a b c : ℝ} (_hab : a ≤ b) (_hc : 0 ≤ c)
    (h_cont : ContinuousOn u (Icc a b)) (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (_hu_nonneg : ∀ t ∈ Icc a b, 0 ≤ u t) (hρ_int : IntegrableOn ρ (Icc a b))
    (h_bound : ∀ t ∈ Icc a b, u t ≤ c + (∫ s in a..t, ρ s * u s)) :
    ∀ t ∈ Icc a b, u t ≤ c * exp (∫ s in a..t, ρ s) := by
  intro t ht
  have habt : a ≤ t := ht.1
  have hIcc_sub : Icc a t ⊆ Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have huIcc_sub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le habt]
    exact hIcc_sub
  have hρ_ii : IntervalIntegrable ρ volume a t := by
    rw [intervalIntegrable_iff]
    exact hρ_int.mono_set (uIoc_subset_uIcc.trans huIcc_sub)
  have hρu_ii : IntervalIntegrable (fun s => ρ s * u s) volume a t :=
    hρ_ii.mul_continuousOn (h_cont.mono huIcc_sub)
  let Φ : ℝ → ℝ := fun s => c + (∫ v in a..s, ρ v * u v)
  let R : ℝ → ℝ := fun s => ∫ v in a..s, ρ v
  let E : ℝ → ℝ := fun s => exp (-R s)
  let G : ℝ → ℝ := fun s => Φ s * E s
  have hF_ac : AbsolutelyContinuousOnInterval (fun s => ∫ v in a..s, ρ v * u v) a t :=
    hρu_ii.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    AbsolutelyContinuousOnInterval.add (const_absolutelyContinuousOnInterval c a t) hF_ac
  have hR_ac : AbsolutelyContinuousOnInterval R a t :=
    hρ_ii.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hE_ac : AbsolutelyContinuousOnInterval E a t :=
    exp_comp_absolutelyContinuousOnInterval (AbsolutelyContinuousOnInterval.neg hR_ac)
  have hG_ac : AbsolutelyContinuousOnInterval G a t :=
    AbsolutelyContinuousOnInterval.mul hΦ_ac hE_ac
  have hLDT_ρu : ∀ᵐ x, x ∈ uIcc a t → ∀ c' ∈ uIcc a t,
      HasDerivAt (fun x => ∫ v in c'..x, ρ v * u v) (ρ x * u x) x :=
    hρu_ii.ae_hasDerivAt_integral
  have hLDT_ρ : ∀ᵐ x, x ∈ uIcc a t → ∀ c' ∈ uIcc a t,
      HasDerivAt (fun x => ∫ v in c'..x, ρ v) (ρ x) x :=
    hρ_ii.ae_hasDerivAt_integral
  have hΦ_deriv : ∀ᵐ x, x ∈ uIcc a t → HasDerivAt Φ (ρ x * u x) x := by
    filter_upwards [hLDT_ρu] with x hx hxmem
    exact HasDerivAt.const_add c (hx hxmem a (by simp))
  have hR_deriv : ∀ᵐ x, x ∈ uIcc a t → HasDerivAt R (ρ x) x := by
    filter_upwards [hLDT_ρ] with x hx hxmem
    exact hx hxmem a (by simp)
  have hE_deriv : ∀ᵐ x, x ∈ uIcc a t → HasDerivAt E (exp (-R x) * (-(ρ x))) x := by
    filter_upwards [hR_deriv] with x hx hxmem
    exact (hasDerivAt_exp (-R x)).comp x (HasDerivAt.neg (hx hxmem))
  have hG_deriv : ∀ᵐ x, x ∈ uIcc a t →
      HasDerivAt G (ρ x * u x * E x + Φ x * (exp (-R x) * (-(ρ x)))) x := by
    filter_upwards [hΦ_deriv, hE_deriv] with x hΦx hEx hxmem
    exact HasDerivAt.mul (hΦx hxmem) (hEx hxmem)
  have hG_deriv_nonpos : ∀ᵐ x, x ∈ uIcc a t → deriv G x ≤ 0 := by
    filter_upwards [hG_deriv] with x hx hxmem
    rw [HasDerivAt.deriv (hx hxmem)]
    have hρx : 0 ≤ ρ x := hρ_nonneg x (huIcc_sub hxmem)
    have huΦ : u x - Φ x ≤ 0 := by
      simpa [Φ] using h_bound x (huIcc_sub hxmem)
    have hle0 : ρ x * exp (-R x) * (u x - Φ x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρx (exp_nonneg _)) huΦ
    have heq : ρ x * u x * E x + Φ x * (exp (-R x) * (-(ρ x))) =
        ρ x * exp (-R x) * (u x - Φ x) := by
      simp only [E]
      ring
    rw [heq]
    exact hle0
  have hG_ftc : (∫ x in a..t, deriv G x) = G t - G a := hG_ac.integral_deriv_eq_sub
  have h_int_nonpos : (∫ x in a..t, deriv G x) ≤ 0 := by
    have hng : 0 ≤ᵐ[volume.restrict (Icc a t)] (fun x => -deriv G x) := by
      change ∀ᵐ x ∂(volume.restrict (Icc a t)), 0 ≤ -deriv G x
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hG_deriv_nonpos] with x hx hxmem
      exact neg_nonneg.mpr (hx (by simpa [uIcc_of_le habt] using hxmem))
    have hint := intervalIntegral.integral_nonneg_of_ae_restrict habt hng
    have hint' : 0 ≤ - (∫ x in a..t, deriv G x) := by
      simpa [intervalIntegral.integral_neg] using hint
    linarith
  have hG_le : G t ≤ c := by
    have hstep : G t - G a ≤ 0 := by
      rw [← hG_ftc]
      exact h_int_nonpos
    have hGa : G a = c := by
      simp [G, Φ, E, R]
    nlinarith
  have hΦ_le : Φ t ≤ c * exp (R t) := by
    have hEE : E t * exp (R t) = 1 := by
      rw [← exp_add]
      simp
    have hstep := mul_le_mul_of_nonneg_right hG_le (exp_nonneg (R t))
    have hLHS : G t * exp (R t) = Φ t := by
      simp [G, mul_assoc, hEE, mul_one]
    rwa [hLHS] at hstep
  have hu_le : u t ≤ Φ t := by
    simpa [Φ] using h_bound t ht
  simpa [R] using le_trans hu_le hΦ_le

/-- Pražák Lemma 11, backward direction on a compact interval (`t ≤ b`): if
    `u(t) ≤ c + ∫ s in t..b, ρ(s)·u(s)` for all `t ∈ [a, b]` with `u, ρ ≥ 0` and `ρ ∈ L¹`,
    then `u(t) ≤ c·exp(∫ s in t..b, ρ s)`. -/
lemma gronwall_integral_inequality_backward {u ρ : ℝ → ℝ} {a b c : ℝ} (_hab : a ≤ b) (_hc : 0 ≤ c)
    (h_cont : ContinuousOn u (Icc a b)) (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (_hu_nonneg : ∀ t ∈ Icc a b, 0 ≤ u t) (hρ_int : IntegrableOn ρ (Icc a b))
    (h_bound : ∀ t ∈ Icc a b, u t ≤ c + (∫ s in t..b, ρ s * u s)) :
    ∀ t ∈ Icc a b, u t ≤ c * exp (∫ s in t..b, ρ s) := by
  intro t ht
  have htb : t ≤ b := ht.2
  have hIcc_sub : Icc t b ⊆ Icc a b := fun s hs => ⟨le_trans ht.1 hs.1, hs.2⟩
  have huIcc_sub : uIcc t b ⊆ Icc a b := by
    rw [uIcc_of_le htb]
    exact hIcc_sub
  have hρ_ii : IntervalIntegrable ρ volume t b := by
    rw [intervalIntegrable_iff]
    exact hρ_int.mono_set (uIoc_subset_uIcc.trans huIcc_sub)
  have hρu_ii : IntervalIntegrable (fun s => ρ s * u s) volume t b :=
    hρ_ii.mul_continuousOn (h_cont.mono huIcc_sub)
  let Ψ : ℝ → ℝ := fun s => c - (∫ v in b..s, ρ v * u v)
  let Rt : ℝ → ℝ := fun s => ∫ v in b..s, ρ v
  let E : ℝ → ℝ := fun s => exp (Rt s - Rt b)
  let G : ℝ → ℝ := fun s => Ψ s * E s
  have hFb_ac : AbsolutelyContinuousOnInterval (fun s => ∫ v in b..s, ρ v * u v) t b :=
    hρu_ii.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ t b :=
    AbsolutelyContinuousOnInterval.sub (const_absolutelyContinuousOnInterval c t b) hFb_ac
  have hRt_ac : AbsolutelyContinuousOnInterval Rt t b :=
    hρ_ii.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)
  have hRtb_ac : AbsolutelyContinuousOnInterval (fun s => Rt b) t b :=
    const_absolutelyContinuousOnInterval (Rt b) t b
  have hE_ac : AbsolutelyContinuousOnInterval E t b :=
    exp_comp_absolutelyContinuousOnInterval
      (AbsolutelyContinuousOnInterval.sub hRt_ac hRtb_ac)
  have hG_ac : AbsolutelyContinuousOnInterval G t b :=
    AbsolutelyContinuousOnInterval.mul hΨ_ac hE_ac
  have hLDT_ρu : ∀ᵐ x, x ∈ uIcc t b → ∀ c' ∈ uIcc t b,
      HasDerivAt (fun x => ∫ v in c'..x, ρ v * u v) (ρ x * u x) x :=
    hρu_ii.ae_hasDerivAt_integral
  have hLDT_ρ : ∀ᵐ x, x ∈ uIcc t b → ∀ c' ∈ uIcc t b,
      HasDerivAt (fun x => ∫ v in c'..x, ρ v) (ρ x) x :=
    hρ_ii.ae_hasDerivAt_integral
  have hΨ_deriv : ∀ᵐ x, x ∈ uIcc t b → HasDerivAt Ψ (-(ρ x * u x)) x := by
    filter_upwards [hLDT_ρu] with x hx hxmem
    have hF : HasDerivAt (fun x => ∫ v in b..x, ρ v * u v) (ρ x * u x) x :=
      hx hxmem b (by simp)
    exact HasDerivAt.const_sub c hF
  have hRt_deriv : ∀ᵐ x, x ∈ uIcc t b → HasDerivAt Rt (ρ x) x := by
    filter_upwards [hLDT_ρ] with x hx hxmem
    exact hx hxmem b (by simp)
  have hE_deriv_ae : ∀ᵐ x, x ∈ uIcc t b → HasDerivAt E (exp (Rt x - Rt b) * (ρ x)) x := by
    filter_upwards [hRt_deriv] with x hx hxmem
    have h1 : HasDerivAt (fun s => Rt s - Rt b) (ρ x) x :=
      HasDerivAt.sub_const (Rt b) (hx hxmem)
    exact (hasDerivAt_exp (Rt x - Rt b)).comp x h1
  have hG_deriv : ∀ᵐ x, x ∈ uIcc t b →
      HasDerivAt G (-(ρ x * u x) * E x + Ψ x * (exp (Rt x - Rt b) * (ρ x))) x := by
    filter_upwards [hΨ_deriv, hE_deriv_ae] with x hΨx hEx hxmem
    exact HasDerivAt.mul (hΨx hxmem) (hEx hxmem)
  have hG_deriv_nonneg : ∀ᵐ x, x ∈ uIcc t b → 0 ≤ deriv G x := by
    filter_upwards [hG_deriv] with x hx hxmem
    rw [HasDerivAt.deriv (hx hxmem)]
    have hρx : 0 ≤ ρ x := hρ_nonneg x (huIcc_sub hxmem)
    have hΨu : 0 ≤ Ψ x - u x := by
      have hb := h_bound x (huIcc_sub hxmem)
      rw [intervalIntegral.integral_symm] at hb
      have hle : u x ≤ Ψ x := by simpa [Ψ, sub_eq_add_neg] using hb
      linarith
    have hge0 : 0 ≤ ρ x * exp (Rt x - Rt b) * (Ψ x - u x) :=
      mul_nonneg (mul_nonneg hρx (exp_nonneg _)) hΨu
    have heq : -(ρ x * u x) * E x + Ψ x * (exp (Rt x - Rt b) * (ρ x)) =
        ρ x * exp (Rt x - Rt b) * (Ψ x - u x) := by
      simp only [E]
      ring
    rw [heq]
    exact hge0
  have hG_ftc : (∫ x in t..b, deriv G x) = G b - G t := hG_ac.integral_deriv_eq_sub
  have h_int_nonneg : 0 ≤ (∫ x in t..b, deriv G x) := by
    have hng : 0 ≤ᵐ[volume.restrict (Icc t b)] (fun x => deriv G x) := by
      change ∀ᵐ x ∂(volume.restrict (Icc t b)), 0 ≤ deriv G x
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hG_deriv_nonneg] with x hx hxmem
      exact hx (by simpa [uIcc_of_le htb] using hxmem)
    exact intervalIntegral.integral_nonneg_of_ae_restrict htb hng
  have hG_le : G t ≤ c := by
    have hstep : G b - G t ≥ 0 := by
      rw [← hG_ftc]
      exact h_int_nonneg
    have hGb : G b = c := by
      simp [G, Ψ, E, Rt]
    nlinarith
  have hΨ_le : Ψ t ≤ c * exp (Rt b - Rt t) := by
    have hEE : E t * exp (Rt b - Rt t) = 1 := by
      rw [← exp_add]
      simp
    have hstep := mul_le_mul_of_nonneg_right hG_le (exp_nonneg (Rt b - Rt t))
    have hLHS : G t * exp (Rt b - Rt t) = Ψ t := by
      simp [G, mul_assoc, hEE, mul_one]
    rwa [hLHS] at hstep
  have hu_le : u t ≤ Ψ t := by
    have hb := h_bound t ht
    rw [intervalIntegral.integral_symm] at hb
    simpa [Ψ, sub_eq_add_neg] using hb
  have hR : (∫ s in t..b, ρ s) = Rt b - Rt t := by
    rw [intervalIntegral.integral_symm]
    simp [Rt]
  simpa [hR] using le_trans hu_le hΨ_le

/-- Pražák Lemma 11 (Integral Gronwall Inequality):
    Let `u, ρ ≥ 0` on `I`, `u ∈ C(I)`, `ρ ∈ L¹(I)`, `t0 ∈ I`, `c ≥ 0` such that
    `u(t) ≤ c + ∫_{t0..t} ρ(s)u(s) ds` (signed interval integral) for all `t ∈ I`.
    Then `u(t) ≤ c * exp(|∫_{t0..t} ρ(s)| ds)`. -/
theorem gronwall_integral_inequality (u : ℝ → ℝ) (I : Set ℝ) (hI : OrdConnected I)
    (h_cont : ContinuousOn u I) (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t ∈ I, 0 ≤ ρ t)
    (hu_nonneg : ∀ t ∈ I, 0 ≤ u t) (hρ_int : IntegrableOn ρ I) (t0 : ℝ) (ht0 : t0 ∈ I)
    (c : ℝ) (hc : 0 ≤ c) (h_bound : ∀ t ∈ I, u t ≤ c + (∫ s in t0..t, ρ s * u s)) :
    ∀ t ∈ I, u t ≤ c * exp (|∫ s in t0..t, ρ s|) := by
  intro t ht
  rcases le_total t0 t with ht0t | htt0
  · have hIcc : Icc t0 t ⊆ I := by simpa [uIcc_of_le ht0t] using hI.uIcc_subset ht0 ht
    have hcore := gronwall_integral_inequality_forward (u := u) (ρ := ρ) (a := t0) (b := t) (c := c)
      ht0t hc (h_cont.mono hIcc) (fun s hs => hρ_nonneg s (hIcc hs))
      (fun s hs => hu_nonneg s (hIcc hs)) (hρ_int.mono_set hIcc)
      (fun s hs => h_bound s (hIcc hs))
    have hInt_nonneg : 0 ≤ (∫ s in t0..t, ρ s) := by
      refine intervalIntegral.integral_nonneg ht0t ?_
      intro s hs
      exact hρ_nonneg s (hIcc hs)
    have habs : |∫ s in t0..t, ρ s| = ∫ s in t0..t, ρ s := abs_of_nonneg hInt_nonneg
    simpa [habs] using hcore t ⟨ht0t, le_rfl⟩
  · have hIcc : Icc t t0 ⊆ I := by simpa [uIcc_of_le htt0] using hI.uIcc_subset ht ht0
    have hcore := gronwall_integral_inequality_backward (u := u) (ρ := ρ) (a := t) (b := t0) (c := c)
      htt0 hc (h_cont.mono hIcc) (fun s hs => hρ_nonneg s (hIcc hs))
      (fun s hs => hu_nonneg s (hIcc hs)) (hρ_int.mono_set hIcc)
      (fun s hs => by
        have hb := h_bound s (hIcc hs)
        have hX : 0 ≤ (∫ σ in s..t0, ρ σ * u σ) := by
          refine intervalIntegral.integral_nonneg hs.2 ?_
          intro σ hσ
          have hσ' : σ ∈ Icc t t0 := ⟨le_trans hs.1 hσ.1, hσ.2⟩
          exact mul_nonneg (hρ_nonneg σ (hIcc hσ')) (hu_nonneg σ (hIcc hσ'))
        rw [intervalIntegral.integral_symm] at hb
        linarith)
    have hInt_nonneg' : 0 ≤ (∫ s in t..t0, ρ s) := by
      refine intervalIntegral.integral_nonneg htt0 ?_
      intro s hs
      exact hρ_nonneg s (hIcc hs)
    have habs : |∫ s in t0..t, ρ s| = ∫ s in t..t0, ρ s := by
      rw [intervalIntegral.integral_symm]
      simpa using abs_of_nonneg hInt_nonneg'
    simpa [habs] using hcore t ⟨le_rfl, htt0⟩
/-- The derivative of the norm is bounded by the norm of the derivative. -/
lemma norm_hasDerivAt_le {n : ℕ} {v : ℝ → (Fin n → ℝ)} {v' : Fin n → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) {w' : ℝ} (hw : HasDerivAt (fun s => ‖v s‖) w' t) :
    w' ≤ ‖v'‖ := by
  have h1 : Tendsto (fun s => s⁻¹ * (‖v (t + s)‖ - ‖v t‖)) (𝓝[>] (0 : ℝ)) (𝓝 w') := by
    simpa [smul_eq_mul] using hw.tendsto_slope_zero_right
  have h2 : Tendsto (fun s => ‖s⁻¹ • (v (t + s) - v t)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖v'‖) :=
    hv.tendsto_slope_zero_right.norm
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  change ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (‖v (t + s)‖ - ‖v t‖) ≤ ‖s⁻¹ • (v (t + s) - v t)‖
  rw [eventually_nhdsWithin_iff]
  refine Eventually.of_forall fun s hs => ?_
  have hs' : 0 < s := hs
  have h1' : ‖v (t + s)‖ - ‖v t‖ ≤ ‖v (t + s) - v t‖ := norm_sub_norm_le _ _
  have h2' : ‖s⁻¹ • (v (t + s) - v t)‖ = s⁻¹ * ‖v (t + s) - v t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs')]
  rw [h2']
  exact mul_le_mul_of_nonneg_left h1' (le_of_lt (inv_pos.mpr hs'))

/-- A vector-valued `ACOnInterval` function is differentiable a.e. -/
lemma ae_differentiableAt_of_acOnInterval {n : ℕ} {v : ℝ → (Fin n → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hAC : ACOnInterval v (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ v t := by
  have hvec : AbsolutelyContinuousOnInterval v a b :=
    ACOnInterval_implies_absolutelyContinuousOnInterval v (Icc a b) ordConnected_Icc hAC a b
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hk : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ (fun t => v t k) t := by
    intro k
    have h1 : ∀ᵐ t ∂(volume.restrict (uIcc a b)), DifferentiableAt ℝ (fun t => v t k) t :=
      (ae_restrict_iff' measurableSet_uIcc).mpr
        ((absolutelyContinuousOnInterval_apply v a b hvec k).ae_differentiableAt)
    rwa [uIcc_of_le hab] at h1
  have hall : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ k, DifferentiableAt ℝ (fun t => v t k) t :=
    Filter.eventually_all.mpr hk
  filter_upwards [hall] with t ht
  exact differentiableAt_pi.mpr ht

/-- If `v` is `ACOnInterval` on `[a, b]` with a.e. derivative bound `‖v'‖ ≤ ρ·‖v‖`, then for
    `s1 ≤ s2` in `[a, b]`, `‖v s2 - v s1‖ ≤ ∫ u in s1..s2, ρ u * ‖v u‖`. -/
lemma norm_sub_le_integral_of_deriv_bound {n : ℕ} {v : ℝ → (Fin n → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hAC : ACOnInterval v (Icc a b)) {ρ : ℝ → ℝ} (hρ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hρ_int : IntegrableOn ρ (Icc a b))
    (h_deriv_bound : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ v', HasDerivAt v v' t → ‖v'‖ ≤ ρ t * ‖v t‖)
    {s1 s2 : ℝ} (hs1 : s1 ∈ Icc a b) (hs2 : s2 ∈ Icc a b) (h12 : s1 ≤ s2) :
    ‖v s2 - v s1‖ ≤ (∫ u in s1..s2, ρ u * ‖v u‖) := by
  have hsub : Icc s1 s2 ⊆ Icc a b := fun r hr => ⟨le_trans hs1.1 hr.1, le_trans hr.2 hs2.2⟩
  have hAC_K : ACOnInterval v (Icc s1 s2) := hAC.mono hsub
  have hvec_K : AbsolutelyContinuousOnInterval v s1 s2 :=
    ACOnInterval_implies_absolutelyContinuousOnInterval v (Icc s1 s2) ordConnected_Icc hAC_K
      s1 s2 (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
  have hv_diff : ∀ᵐ t ∂(volume.restrict (Icc s1 s2)), DifferentiableAt ℝ v t :=
    (ae_restrict_of_ae_restrict_of_subset hsub) (ae_differentiableAt_of_acOnInterval hab hAC)
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Icc s1 s2)), ‖deriv v t‖ ≤ ρ t * ‖v t‖ := by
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
  have hint_nonneg : 0 ≤ (∫ u in s1..s2, ρ u * ‖v u‖) :=
    intervalIntegral.integral_nonneg h12
      (fun u hu => mul_nonneg (hρ_nonneg u (hsub hu)) (norm_nonneg _))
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
    _ ≤ ∫ u in s1..s2, ρ u * ‖v u‖ := by
        refine intervalIntegral.integral_mono_ae_restrict h12 (hcomp.intervalIntegrable_deriv.norm)
          hρv_ii ?_
        filter_upwards [hderiv_ae, hv_diff] with u hb hd
        have hdpi : ∀ i, DifferentiableAt ℝ (fun t => v t i) u := fun i => (differentiableAt_pi.mp hd) i
        have hderiv_eq : deriv (fun t => v t k) u = (deriv v u) k :=
          (congr_fun (deriv_pi hdpi) k).symm
        rw [hderiv_eq]
        calc ‖(deriv v u) k‖ ≤ ‖deriv v u‖ := norm_le_pi_norm _ k
          _ ≤ ρ u * ‖v u‖ := hb

/-- Pražák Lemma 12 (Differential Gronwall Inequality):
    Let `v ∈ AC(I)`, `ρ ∈ L¹(I)` non-negative, with `|v'(t)| ≤ ρ(t) * |v(t)|` for a.e. `t ∈ I`.
    Then `|v(t)| ≤ |v(t0)| * exp(|∫ s in t0..t, ρ(s)|)` for all `t0, t ∈ I`. -/
theorem gronwall_differential_inequality {n : ℕ} (v : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I)
    (hAC : ACOnInterval v I) (ρ : ℝ → ℝ) (hρ_nonneg : ∀ t ∈ I, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ I)
    (h_deriv_bound : ∀ᵐ t ∂(volume.restrict I), ∀ (v' : Fin n → ℝ), HasDerivAt v v' t → ‖v'‖ ≤ ρ t * ‖v t‖)
    (t0 : ℝ) (ht0 : t0 ∈ I) :
    ∀ t ∈ I, ‖v t‖ ≤ ‖v t0‖ * exp (|∫ s in t0..t, ρ s|) := by
  intro t ht
  rcases le_total t0 t with ht0t | htt0
  · have hIcc : Icc t0 t ⊆ I := by simpa [uIcc_of_le ht0t] using hI.uIcc_subset ht0 ht
    have hAC_K : ACOnInterval v (Icc t0 t) := hAC.mono hIcc
    have hcont : ContinuousOn (fun s => ‖v s‖) (Icc t0 t) :=
      (ac_implies_continuous v (Icc t0 t) hAC_K).norm
    have hbd : ∀ s ∈ Icc t0 t, ‖v s‖ ≤ ‖v t0‖ + (∫ u in t0..s, ρ u * ‖v u‖) := by
      intro s hs
      have hsub := norm_sub_le_integral_of_deriv_bound ht0t hAC_K
        (fun u hu => hρ_nonneg u (hIcc hu)) (hρ_int.mono_set hIcc)
        ((ae_restrict_of_ae_restrict_of_subset hIcc) h_deriv_bound)
        (left_mem_Icc.mpr ht0t) hs hs.1
      calc ‖v s‖ = ‖v t0 + (v s - v t0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v t0‖ + ‖v s - v t0‖ := norm_add_le _ _
        _ ≤ ‖v t0‖ + (∫ u in t0..s, ρ u * ‖v u‖) := add_le_add le_rfl hsub
    have hcore := gronwall_integral_inequality_forward (u := fun s => ‖v s‖) (ρ := ρ)
      (a := t0) (b := t) (c := ‖v t0‖) ht0t (norm_nonneg _) hcont
      (fun s hs => hρ_nonneg s (hIcc hs)) (fun s hs => norm_nonneg _) (hρ_int.mono_set hIcc) hbd
    have hInt_nonneg : 0 ≤ (∫ s in t0..t, ρ s) := by
      refine intervalIntegral.integral_nonneg ht0t ?_
      intro s hs
      exact hρ_nonneg s (hIcc hs)
    have habs : |∫ s in t0..t, ρ s| = ∫ s in t0..t, ρ s := abs_of_nonneg hInt_nonneg
    simpa [habs] using hcore t ⟨ht0t, le_rfl⟩
  · have hIcc : Icc t t0 ⊆ I := by simpa [uIcc_of_le htt0] using hI.uIcc_subset ht ht0
    have hAC_K : ACOnInterval v (Icc t t0) := hAC.mono hIcc
    have hcont : ContinuousOn (fun s => ‖v s‖) (Icc t t0) :=
      (ac_implies_continuous v (Icc t t0) hAC_K).norm
    have hbd : ∀ s ∈ Icc t t0, ‖v s‖ ≤ ‖v t0‖ + (∫ u in s..t0, ρ u * ‖v u‖) := by
      intro s hs
      have hsub := norm_sub_le_integral_of_deriv_bound htt0 hAC_K
        (fun u hu => hρ_nonneg u (hIcc hu)) (hρ_int.mono_set hIcc)
        ((ae_restrict_of_ae_restrict_of_subset hIcc) h_deriv_bound)
        hs (right_mem_Icc.mpr htt0) hs.2
      have hsub' : ‖v s - v t0‖ ≤ (∫ u in s..t0, ρ u * ‖v u‖) := by
        rw [norm_sub_rev]
        exact hsub
      calc ‖v s‖ = ‖v t0 + (v s - v t0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v t0‖ + ‖v s - v t0‖ := norm_add_le _ _
        _ ≤ ‖v t0‖ + (∫ u in s..t0, ρ u * ‖v u‖) := add_le_add le_rfl hsub'
    have hcore := gronwall_integral_inequality_backward (u := fun s => ‖v s‖) (ρ := ρ)
      (a := t) (b := t0) (c := ‖v t0‖) htt0 (norm_nonneg _) hcont
      (fun s hs => hρ_nonneg s (hIcc hs)) (fun s hs => norm_nonneg _) (hρ_int.mono_set hIcc) hbd
    have hInt_nonneg' : 0 ≤ (∫ s in t..t0, ρ s) := by
      refine intervalIntegral.integral_nonneg htt0 ?_
      intro s hs
      exact hρ_nonneg s (hIcc hs)
    have habs : |∫ s in t0..t, ρ s| = ∫ s in t..t0, ρ s := by
      rw [intervalIntegral.integral_symm]
      simpa using abs_of_nonneg hInt_nonneg'
    simpa [habs] using hcore t ⟨le_rfl, htt0⟩

/-- Local right-extension step for generalized Lipschitz uniqueness: two Carathéodory solutions
    agreeing at `τ ∈ [t0, t)` agree on a right-neighbourhood of `τ` (inside `[t0, t]`). -/
lemma caratheodory_lipschitz_right_extension {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ)))
    (hLip : ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ Ω → ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ Ω ∧
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x y,
          ‖f (t, x) - f (t, y)‖ ≤ l t * ‖x - y‖))
    {x y : ℝ → (Fin n → ℝ)} {t0 t τ : ℝ} (hτ : τ ∈ Icc t0 t) (hτt : τ < t)
    (hx_cont : ContinuousOn x (Icc t0 t)) (hy_cont : ContinuousOn y (Icc t0 t))
    (hx_graph : ∀ s ∈ Icc t0 t, (s, x s) ∈ Ω)
    (hx_ac : ACOnInterval x (Icc t0 t)) (hy_ac : ACOnInterval y (Icc t0 t))
    (hx_deriv : ∀ᵐ s ∂(volume.restrict (Icc t0 t)), HasDerivAt x (f (s, x s)) s)
    (hy_deriv : ∀ᵐ s ∂(volume.restrict (Icc t0 t)), HasDerivAt y (f (s, y s)) s)
    (heq : x τ = y τ) :
    ∃ s' ∈ Icc t0 t, τ < s' ∧ ∀ r ∈ Icc τ s', x r = y r := by
  obtain ⟨δ, hδ, Δ, hΔ, -, l, hl_int, hl_bound⟩ := hLip (τ, x τ) (hx_graph τ hτ)
  have hx_at := hx_cont τ hτ
  have hy_at := hy_cont τ hτ
  rw [Metric.continuousWithinAt_iff] at hx_at hy_at
  obtain ⟨ηx, hηx, hxball⟩ := hx_at Δ hΔ
  obtain ⟨ηy, hηy, hyball⟩ := hy_at Δ hΔ
  set η := min (min ηx ηy) δ with hηdef
  have hη_pos : 0 < η := lt_min (lt_min hηx hηy) hδ
  have hη_le_δ : η ≤ δ := min_le_right _ _
  set η2 := η / 2 with hη2def
  have hη2_pos : 0 < η2 := by positivity
  have hη2_lt : η2 < η := by linarith
  set s' := min t (τ + η2) with hs'def
  have hs'_gt : τ < s' := lt_min hτt (by linarith)
  have hs'_le_t : s' ≤ t := min_le_left _ _
  have hs'_le : s' ≤ τ + η2 := min_le_right _ _
  refine ⟨s', ⟨le_trans hτ.1 hs'_gt.le, hs'_le_t⟩, hs'_gt, ?_⟩
  have hmem : ∀ r ∈ Icc τ s', (r, x r) ∈ OpenCylinder τ (x τ) δ Δ ∧
      (r, y r) ∈ OpenCylinder τ (x τ) δ Δ := by
    intro r hr
    have hr_t0t : r ∈ Icc t0 t := ⟨le_trans hτ.1 hr.1, le_trans hr.2 hs'_le_t⟩
    have hdist_r : dist r τ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have h1 : r - τ ≤ η2 := by linarith [hr.2, hs'_le]
      linarith
    have hdist_x : dist (x r) (x τ) < Δ :=
      hxball hr_t0t (lt_of_lt_of_le hdist_r (min_le_left _ _ |>.trans (min_le_left _ _)))
    have hdist_y : dist (y r) (y τ) < Δ :=
      hyball hr_t0t (lt_of_lt_of_le hdist_r (min_le_left _ _ |>.trans (min_le_right _ _)))
    have htime : r ∈ Ioo (τ - δ) (τ + δ) :=
      ⟨by linarith [hr.1, hδ], by linarith [hr.2, hs'_le, hη2_lt, hη_le_δ]⟩
    refine ⟨⟨htime, hdist_x⟩, ⟨htime, ?_⟩⟩
    rwa [heq]
  have hKsub : Icc τ s' ⊆ Icc t0 t := fun r hr => ⟨le_trans hτ.1 hr.1, le_trans hr.2 hs'_le_t⟩
  have hKsub_cyl : Icc τ s' ⊆ Ioo (τ - δ) (τ + δ) := fun r hr =>
    ⟨by linarith [hr.1, hδ], by linarith [hr.2, hs'_le, hη2_lt, hη_le_δ]⟩
  have hx_ac_K : ACOnInterval x (Icc τ s') := hx_ac.mono hKsub
  have hy_ac_K : ACOnInterval y (Icc τ s') := hy_ac.mono hKsub
  have hv_ac : ACOnInterval (fun r => x r - y r) (Icc τ s') :=
    ACOnInterval.sub x y _ hx_ac_K hy_ac_K
  have hl_int_K : IntegrableOn (fun r => |l r|) (Icc τ s') :=
    IntegrableOn.mono_set (Integrable.abs hl_int) hKsub_cyl
  have hbound : ∀ᵐ r ∂(volume.restrict (Icc τ s')),
      ∀ v', HasDerivAt (fun r => x r - y r) v' r →
        ‖v'‖ ≤ |l r| * ‖(fun r => x r - y r) r‖ := by
    have hx_d : ∀ᵐ r ∂(volume.restrict (Icc τ s')), HasDerivAt x (f (r, x r)) r :=
      ae_restrict_of_ae_restrict_of_subset hKsub hx_deriv
    have hy_d : ∀ᵐ r ∂(volume.restrict (Icc τ s')), HasDerivAt y (f (r, y r)) r :=
      ae_restrict_of_ae_restrict_of_subset hKsub hy_deriv
    have hl_b : ∀ᵐ r ∂(volume.restrict (Icc τ s')), ∀ u v,
        ‖f (r, u) - f (r, v)‖ ≤ l r * ‖u - v‖ :=
      ae_restrict_of_ae_restrict_of_subset hKsub_cyl hl_bound
    filter_upwards [hx_d, hy_d, hl_b] with r hxr hyr hlr
    intro v' hv'
    have hsub : HasDerivAt (fun r => x r - y r) (f (r, x r) - f (r, y r)) r :=
      HasDerivAt.sub hxr hyr
    have hv'eq : v' = f (r, x r) - f (r, y r) := HasDerivAt.unique hv' hsub
    rw [hv'eq]
    calc ‖f (r, x r) - f (r, y r)‖ ≤ l r * ‖x r - y r‖ := hlr (x r) (y r)
      _ ≤ |l r| * ‖x r - y r‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hgron := gronwall_differential_inequality (v := fun r => x r - y r) (I := Icc τ s')
    (ρ := fun r => |l r|) ordConnected_Icc hv_ac (fun r _ => abs_nonneg _) hl_int_K hbound τ
    ⟨le_rfl, hs'_gt.le⟩
  intro r hr
  have hr' := hgron r hr
  have h0 : ‖(fun r => x r - y r) τ‖ = 0 := by simp [heq]
  rw [h0, zero_mul] at hr'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr' (norm_nonneg _)))

/-- Local left-extension step for generalized Lipschitz uniqueness: two Carathéodory solutions
    agreeing at `τ ∈ (t, t0]` agree on a left-neighbourhood of `τ` (inside `[t, t0]`). -/
lemma caratheodory_lipschitz_left_extension {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ)))
    (hLip : ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ Ω → ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ Ω ∧
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x y,
          ‖f (t, x) - f (t, y)‖ ≤ l t * ‖x - y‖))
    {x y : ℝ → (Fin n → ℝ)} {t t0 τ : ℝ} (hτ : τ ∈ Icc t t0) (htτ : t < τ)
    (hx_cont : ContinuousOn x (Icc t t0)) (hy_cont : ContinuousOn y (Icc t t0))
    (hx_graph : ∀ s ∈ Icc t t0, (s, x s) ∈ Ω)
    (hx_ac : ACOnInterval x (Icc t t0)) (hy_ac : ACOnInterval y (Icc t t0))
    (hx_deriv : ∀ᵐ s ∂(volume.restrict (Icc t t0)), HasDerivAt x (f (s, x s)) s)
    (hy_deriv : ∀ᵐ s ∂(volume.restrict (Icc t t0)), HasDerivAt y (f (s, y s)) s)
    (heq : x τ = y τ) :
    ∃ s' ∈ Icc t t0, s' < τ ∧ ∀ r ∈ Icc s' τ, x r = y r := by
  obtain ⟨δ, hδ, Δ, hΔ, -, l, hl_int, hl_bound⟩ := hLip (τ, x τ) (hx_graph τ hτ)
  have hx_at := hx_cont τ hτ
  have hy_at := hy_cont τ hτ
  rw [Metric.continuousWithinAt_iff] at hx_at hy_at
  obtain ⟨ηx, hηx, hxball⟩ := hx_at Δ hΔ
  obtain ⟨ηy, hηy, hyball⟩ := hy_at Δ hΔ
  set η := min (min ηx ηy) δ with hηdef
  have hη_pos : 0 < η := lt_min (lt_min hηx hηy) hδ
  have hη_le_δ : η ≤ δ := min_le_right _ _
  set η2 := η / 2 with hη2def
  have hη2_pos : 0 < η2 := by positivity
  have hη2_lt : η2 < η := by linarith
  set s' := max t (τ - η2) with hs'def
  have hs'_lt : s' < τ := max_lt htτ (by linarith)
  have hs'_ge_t : t ≤ s' := le_max_left _ _
  have hs'_ge : τ - η2 ≤ s' := le_max_right _ _
  refine ⟨s', ⟨hs'_ge_t, le_trans hs'_lt.le hτ.2⟩, hs'_lt, ?_⟩
  have hmem : ∀ r ∈ Icc s' τ, (r, x r) ∈ OpenCylinder τ (x τ) δ Δ ∧
      (r, y r) ∈ OpenCylinder τ (x τ) δ Δ := by
    intro r hr
    have hr_tt0 : r ∈ Icc t t0 := ⟨le_trans hs'_ge_t hr.1, le_trans hr.2 hτ.2⟩
    have hdist_r : dist r τ < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
      have h1 : τ - r ≤ η2 := by linarith [hr.1, hs'_ge]
      linarith
    have hdist_x : dist (x r) (x τ) < Δ :=
      hxball hr_tt0 (lt_of_lt_of_le hdist_r (min_le_left _ _ |>.trans (min_le_left _ _)))
    have hdist_y : dist (y r) (y τ) < Δ :=
      hyball hr_tt0 (lt_of_lt_of_le hdist_r (min_le_left _ _ |>.trans (min_le_right _ _)))
    have htime : r ∈ Ioo (τ - δ) (τ + δ) :=
      ⟨by linarith [hr.1, hs'_ge, hη2_lt, hη_le_δ], by linarith [hr.2, hδ]⟩
    refine ⟨⟨htime, hdist_x⟩, ⟨htime, ?_⟩⟩
    rwa [heq]
  have hKsub : Icc s' τ ⊆ Icc t t0 := fun r hr => ⟨le_trans hs'_ge_t hr.1, le_trans hr.2 hτ.2⟩
  have hKsub_cyl : Icc s' τ ⊆ Ioo (τ - δ) (τ + δ) := fun r hr =>
    ⟨by linarith [hr.1, hs'_ge, hη2_lt, hη_le_δ], by linarith [hr.2, hδ]⟩
  have hx_ac_K : ACOnInterval x (Icc s' τ) := hx_ac.mono hKsub
  have hy_ac_K : ACOnInterval y (Icc s' τ) := hy_ac.mono hKsub
  have hv_ac : ACOnInterval (fun r => x r - y r) (Icc s' τ) :=
    ACOnInterval.sub x y _ hx_ac_K hy_ac_K
  have hl_int_K : IntegrableOn (fun r => |l r|) (Icc s' τ) :=
    IntegrableOn.mono_set (Integrable.abs hl_int) hKsub_cyl
  have hbound : ∀ᵐ r ∂(volume.restrict (Icc s' τ)),
      ∀ v', HasDerivAt (fun r => x r - y r) v' r →
        ‖v'‖ ≤ |l r| * ‖(fun r => x r - y r) r‖ := by
    have hx_d : ∀ᵐ r ∂(volume.restrict (Icc s' τ)), HasDerivAt x (f (r, x r)) r :=
      ae_restrict_of_ae_restrict_of_subset hKsub hx_deriv
    have hy_d : ∀ᵐ r ∂(volume.restrict (Icc s' τ)), HasDerivAt y (f (r, y r)) r :=
      ae_restrict_of_ae_restrict_of_subset hKsub hy_deriv
    have hl_b : ∀ᵐ r ∂(volume.restrict (Icc s' τ)), ∀ u v,
        ‖f (r, u) - f (r, v)‖ ≤ l r * ‖u - v‖ :=
      ae_restrict_of_ae_restrict_of_subset hKsub_cyl hl_bound
    filter_upwards [hx_d, hy_d, hl_b] with r hxr hyr hlr
    intro v' hv'
    have hsub : HasDerivAt (fun r => x r - y r) (f (r, x r) - f (r, y r)) r :=
      HasDerivAt.sub hxr hyr
    have hv'eq : v' = f (r, x r) - f (r, y r) := HasDerivAt.unique hv' hsub
    rw [hv'eq]
    calc ‖f (r, x r) - f (r, y r)‖ ≤ l r * ‖x r - y r‖ := hlr (x r) (y r)
      _ ≤ |l r| * ‖x r - y r‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hgron := gronwall_differential_inequality (v := fun r => x r - y r) (I := Icc s' τ)
    (ρ := fun r => |l r|) ordConnected_Icc hv_ac (fun r _ => abs_nonneg _) hl_int_K hbound τ
    ⟨hs'_lt.le, le_rfl⟩
  intro r hr
  have hr' := hgron r hr
  have h0 : ‖(fun r => x r - y r) τ‖ = 0 := by simp [heq]
  rw [h0, zero_mul] at hr'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr' (norm_nonneg _)))

/-- Pražák Theorem 13 (Generalized Local Lipschitz Uniqueness), per-cylinder form (Definition 6):
    if every point of `Ω` admits a cylinder on which `f` is Lipschitz in `x` with an `L¹` bound,
    then Carathéodory solutions on intervals with a common initial value agree wherever both
    are defined. -/
theorem caratheodory_generalized_lipschitz_uniqueness {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ)))
    (hLip : ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ Ω → ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ Ω ∧
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x y,
          ‖f (t, x) - f (t, y)‖ ≤ l t * ‖x - y‖)) :
    ∀ (x y : ℝ → (Fin n → ℝ)) (I J : Set ℝ) (_hI : OrdConnected I) (_hJ : OrdConnected J) (t0 : ℝ),
      IsCaratheodorySolution f Ω x I → IsCaratheodorySolution f Ω y J →
      t0 ∈ I ∩ J → x t0 = y t0 →
      ∀ t ∈ I ∩ J, x t = y t := by
  intro x y I J hI hJ t0 hx hy ht0 heq t ht
  obtain ⟨hxg, hxac, hxd⟩ := hx
  obtain ⟨hyg, hyac, hyd⟩ := hy
  rcases le_total t0 t with ht0t | htt0
  · have hKsubI : Icc t0 t ⊆ I := by simpa [uIcc_of_le ht0t] using hI.uIcc_subset ht0.1 ht.1
    have hKsubJ : Icc t0 t ⊆ J := by simpa [uIcc_of_le ht0t] using hJ.uIcc_subset ht0.2 ht.2
    have hx_cont : ContinuousOn x (Icc t0 t) :=
      ac_implies_continuous x _ (hxac (Icc t0 t) isCompact_Icc hKsubI)
    have hy_cont : ContinuousOn y (Icc t0 t) :=
      ac_implies_continuous y _ (hyac (Icc t0 t) isCompact_Icc hKsubJ)
    have hx_graph : ∀ s ∈ Icc t0 t, (s, x s) ∈ Ω := fun s hs => hxg s (hKsubI hs)
    have hx_ac : ACOnInterval x (Icc t0 t) := hxac (Icc t0 t) isCompact_Icc hKsubI
    have hy_ac : ACOnInterval y (Icc t0 t) := hyac (Icc t0 t) isCompact_Icc hKsubJ
    have hx_deriv : ∀ᵐ s ∂(volume.restrict (Icc t0 t)), HasDerivAt x (f (s, x s)) s :=
      ae_restrict_of_ae_restrict_of_subset hKsubI hxd
    have hy_deriv : ∀ᵐ s ∂(volume.restrict (Icc t0 t)), HasDerivAt y (f (s, y s)) s :=
      ae_restrict_of_ae_restrict_of_subset hKsubJ hyd
    have hA_closed : IsClosed {r : ℝ | r ∈ Icc t0 t ∧ x r = y r} := by
      have hcont_sub : ContinuousOn (fun r => x r - y r) (Icc t0 t) := hx_cont.sub hy_cont
      have h := hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton : IsClosed ({0} : Set (Fin n → ℝ)))
      convert h using 1
      ext r
      simp [Set.preimage, sub_eq_zero]
    let S : Set ℝ := {s : ℝ | s ∈ Icc t0 t ∧ ∀ r ∈ Icc t0 s, x r = y r}
    have ht0S : t0 ∈ S :=
      ⟨⟨le_rfl, ht0t⟩, fun r hr => by
        have hr' : r = t0 := by simpa [Icc_self] using hr
        rw [hr']
        exact heq⟩
    have hS_nonempty : S.Nonempty := ⟨t0, ht0S⟩
    have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
    set σ := sSup S with hσdef
    have hσ_mem : σ ∈ Icc t0 t :=
      ⟨le_csSup hS_bdd ht0S, csSup_le hS_nonempty (fun b hb => hb.1.2)⟩
    have hσ_eq : x σ = y σ := by
      rcases eq_or_lt_of_le hσ_mem.1 with h | h
      · rw [← h]
        exact heq
      · have hsub : Ioo t0 σ ⊆ {r : ℝ | r ∈ Icc t0 t ∧ x r = y r} := by
          intro r hr
          obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup (s := S) hS_nonempty hr.2
          exact ⟨⟨le_of_lt hr.1, le_trans (le_of_lt hrs) hsS.1.2⟩,
            hsS.2 r ⟨le_of_lt hr.1, le_of_lt hrs⟩⟩
        have hσ_cl : σ ∈ closure (Ioo t0 σ) := by
          rw [closure_Ioo h.ne]
          exact right_mem_Icc.mpr h.le
        exact (hA_closed.closure_subset (closure_mono hsub hσ_cl)).2
    have hIcc_t0_σ : Icc t0 σ ⊆ {r : ℝ | r ∈ Icc t0 t ∧ x r = y r} := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hrlt | hreq
      · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup (s := S) hS_nonempty hrlt
        exact ⟨⟨hr.1, le_trans (le_of_lt hrs) hsS.1.2⟩, hsS.2 r ⟨hr.1, le_of_lt hrs⟩⟩
      · exact ⟨⟨hr.1, le_trans (le_of_eq hreq) hσ_mem.2⟩, by rw [hreq]; exact hσ_eq⟩
    have hσ_eq_t : σ = t := by
      by_contra hne
      have hσt : σ < t := lt_of_le_of_ne hσ_mem.2 hne
      obtain ⟨s', hs'mem, hs'gt, hs'agree⟩ := caratheodory_lipschitz_right_extension f Ω hLip
        hσ_mem hσt hx_cont hy_cont hx_graph hx_ac hy_ac hx_deriv hy_deriv hσ_eq
      have hs'S : s' ∈ S := by
        refine ⟨hs'mem, fun r hr => ?_⟩
        rcases le_total r σ with hle | hge
        · exact (hIcc_t0_σ ⟨hr.1, hle⟩).2
        · exact hs'agree r ⟨hge, hr.2⟩
      have := le_csSup hS_bdd hs'S
      linarith [hs'gt]
    exact (hIcc_t0_σ ⟨ht0t, le_of_eq hσ_eq_t.symm⟩).2
  · have hKsubI : Icc t t0 ⊆ I := by simpa [uIcc_of_le htt0] using hI.uIcc_subset ht.1 ht0.1
    have hKsubJ : Icc t t0 ⊆ J := by simpa [uIcc_of_le htt0] using hJ.uIcc_subset ht.2 ht0.2
    have hx_cont : ContinuousOn x (Icc t t0) :=
      ac_implies_continuous x _ (hxac (Icc t t0) isCompact_Icc hKsubI)
    have hy_cont : ContinuousOn y (Icc t t0) :=
      ac_implies_continuous y _ (hyac (Icc t t0) isCompact_Icc hKsubJ)
    have hx_graph : ∀ s ∈ Icc t t0, (s, x s) ∈ Ω := fun s hs => hxg s (hKsubI hs)
    have hx_ac : ACOnInterval x (Icc t t0) := hxac (Icc t t0) isCompact_Icc hKsubI
    have hy_ac : ACOnInterval y (Icc t t0) := hyac (Icc t t0) isCompact_Icc hKsubJ
    have hx_deriv : ∀ᵐ s ∂(volume.restrict (Icc t t0)), HasDerivAt x (f (s, x s)) s :=
      ae_restrict_of_ae_restrict_of_subset hKsubI hxd
    have hy_deriv : ∀ᵐ s ∂(volume.restrict (Icc t t0)), HasDerivAt y (f (s, y s)) s :=
      ae_restrict_of_ae_restrict_of_subset hKsubJ hyd
    have hA_closed : IsClosed {r : ℝ | r ∈ Icc t t0 ∧ x r = y r} := by
      have hcont_sub : ContinuousOn (fun r => x r - y r) (Icc t t0) := hx_cont.sub hy_cont
      have h := hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton : IsClosed ({0} : Set (Fin n → ℝ)))
      convert h using 1
      ext r
      simp [Set.preimage, sub_eq_zero]
    let S : Set ℝ := {s : ℝ | s ∈ Icc t t0 ∧ ∀ r ∈ Icc s t0, x r = y r}
    have ht0S : t0 ∈ S :=
      ⟨⟨htt0, le_rfl⟩, fun r hr => by
        have hr' : r = t0 := by simpa [Icc_self] using hr
        rw [hr']
        exact heq⟩
    have hS_nonempty : S.Nonempty := ⟨t0, ht0S⟩
    have hS_bdd : BddBelow S := ⟨t, fun s hs => hs.1.1⟩
    set σ := sInf S with hσdef
    have hσ_mem : σ ∈ Icc t t0 :=
      ⟨le_csInf hS_nonempty (fun b hb => hb.1.1), csInf_le hS_bdd ht0S⟩
    have hσ_eq : x σ = y σ := by
      rcases eq_or_lt_of_le hσ_mem.2 with h | h
      · rw [h]
        exact heq
      · have hsub : Ioo σ t0 ⊆ {r : ℝ | r ∈ Icc t t0 ∧ x r = y r} := by
          intro r hr
          obtain ⟨s, hsS, hsr⟩ := exists_lt_of_csInf_lt (s := S) hS_nonempty hr.1
          exact ⟨⟨le_trans hsS.1.1 (le_of_lt hsr), le_of_lt hr.2⟩,
            hsS.2 r ⟨le_of_lt hsr, le_of_lt hr.2⟩⟩
        have hσ_cl : σ ∈ closure (Ioo σ t0) := by
          rw [closure_Ioo h.ne]
          exact left_mem_Icc.mpr h.le
        exact (hA_closed.closure_subset (closure_mono hsub hσ_cl)).2
    have hIcc_σ_t0 : Icc σ t0 ⊆ {r : ℝ | r ∈ Icc t t0 ∧ x r = y r} := by
      intro r hr
      rcases lt_or_eq_of_le hr.1 with hrlt | hreq
      · obtain ⟨s, hsS, hsr⟩ := exists_lt_of_csInf_lt (s := S) hS_nonempty hrlt
        exact ⟨⟨le_trans hsS.1.1 (le_of_lt hsr), hr.2⟩, hsS.2 r ⟨le_of_lt hsr, hr.2⟩⟩
      · exact ⟨⟨le_trans hσ_mem.1 (le_of_eq hreq), hr.2⟩, by rw [← hreq]; exact hσ_eq⟩
    have hσ_eq_t : σ = t := by
      by_contra hne
      have htσ : t < σ := lt_of_le_of_ne hσ_mem.1 (Ne.symm hne)
      obtain ⟨s', hs'mem, hs'lt, hs'agree⟩ := caratheodory_lipschitz_left_extension f Ω hLip
        hσ_mem htσ hx_cont hy_cont hx_graph hx_ac hy_ac hx_deriv hy_deriv hσ_eq
      have hs'S : s' ∈ S := by
        refine ⟨hs'mem, fun r hr => ?_⟩
        rcases le_total σ r with hle | hge
        · exact (hIcc_σ_t0 ⟨hle, hr.2⟩).2
        · exact hs'agree r ⟨hr.1, hge⟩
      have := csInf_le hS_bdd hs'S
      linarith [hs'lt]
    exact (hIcc_σ_t0 ⟨le_of_eq hσ_eq_t, htt0⟩).2


/-- Osgood vanishing core: a nonnegative AC function `w` on `[a, b]` with `w a = 0` and a.e.
    derivative bound `|w'| ≤ k·ω(w)` (`k ≥ 0` integrable, `ω` nondecreasing with divergent
    reciprocal integral at `0`) vanishes identically. -/
lemma osgood_vanishing {ω k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hω0 : ω 0 = 0) (hω_cont : ContinuousOn ω (Ici 0)) (hω_mono : MonotoneOn ω (Ici 0))
    (hω_pos : ∀ u > 0, 0 < ω u)
    (hω_div : ∀ η > 0, ¬ IntervalIntegrable (fun u => 1 / ω u) volume 0 η)
    (hk_int : IntegrableOn k (Icc a b)) (hk_nonneg : ∀ t, 0 ≤ k t)
    (_hw_cont : ContinuousOn w (Icc a b)) (hw_nonneg : ∀ t, 0 ≤ w t) (hwa : w a = 0)
    (hw_ac : AbsolutelyContinuousOnInterval w a b)
    (hw_bound : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ∀ w', HasDerivAt w w' t → |w'| ≤ k t * ω (w t)) :
    ∀ t ∈ Icc a b, w t = 0 := by
  have hω_nonneg : ∀ u, 0 ≤ u → 0 ≤ ω u := fun u hu => by
    have hle := hω_mono (by simp : (0 : ℝ) ∈ Ici 0) (by exact mem_Ici.mpr hu) hu
    simpa [hω0] using hle
  intro t ht
  by_contra hne
  have hwt_pos : 0 < w t := lt_of_le_of_ne (hw_nonneg t) (Ne.symm hne)
  have hfwd : ∀ ε > 0, a ≤ t →
      (∫ u in ε..(w t + ε), 1 / ω u) ≤ (∫ r in a..t, k r) := by
    intro ε hε hat
    have hsub : Icc a t ⊆ Icc a b := fun r hr => ⟨hr.1, le_trans hr.2 ht.2⟩
    have hwuIcc : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le hat]; exact hsub
    let H : ℝ → ℝ := fun r => ∫ u in ε..r, 1 / ω u
    let z : ℝ → ℝ := fun r => w r + ε
    have hw_ac' : AbsolutelyContinuousOnInterval w a t := hw_ac.mono (by rw [uIcc_of_le hat, uIcc_of_le hab]; exact hsub)
    have hz_ac : AbsolutelyContinuousOnInterval z a t := by
      rw [show z = w + fun _ : ℝ => ε by funext r; rfl]
      exact AbsolutelyContinuousOnInterval.add hw_ac'
        (const_absolutelyContinuousOnInterval ε a t)
    have hz_pos : ∀ r ∈ Icc a t, 0 < z r := fun r hr => by
      have hw0 : 0 ≤ w r := hw_nonneg r
      dsimp [z]
      linarith
    have hz_ge : ∀ r ∈ Icc a t, ε ≤ z r := fun r hr => by
      have hw0 : 0 ≤ w r := hw_nonneg r
      dsimp [z]
      linarith
    have hz_diff : ∀ᵐ r ∂volume, r ∈ Icc a t → DifferentiableAt ℝ z r := by
      have h1 : ∀ᵐ r ∂volume, r ∈ uIcc a t → DifferentiableAt ℝ z r := hz_ac.ae_differentiableAt
      simpa [uIcc_of_le hat] using h1
    have hw_b : ∀ᵐ r ∂volume, r ∈ Icc a t → ∀ w', HasDerivAt w w' r → |w'| ≤ k r * ω (w r) :=
      (ae_restrict_iff' measurableSet_Icc).mp (ae_restrict_of_ae_restrict_of_subset hsub hw_bound)
    have hz_bound : ∀ᵐ r ∂volume, r ∈ Icc a t →
        ∀ z', HasDerivAt z z' r → |z'| ≤ k r * ω (z r) := by
      filter_upwards [hw_b] with r hb hr
      intro z' hz'
      have hz'w : HasDerivAt w z' r := (hasDerivAt_add_const_iff (f := w) (f' := z') (x := r) ε).mp hz'
      have hle : |z'| ≤ k r * ω (w r) := hb hr z' hz'w
      have hwz : w r ≤ z r := by dsimp [z]; linarith
      have hωle : ω (w r) ≤ ω (z r) := hω_mono (by exact mem_Ici.mpr (hw_nonneg r))
        (by exact mem_Ici.mpr (le_trans (hw_nonneg r) hwz)) hwz
      have hk0 : 0 ≤ k r := hk_nonneg r
      exact le_trans hle (mul_le_mul_of_nonneg_left hωle hk0)
    have hz_cont_on : ContinuousOn z (Icc a t) := by
      simpa [uIcc_of_le hat] using hz_ac.continuousOn
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (by exact ⟨a, left_mem_Icc.mpr hat⟩) hz_cont_on
    set M := z x0 with hMdef
    have hz_mem : ∀ r ∈ Icc a t, z r ∈ Icc ε M := fun r hr =>
      ⟨hz_ge r hr, hmax hr⟩
    have hω1_cont : ContinuousOn (fun u => 1 / ω u) (Icc ε M) := by
      have hωcont' : ContinuousOn ω (Icc ε M) :=
        ContinuousOn.mono hω_cont (fun u hu => mem_Ici.mpr (le_trans hε.le hu.1))
      have hne : ∀ u ∈ Icc ε M, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u (lt_of_lt_of_le hε hu.1))
      exact (continuousOn_const.div hωcont' hne)
    have hH_strict : ∀ r ∈ Icc ε M, HasStrictDerivAt H (1 / ω r) r := by
      intro r hr
      have hint : IntervalIntegrable (fun u => 1 / ω u) volume ε r := by
        rw [intervalIntegrable_iff]
        refine (ContinuousOn.integrableOn_compact isCompact_uIcc ?_).mono_set uIoc_subset_uIcc
        exact hω1_cont.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)
      have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
      have hcont1 : ContinuousOn (fun u => 1 / ω u) (Ioi 0) := by
        have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
        have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
        exact continuousOn_const.div hωc hne
      have hmeas : StronglyMeasurableAtFilter (fun u => 1 / ω u) (𝓝 r) :=
        ⟨Ioi 0, Ioi_mem_nhds hr_pos, hcont1.aestronglyMeasurable measurableSet_Ioi⟩
      have hcont_at : ContinuousAt (fun u => 1 / ω u) r := by
        have hω_at : ContinuousAt ω r :=
          (hω_cont r (mem_Ici.mpr hr_pos.le)).continuousAt (Ici_mem_nhds hr_pos)
        have hinv : ContinuousAt ω⁻¹ r := hω_at.inv₀ (ne_of_gt (hω_pos r hr_pos))
        have heq : (fun u => 1 / ω u) = ω⁻¹ := by funext u; simp
        rw [heq]
        exact hinv
      exact integral_hasStrictDerivAt_right hint hmeas hcont_at
    have hH_diff : DifferentiableOn ℝ H (Icc ε M) := by
      intro r hr
      exact (hH_strict r hr).hasDerivAt.differentiableAt.differentiableWithinAt
    have hH_deriv_bound : ∃ C, ∀ r ∈ Icc ε M, ‖deriv H r‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hω1_cont
      exact ⟨max C 0, fun r hr => by
        have hd : deriv H r = 1 / ω r := (hH_strict r hr).hasDerivAt.deriv
        rw [hd]
        exact le_trans (hC r hr) (le_max_left _ _)⟩
    obtain ⟨C, hC⟩ := hH_deriv_bound
    have hH_lip : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ H (Icc ε M) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro x hx y hy
      have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
        (fun r hr => (hH_strict r hr).hasDerivAt.differentiableAt)
        (fun r hr => le_trans (hC r hr) (le_max_left C 0)) (convex_Icc ε M) hx hy
      have hle2 : |H x - H y| ≤ max C 0 * |x - y| := by
        rw [abs_sub_comm (H x) (H y), abs_sub_comm x y]
        exact hle
      rw [Real.dist_eq, Real.dist_eq]
      change |H x - H y| ≤ max C 0 * |x - y|
      exact hle2
    have hG_ac : AbsolutelyContinuousOnInterval (fun r => H (z r)) a t :=
      hH_lip.comp_absolutelyContinuousOnInterval (by
        intro r hr
        exact hz_mem r (by simpa [uIcc_of_le hat] using hr)) hz_ac
    have hG_deriv_le : ∀ᵐ r ∂volume, r ∈ Icc a t → deriv (fun r => H (z r)) r ≤ k r := by
      filter_upwards [hz_diff, hz_bound] with r hd hb hr
      have hz' : HasDerivAt z (deriv z r) r := (hd hr).hasDerivAt
      have hle_z : |deriv z r| ≤ k r * ω (z r) := hb hr (deriv z r) hz'
      have hzmem : z r ∈ Icc ε M := hz_mem r hr
      have hH_at : HasStrictDerivAt H (1 / ω (z r)) (z r) := hH_strict (z r) hzmem
      have hchain : HasDerivAt (fun r => H (z r)) ((1 / ω (z r)) * deriv z r) r :=
        (hH_at.hasDerivAt).comp r (hd hr).hasDerivAt
      have hder : deriv (fun r => H (z r)) r = (1 / ω (z r)) * deriv z r := hchain.deriv
      rw [hder]
      have hle : (1 / ω (z r)) * deriv z r ≤ k r := by
        have hωz : ω (z r) ≠ 0 := ne_of_gt (hω_pos (z r) (lt_of_lt_of_le hε hzmem.1))
        have h1 : (1 / ω (z r)) * ω (z r) = 1 := by field_simp [hωz]
        have hpos1 : 0 < 1 / ω (z r) :=
          one_div_pos.mpr (hω_pos (z r) (lt_of_lt_of_le hε hzmem.1))
        have hk0 : 0 ≤ k r := hk_nonneg r
        have hle' : (1 / ω (z r)) * deriv z r ≤ (1 / ω (z r)) * |deriv z r| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpos1.le
        have hle'' : (1 / ω (z r)) * |deriv z r| ≤ k r := by
          have hdvd : (1 / ω (z r)) * |deriv z r| ≤ (1 / ω (z r)) * (k r * ω (z r)) :=
            mul_le_mul_of_nonneg_left hle_z hpos1.le
          have heq : (1 / ω (z r)) * (k r * ω (z r)) = k r := by
            rw [← mul_assoc, mul_comm (1 / ω (z r)) (k r), mul_assoc, h1, mul_one]
          rwa [heq] at hdvd
        exact le_trans hle' hle''
      exact hle
    have hG_ftc : (∫ r in a..t, deriv (fun r => H (z r)) r) = H (z t) - H (z a) :=
      hG_ac.integral_deriv_eq_sub
    have hk_ii : IntervalIntegrable k volume a t := by
      rw [intervalIntegrable_iff]
      exact hk_int.mono_set (uIoc_subset_uIcc.trans hwuIcc)
    have hG_le : (∫ r in a..t, deriv (fun r => H (z r)) r) ≤ (∫ r in a..t, k r) := by
      refine intervalIntegral.integral_mono_ae_restrict hat hG_ac.intervalIntegrable_deriv hk_ii ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact hG_deriv_le
    have hza : z a = ε := by dsimp [z]; rw [hwa]; ring
    have hG_za : H (z a) = 0 := by
      show (∫ u in ε..z a, 1 / ω u) = 0
      rw [hza]
      exact intervalIntegral.integral_same
    have hmain : (∫ u in ε..(z t), 1 / ω u) ≤ (∫ r in a..t, k r) := by
      have hstep : H (z t) - H (z a) ≤ (∫ r in a..t, k r) := by
        rw [← hG_ftc]
        exact hG_le
      have hHz : H (z t) = ∫ u in ε..(z t), 1 / ω u := rfl
      rwa [hG_za, sub_zero, hHz] at hstep
    simpa [z] using hmain
  have hbwd : ∀ ε > 0, t ≤ a →
      (∫ u in ε..(w t + ε), 1 / ω u) ≤ (∫ r in t..a, k r) := by
    intro ε hε hta
    have hsub : Icc t a ⊆ Icc a b := fun r hr => ⟨le_trans ht.1 hr.1, le_trans hr.2 hab⟩
    have hwuIcc : uIcc t a ⊆ Icc a b := by rw [uIcc_of_le hta]; exact hsub
    let H : ℝ → ℝ := fun r => ∫ u in ε..r, 1 / ω u
    let z : ℝ → ℝ := fun r => w r + ε
    have hw_ac' : AbsolutelyContinuousOnInterval w t a := hw_ac.mono (by rw [uIcc_of_le hta, uIcc_of_le hab]; exact hsub)
    have hz_ac : AbsolutelyContinuousOnInterval z t a := by
      rw [show z = w + fun _ : ℝ => ε by funext r; rfl]
      exact AbsolutelyContinuousOnInterval.add hw_ac'
        (const_absolutelyContinuousOnInterval ε t a)
    have hz_pos : ∀ r ∈ Icc t a, 0 < z r := fun r hr => by
      have hw0 : 0 ≤ w r := hw_nonneg r
      dsimp [z]
      linarith
    have hz_ge : ∀ r ∈ Icc t a, ε ≤ z r := fun r hr => by
      have hw0 : 0 ≤ w r := hw_nonneg r
      dsimp [z]
      linarith
    have hz_diff : ∀ᵐ r ∂volume, r ∈ Icc t a → DifferentiableAt ℝ z r := by
      have h1 : ∀ᵐ r ∂volume, r ∈ uIcc t a → DifferentiableAt ℝ z r := hz_ac.ae_differentiableAt
      simpa [uIcc_of_le hta] using h1
    have hw_b : ∀ᵐ r ∂volume, r ∈ Icc t a → ∀ w', HasDerivAt w w' r → |w'| ≤ k r * ω (w r) :=
      (ae_restrict_iff' measurableSet_Icc).mp (ae_restrict_of_ae_restrict_of_subset hsub hw_bound)
    have hz_bound : ∀ᵐ r ∂volume, r ∈ Icc t a →
        ∀ z', HasDerivAt z z' r → |z'| ≤ k r * ω (z r) := by
      filter_upwards [hw_b] with r hb hr
      intro z' hz'
      have hz'w : HasDerivAt w z' r := (hasDerivAt_add_const_iff (f := w) (f' := z') (x := r) ε).mp hz'
      have hle : |z'| ≤ k r * ω (w r) := hb hr z' hz'w
      have hwz : w r ≤ z r := by dsimp [z]; linarith
      have hωle : ω (w r) ≤ ω (z r) := hω_mono (by exact mem_Ici.mpr (hw_nonneg r))
        (by exact mem_Ici.mpr (le_trans (hw_nonneg r) hwz)) hwz
      have hk0 : 0 ≤ k r := hk_nonneg r
      exact le_trans hle (mul_le_mul_of_nonneg_left hωle hk0)
    have hz_cont_on : ContinuousOn z (Icc t a) := by
      simpa [uIcc_of_le hta] using hz_ac.continuousOn
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (by exact ⟨t, left_mem_Icc.mpr hta⟩) hz_cont_on
    set M := z x0 with hMdef
    have hz_mem : ∀ r ∈ Icc t a, z r ∈ Icc ε M := fun r hr =>
      ⟨hz_ge r hr, hmax hr⟩
    have hω1_cont : ContinuousOn (fun u => 1 / ω u) (Icc ε M) := by
      have hωcont' : ContinuousOn ω (Icc ε M) :=
        ContinuousOn.mono hω_cont (fun u hu => mem_Ici.mpr (le_trans hε.le hu.1))
      have hne : ∀ u ∈ Icc ε M, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u (lt_of_lt_of_le hε hu.1))
      exact (continuousOn_const.div hωcont' hne)
    have hH_strict : ∀ r ∈ Icc ε M, HasStrictDerivAt H (1 / ω r) r := by
      intro r hr
      have hint : IntervalIntegrable (fun u => 1 / ω u) volume ε r := by
        rw [intervalIntegrable_iff]
        refine (ContinuousOn.integrableOn_compact isCompact_uIcc ?_).mono_set uIoc_subset_uIcc
        exact hω1_cont.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)
      have hr_pos : 0 < r := lt_of_lt_of_le hε hr.1
      have hcont1 : ContinuousOn (fun u => 1 / ω u) (Ioi 0) := by
        have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
        have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
        exact continuousOn_const.div hωc hne
      have hmeas : StronglyMeasurableAtFilter (fun u => 1 / ω u) (𝓝 r) :=
        ⟨Ioi 0, Ioi_mem_nhds hr_pos, hcont1.aestronglyMeasurable measurableSet_Ioi⟩
      have hcont_at : ContinuousAt (fun u => 1 / ω u) r := by
        have hω_at : ContinuousAt ω r :=
          (hω_cont r (mem_Ici.mpr hr_pos.le)).continuousAt (Ici_mem_nhds hr_pos)
        have hinv : ContinuousAt ω⁻¹ r := hω_at.inv₀ (ne_of_gt (hω_pos r hr_pos))
        have heq : (fun u => 1 / ω u) = ω⁻¹ := by funext u; simp
        rw [heq]
        exact hinv
      exact integral_hasStrictDerivAt_right hint hmeas hcont_at
    have hH_diff : DifferentiableOn ℝ H (Icc ε M) := by
      intro r hr
      exact (hH_strict r hr).hasDerivAt.differentiableAt.differentiableWithinAt
    have hH_deriv_bound : ∃ C, ∀ r ∈ Icc ε M, ‖deriv H r‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hω1_cont
      exact ⟨max C 0, fun r hr => by
        have hd : deriv H r = 1 / ω r := (hH_strict r hr).hasDerivAt.deriv
        rw [hd]
        exact le_trans (hC r hr) (le_max_left _ _)⟩
    obtain ⟨C, hC⟩ := hH_deriv_bound
    have hH_lip : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ H (Icc ε M) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro x hx y hy
      have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
        (fun r hr => (hH_strict r hr).hasDerivAt.differentiableAt)
        (fun r hr => le_trans (hC r hr) (le_max_left C 0)) (convex_Icc ε M) hx hy
      have hle2 : |H x - H y| ≤ max C 0 * |x - y| := by
        rw [abs_sub_comm (H x) (H y), abs_sub_comm x y]
        exact hle
      rw [Real.dist_eq, Real.dist_eq]
      change |H x - H y| ≤ max C 0 * |x - y|
      exact hle2
    have hG_ac : AbsolutelyContinuousOnInterval (fun r => H (z r)) t a :=
      hH_lip.comp_absolutelyContinuousOnInterval (by
        intro r hr
        exact hz_mem r (by simpa [uIcc_of_le hta] using hr)) hz_ac
    have hG_deriv_le : ∀ᵐ r ∂volume, r ∈ Icc t a → -(deriv (fun r => H (z r)) r) ≤ k r := by
      filter_upwards [hz_diff, hz_bound] with r hd hb hr
      have hz' : HasDerivAt z (deriv z r) r := (hd hr).hasDerivAt
      have hle_z : |deriv z r| ≤ k r * ω (z r) := hb hr (deriv z r) hz'
      have hzmem : z r ∈ Icc ε M := hz_mem r hr
      have hH_at : HasStrictDerivAt H (1 / ω (z r)) (z r) := hH_strict (z r) hzmem
      have hchain : HasDerivAt (fun r => H (z r)) ((1 / ω (z r)) * deriv z r) r :=
        (hH_at.hasDerivAt).comp r (hd hr).hasDerivAt
      have hder : deriv (fun r => H (z r)) r = (1 / ω (z r)) * deriv z r := hchain.deriv
      rw [hder]
      have hle : -((1 / ω (z r)) * deriv z r) ≤ k r := by
        have hωz : ω (z r) ≠ 0 := ne_of_gt (hω_pos (z r) (lt_of_lt_of_le hε hzmem.1))
        have h1 : (1 / ω (z r)) * ω (z r) = 1 := by field_simp [hωz]
        have hpos1 : 0 < 1 / ω (z r) :=
          one_div_pos.mpr (hω_pos (z r) (lt_of_lt_of_le hε hzmem.1))
        have hk0 : 0 ≤ k r := hk_nonneg r
        have hle' : -((1 / ω (z r)) * deriv z r) ≤ (1 / ω (z r)) * |deriv z r| := by
          have hle0 : -((1 / ω (z r)) * deriv z r) ≤ |(1 / ω (z r)) * deriv z r| := neg_le_abs _
          refine le_trans hle0 ?_
          rw [abs_mul, abs_of_pos hpos1]
        have hle'' : (1 / ω (z r)) * |deriv z r| ≤ k r := by
          have hdvd : (1 / ω (z r)) * |deriv z r| ≤ (1 / ω (z r)) * (k r * ω (z r)) :=
            mul_le_mul_of_nonneg_left hle_z hpos1.le
          have heq : (1 / ω (z r)) * (k r * ω (z r)) = k r := by
            rw [← mul_assoc, mul_comm (1 / ω (z r)) (k r), mul_assoc, h1, mul_one]
          rwa [heq] at hdvd
        exact le_trans hle' hle''
      exact hle
    have hG_ftc : (∫ r in t..a, deriv (fun r => H (z r)) r) = H (z a) - H (z t) :=
      hG_ac.integral_deriv_eq_sub
    have hk_ii : IntervalIntegrable k volume t a := by
      rw [intervalIntegrable_iff]
      exact hk_int.mono_set (uIoc_subset_uIcc.trans hwuIcc)
    have hG_ge : -(∫ r in t..a, deriv (fun r => H (z r)) r) ≤ (∫ r in t..a, k r) := by
      have h1 : (∫ r in t..a, -(deriv (fun r => H (z r)) r)) ≤ (∫ r in t..a, k r) := by
        refine intervalIntegral.integral_mono_ae_restrict hta ?_ hk_ii ?_
        · exact (hG_ac.intervalIntegrable_deriv).neg
        · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact hG_deriv_le
      simpa [intervalIntegral.integral_neg] using h1
    have hza : z a = ε := by dsimp [z]; rw [hwa]; ring
    have hG_za : H (z a) = 0 := by
      show (∫ u in ε..z a, 1 / ω u) = 0
      rw [hza]
      exact intervalIntegral.integral_same
    have hmain : (∫ u in ε..(z t), 1 / ω u) ≤ (∫ r in t..a, k r) := by
      have hstep : H (z t) ≤ (∫ r in t..a, k r) := by
        rw [show H (z t) = -(H (z a) - H (z t)) by rw [hG_za]; ring, ← hG_ftc]
        exact hG_ge
      have hHz : H (z t) = ∫ u in ε..(z t), 1 / ω u := rfl
      rwa [hHz] at hstep
    simpa [z] using hmain
  rcases le_total a t with hat | hta
  · let K : ℝ := ∫ r in a..t, k r
    have hK0 : 0 ≤ K := by
      dsimp [K]
      refine intervalIntegral.integral_nonneg hat ?_
      intro r hr
      exact hk_nonneg r
    have hK_bounds : ∀ ε > 0, (∫ u in ε..(w t + ε), 1 / ω u) ≤ K := fun ε hε => by
      simpa [K] using hfwd ε hε hat
    have hlin : (∫⁻ u in Ioc 0 (w t), ‖(1 / ω u)‖ₑ) < ⊤ := by
      let f : ℕ → ℝ → ℝ≥0∞ := fun n u =>
        (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u
      have hcont1 : ContinuousOn (fun u : ℝ => 1 / ω u) (Ioi 0) := by
        have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
        have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
        exact (continuousOn_const.div hωc hne)
      have hmeas : ∀ n, AEStronglyMeasurable (f n) volume := fun n => by
        have hss : Ioc (1 / (n + 1 : ℝ)) (w t) ⊆ Ioi 0 := by
          intro u hu
          exact lt_trans (by positivity : 0 < 1 / (n + 1 : ℝ)) hu.1
        have hg : AEStronglyMeasurable (fun u => ‖(1 / ω u)‖ₑ)
            (volume.restrict (Ioc (1 / (n + 1 : ℝ)) (w t))) :=
          continuous_enorm.comp_aestronglyMeasurable
            ((hcont1.mono hss).aestronglyMeasurable measurableSet_Ioc)
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
        exact hg
      have hmono : Monotone f := by
        intro n m hnm u
        by_cases hu : u ∈ Ioc (1 / (n + 1 : ℝ)) (w t)
        · have hmem : u ∈ Ioc (1 / (m + 1 : ℝ)) (w t) := by
            refine ⟨?_, hu.2⟩
            have hle' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by
              exact_mod_cast Nat.succ_le_succ hnm
            have hpos_n : 0 < (n + 1 : ℝ) := by positivity
            have hle : (1 / (m + 1 : ℝ)) ≤ (1 / (n + 1 : ℝ)) := by
              rw [one_div, one_div]
              exact inv_anti₀ hpos_n hle'
            exact lt_of_le_of_lt hle hu.1
          show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤
            (Ioc (1 / (m + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
        · have h0 : f n u = 0 := by
            show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
            rw [Set.indicator_of_notMem hu]
          rw [h0]
          exact bot_le
      have hsup : ∀ u, (⨆ n, f n u) = (Ioc 0 (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u := by
        intro u
        by_cases hu : u ∈ Ioc 0 (w t)
        · have hu_pos : 0 < u := hu.1
          have hval_le : ∀ n, f n u ≤ ‖(1 / ω u)‖ₑ := by
            intro n
            by_cases hn : u ∈ Ioc (1 / (n + 1 : ℝ)) (w t)
            · show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤ _
              rw [Set.indicator_of_mem hn]
            · show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤ _
              rw [Set.indicator_of_notMem hn]
              exact bot_le
          have hle_ub : (⨆ n, f n u) ≤ ‖(1 / ω u)‖ₑ := ciSup_le hval_le
          have hge : ‖(1 / ω u)‖ₑ ≤ (⨆ n, f n u) := by
            rcases exists_nat_one_div_lt hu_pos with ⟨N, hN⟩
            have hmem_N : u ∈ Ioc (1 / (N + 1 : ℝ)) (w t) := ⟨hN, hu.2⟩
            have hfN : f N u = ‖(1 / ω u)‖ₑ := by
              show (Ioc (1 / (N + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
              rw [Set.indicator_of_mem hmem_N]
            rw [← hfN]
            exact le_iSup (fun n => f n u) N
          have h_eq : (⨆ n, f n u) = ‖(1 / ω u)‖ₑ := le_antisymm hle_ub hge
          simp [hu, h_eq]
        · have hnot : ∀ n : ℕ, u ∉ Ioc (1 / (n + 1 : ℝ)) (w t) := by
            intro n hn
            exact hu ⟨lt_trans (by positivity : 0 < 1 / (n + 1 : ℝ)) hn.1, hn.2⟩
          have hzero : (⨆ n, f n u) = 0 := by
            refine le_antisymm (ciSup_le ?_) bot_le
            intro n
            have h0 : f n u = 0 := by
              show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
              rw [Set.indicator_of_notMem (hnot n)]
            rw [h0]
          simp [hu, hzero]
      have hlin_eq : ∀ (s : Set ℝ), MeasurableSet s →
          (∀ u ∈ s, 0 < u) → IntegrableOn (fun u => 1 / ω u) s →
          (∫⁻ u in s, ‖(1 / ω u)‖ₑ) = ENNReal.ofReal (∫ u in s, 1 / ω u) := by
        intro s hs hpos_s hint
        have hpos_ae : ∀ᵐ u ∂volume.restrict s, (0 : ℝ) ≤ 1 / ω u := by
          rw [ae_restrict_iff' hs]
          filter_upwards with u hu
          exact le_of_lt (one_div_pos.mpr (hω_pos u (hpos_s u hu)))
        have hnn : ∀ᵐ u ∂volume.restrict s,
            ‖(1 / ω u)‖ₑ = ENNReal.ofReal (1 / ω u) := by
          rw [ae_restrict_iff' hs]
          filter_upwards with u hu
          exact Real.enorm_eq_ofReal (le_of_lt (one_div_pos.mpr (hω_pos u (hpos_s u hu))))
        calc
          (∫⁻ u in s, ‖(1 / ω u)‖ₑ) = ∫⁻ u in s, ENNReal.ofReal (1 / ω u) :=
            lintegral_congr_ae hnn
          _ = ENNReal.ofReal (∫ u in s, 1 / ω u) :=
            (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict s)
              (f := fun u : ℝ => 1 / ω u) hint hpos_ae).symm
      have hlin_le : ∀ n : ℕ, (∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ)
          ≤ ENNReal.ofReal K := by
        intro n
        let s1 : Set ℝ := Ioc (1 / (n + 1 : ℝ)) (w t)
        let s2 : Set ℝ := Ioc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))
        have hsub2 : s1 ⊆ s2 := by
          intro u hu
          have hε' : 0 < 1 / (n + 1 : ℝ) := by positivity
          exact ⟨hu.1, le_trans hu.2 (by linarith [hε'])⟩
        have hle2 : (1 / (n + 1 : ℝ)) ≤ w t + 1 / (n + 1 : ℝ) := by linarith [hwt_pos]
        have hpos_s2 : ∀ u ∈ s2, 0 < u := fun u hu =>
          lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) (le_of_lt hu.1)
        have hint2 : IntegrableOn (fun u : ℝ => 1 / ω u) s2 := by
          have hcont : ContinuousOn (fun u : ℝ => 1 / ω u)
              (Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))) := by
            have hωc : ContinuousOn ω (Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))) :=
              hω_cont.mono fun u hu =>
                mem_Ici.mpr (le_trans (le_of_lt (by positivity : 0 < 1 / (n + 1 : ℝ)))
                  hu.1)
            have hne : ∀ u ∈ Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ)), ω u ≠ 0 :=
              fun u hu => ne_of_gt (hω_pos u (lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) hu.1))
            exact continuousOn_const.div hωc hne
          exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hval : (∫ u in s2, 1 / ω u) ≤ K := by
          have hconv : (∫ u in s2, 1 / ω u) =
              ∫ σ in (1 / (n + 1 : ℝ))..(w t + 1 / (n + 1 : ℝ)), 1 / ω σ :=
            (intervalIntegral.integral_of_le hle2).symm
          rw [hconv]
          exact hK_bounds (1 / (n + 1 : ℝ)) (by positivity)
        have hs1_meas : MeasurableSet s1 := measurableSet_Ioc
        have hs2_meas : MeasurableSet s2 := measurableSet_Ioc
        have hpos_s1 : ∀ u ∈ s1, 0 < u := fun u hu =>
          lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) (le_of_lt hu.1)
        have hint1 : IntegrableOn (fun u : ℝ => 1 / ω u) s1 := hint2.mono_set hsub2
        calc
          (∫⁻ u in s1, ‖(1 / ω u)‖ₑ) ≤ (∫⁻ u in s2, ‖(1 / ω u)‖ₑ) := lintegral_mono_set hsub2
          _ = ENNReal.ofReal (∫ u in s2, 1 / ω u) := hlin_eq s2 hs2_meas hpos_s2 hint2
          _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hval
      calc
        (∫⁻ u in Ioc 0 (w t), ‖(1 / ω u)‖ₑ)
            = ∫⁻ u, (Ioc 0 (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u :=
              (lintegral_indicator measurableSet_Ioc _).symm
        _ = ∫⁻ u, (⨆ n, f n u) :=
          lintegral_congr (fun a => (hsup a).symm)
        _ = ⨆ n : ℕ, ∫⁻ u, f n u :=
          lintegral_iSup' (fun n => (hmeas n).aemeasurable)
            (Eventually.of_forall fun x n m hnm => hmono hnm x)
        _ = ⨆ n : ℕ, ∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ := by
          refine iSup_congr ?_
          intro n
          show (∫⁻ u, (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u)
            = ∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ
          exact lintegral_indicator measurableSet_Ioc _
        _ ≤ ENNReal.ofReal K := ciSup_le hlin_le
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hcontra := hω_div (w t) hwt_pos
    have hint : IntervalIntegrable (fun u => 1 / ω u) volume 0 (w t) := by
      rw [intervalIntegrable_iff, uIoc_of_le hwt_pos.le]
      constructor
      · have h1 : ContinuousOn (fun u : ℝ => 1 / ω u) (Ioi 0) := by
          have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
          have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
          exact continuousOn_const.div hωc hne
        have hss : Ioc 0 (w t) ⊆ Ioi 0 := by
          intro u hu
          exact hu.1
        exact (h1.mono hss).aestronglyMeasurable measurableSet_Ioc
      · simpa [HasFiniteIntegral] using hlin
    exact hcontra hint
  · let K : ℝ := ∫ r in t..a, k r
    have hK0 : 0 ≤ K := by
      dsimp [K]
      refine intervalIntegral.integral_nonneg hta ?_
      intro r hr
      exact hk_nonneg r
    have hK_bounds : ∀ ε > 0, (∫ u in ε..(w t + ε), 1 / ω u) ≤ K := fun ε hε => by
      simpa [K] using hbwd ε hε hta
    have hlin : (∫⁻ u in Ioc 0 (w t), ‖(1 / ω u)‖ₑ) < ⊤ := by
      let f : ℕ → ℝ → ℝ≥0∞ := fun n u =>
        (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u
      have hcont1 : ContinuousOn (fun u : ℝ => 1 / ω u) (Ioi 0) := by
        have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
        have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
        exact (continuousOn_const.div hωc hne)
      have hmeas : ∀ n, AEStronglyMeasurable (f n) volume := fun n => by
        have hss : Ioc (1 / (n + 1 : ℝ)) (w t) ⊆ Ioi 0 := by
          intro u hu
          exact lt_trans (by positivity : 0 < 1 / (n + 1 : ℝ)) hu.1
        have hg : AEStronglyMeasurable (fun u => ‖(1 / ω u)‖ₑ)
            (volume.restrict (Ioc (1 / (n + 1 : ℝ)) (w t))) :=
          continuous_enorm.comp_aestronglyMeasurable
            ((hcont1.mono hss).aestronglyMeasurable measurableSet_Ioc)
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
        exact hg
      have hmono : Monotone f := by
        intro n m hnm u
        by_cases hu : u ∈ Ioc (1 / (n + 1 : ℝ)) (w t)
        · have hmem : u ∈ Ioc (1 / (m + 1 : ℝ)) (w t) := by
            refine ⟨?_, hu.2⟩
            have hle' : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by
              exact_mod_cast Nat.succ_le_succ hnm
            have hpos_n : 0 < (n + 1 : ℝ) := by positivity
            have hle : (1 / (m + 1 : ℝ)) ≤ (1 / (n + 1 : ℝ)) := by
              rw [one_div, one_div]
              exact inv_anti₀ hpos_n hle'
            exact lt_of_le_of_lt hle hu.1
          show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤
            (Ioc (1 / (m + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
        · have h0 : f n u = 0 := by
            show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
            rw [Set.indicator_of_notMem hu]
          rw [h0]
          exact bot_le
      have hsup : ∀ u, (⨆ n, f n u) = (Ioc 0 (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u := by
        intro u
        by_cases hu : u ∈ Ioc 0 (w t)
        · have hu_pos : 0 < u := hu.1
          have hval_le : ∀ n, f n u ≤ ‖(1 / ω u)‖ₑ := by
            intro n
            by_cases hn : u ∈ Ioc (1 / (n + 1 : ℝ)) (w t)
            · show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤ _
              rw [Set.indicator_of_mem hn]
            · show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u ≤ _
              rw [Set.indicator_of_notMem hn]
              exact bot_le
          have hle_ub : (⨆ n, f n u) ≤ ‖(1 / ω u)‖ₑ := ciSup_le hval_le
          have hge : ‖(1 / ω u)‖ₑ ≤ (⨆ n, f n u) := by
            rcases exists_nat_one_div_lt hu_pos with ⟨N, hN⟩
            have hmem_N : u ∈ Ioc (1 / (N + 1 : ℝ)) (w t) := ⟨hN, hu.2⟩
            have hfN : f N u = ‖(1 / ω u)‖ₑ := by
              show (Ioc (1 / (N + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
              rw [Set.indicator_of_mem hmem_N]
            rw [← hfN]
            exact le_iSup (fun n => f n u) N
          have h_eq : (⨆ n, f n u) = ‖(1 / ω u)‖ₑ := le_antisymm hle_ub hge
          simp [hu, h_eq]
        · have hnot : ∀ n : ℕ, u ∉ Ioc (1 / (n + 1 : ℝ)) (w t) := by
            intro n hn
            exact hu ⟨lt_trans (by positivity : 0 < 1 / (n + 1 : ℝ)) hn.1, hn.2⟩
          have hzero : (⨆ n, f n u) = 0 := by
            refine le_antisymm (ciSup_le ?_) bot_le
            intro n
            have h0 : f n u = 0 := by
              show (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u = _
              rw [Set.indicator_of_notMem (hnot n)]
            rw [h0]
          simp [hu, hzero]
      have hlin_eq : ∀ (s : Set ℝ), MeasurableSet s →
          (∀ u ∈ s, 0 < u) → IntegrableOn (fun u => 1 / ω u) s →
          (∫⁻ u in s, ‖(1 / ω u)‖ₑ) = ENNReal.ofReal (∫ u in s, 1 / ω u) := by
        intro s hs hpos_s hint
        have hpos_ae : ∀ᵐ u ∂volume.restrict s, (0 : ℝ) ≤ 1 / ω u := by
          rw [ae_restrict_iff' hs]
          filter_upwards with u hu
          exact le_of_lt (one_div_pos.mpr (hω_pos u (hpos_s u hu)))
        have hnn : ∀ᵐ u ∂volume.restrict s,
            ‖(1 / ω u)‖ₑ = ENNReal.ofReal (1 / ω u) := by
          rw [ae_restrict_iff' hs]
          filter_upwards with u hu
          exact Real.enorm_eq_ofReal (le_of_lt (one_div_pos.mpr (hω_pos u (hpos_s u hu))))
        calc
          (∫⁻ u in s, ‖(1 / ω u)‖ₑ) = ∫⁻ u in s, ENNReal.ofReal (1 / ω u) :=
            lintegral_congr_ae hnn
          _ = ENNReal.ofReal (∫ u in s, 1 / ω u) :=
            (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict s)
              (f := fun u : ℝ => 1 / ω u) hint hpos_ae).symm
      have hlin_le : ∀ n : ℕ, (∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ)
          ≤ ENNReal.ofReal K := by
        intro n
        let s1 : Set ℝ := Ioc (1 / (n + 1 : ℝ)) (w t)
        let s2 : Set ℝ := Ioc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))
        have hsub2 : s1 ⊆ s2 := by
          intro u hu
          have hε' : 0 < 1 / (n + 1 : ℝ) := by positivity
          exact ⟨hu.1, le_trans hu.2 (by linarith [hε'])⟩
        have hle2 : (1 / (n + 1 : ℝ)) ≤ w t + 1 / (n + 1 : ℝ) := by linarith [hwt_pos]
        have hpos_s2 : ∀ u ∈ s2, 0 < u := fun u hu =>
          lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) (le_of_lt hu.1)
        have hint2 : IntegrableOn (fun u : ℝ => 1 / ω u) s2 := by
          have hcont : ContinuousOn (fun u : ℝ => 1 / ω u)
              (Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))) := by
            have hωc : ContinuousOn ω (Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ))) :=
              hω_cont.mono fun u hu =>
                mem_Ici.mpr (le_trans (le_of_lt (by positivity : 0 < 1 / (n + 1 : ℝ)))
                  hu.1)
            have hne : ∀ u ∈ Icc (1 / (n + 1 : ℝ)) (w t + 1 / (n + 1 : ℝ)), ω u ≠ 0 :=
              fun u hu => ne_of_gt (hω_pos u (lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) hu.1))
            exact continuousOn_const.div hωc hne
          exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hval : (∫ u in s2, 1 / ω u) ≤ K := by
          have hconv : (∫ u in s2, 1 / ω u) =
              ∫ σ in (1 / (n + 1 : ℝ))..(w t + 1 / (n + 1 : ℝ)), 1 / ω σ :=
            (intervalIntegral.integral_of_le hle2).symm
          rw [hconv]
          exact hK_bounds (1 / (n + 1 : ℝ)) (by positivity)
        have hs1_meas : MeasurableSet s1 := measurableSet_Ioc
        have hs2_meas : MeasurableSet s2 := measurableSet_Ioc
        have hpos_s1 : ∀ u ∈ s1, 0 < u := fun u hu =>
          lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) (le_of_lt hu.1)
        have hint1 : IntegrableOn (fun u : ℝ => 1 / ω u) s1 := hint2.mono_set hsub2
        calc
          (∫⁻ u in s1, ‖(1 / ω u)‖ₑ) ≤ (∫⁻ u in s2, ‖(1 / ω u)‖ₑ) := lintegral_mono_set hsub2
          _ = ENNReal.ofReal (∫ u in s2, 1 / ω u) := hlin_eq s2 hs2_meas hpos_s2 hint2
          _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hval
      calc
        (∫⁻ u in Ioc 0 (w t), ‖(1 / ω u)‖ₑ)
            = ∫⁻ u, (Ioc 0 (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u :=
              (lintegral_indicator measurableSet_Ioc _).symm
        _ = ∫⁻ u, (⨆ n, f n u) :=
          lintegral_congr (fun a => (hsup a).symm)
        _ = ⨆ n : ℕ, ∫⁻ u, f n u :=
          lintegral_iSup' (fun n => (hmeas n).aemeasurable)
            (Eventually.of_forall fun x n m hnm => hmono hnm x)
        _ = ⨆ n : ℕ, ∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ := by
          refine iSup_congr ?_
          intro n
          show (∫⁻ u, (Ioc (1 / (n + 1 : ℝ)) (w t)).indicator (fun u => ‖(1 / ω u)‖ₑ) u)
            = ∫⁻ u in Ioc (1 / (n + 1 : ℝ)) (w t), ‖(1 / ω u)‖ₑ
          exact lintegral_indicator measurableSet_Ioc _
        _ ≤ ENNReal.ofReal K := ciSup_le hlin_le
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hcontra := hω_div (w t) hwt_pos
    have hint : IntervalIntegrable (fun u => 1 / ω u) volume 0 (w t) := by
      rw [intervalIntegrable_iff, uIoc_of_le hwt_pos.le]
      constructor
      · have h1 : ContinuousOn (fun u : ℝ => 1 / ω u) (Ioi 0) := by
          have hωc : ContinuousOn ω (Ioi 0) := hω_cont.mono (fun u hu => mem_Ici.mpr (le_of_lt hu))
          have hne : ∀ u ∈ Ioi 0, ω u ≠ 0 := fun u hu => ne_of_gt (hω_pos u hu)
          exact continuousOn_const.div hωc hne
        have hss : Ioc 0 (w t) ⊆ Ioi 0 := by
          intro u hu
          exact hu.1
        exact (h1.mono hss).aestronglyMeasurable measurableSet_Ioc
      · simpa [HasFiniteIntegral] using hlin
    exact hcontra hint
