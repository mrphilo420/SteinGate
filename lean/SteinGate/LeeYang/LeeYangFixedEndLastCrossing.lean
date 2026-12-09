/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: `thm:last` (`LastCrossing`) of paper 19, proved

For `afl L < a ≤ 1`, every zero of `Qleft a · L` has negative real part.

Clopen argument on `(afl L, 1]` for the predicate `P a := ∃ z, 0 < Re z ∧ Qleft a z L = 0`:

* `P_stable` (openness): a zero in `Re > 0` persists for nearby `a`.  Uses the quantitative open
  mapping lemma `exists_zero_of_small_center` (a Rouché substitute) and joint continuity of `Qleft`.
* `notP_stable` (closedness): if `¬P a₀` then `¬P a` nearby.  Uses the locally uniform zero bound
  `zero_bound` (from the reversed presentation `Gsc`), the absence of imaginary-axis zeros above
  `afl L`, and a compactness (tube lemma) argument.
* base case `a = 1`: `Qleft 1 z L = (1 + z)^(2(L-1))`, so `¬P 1`.
* `isPreconnected_Ioc` joins the pieces.

No `sorry`, no `native_decide`.
-/
import SteinGate.LeeYang.LeeYangFixedEndLastCrossingBasic
import SteinGate.LeeYang.LeeYangFixedEndLimitAssembly

set_option maxHeartbeats 4000000

namespace SteinGate
namespace FixedEndCylinder
namespace LastCrossingAux

open Complex Metric Filter Topology Set

lemma phi_continuous : Continuous fun p : ℝ × ℂ => ((p.1 : ℂ), p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd

theorem afl_nonneg (L : ℕ) : 0 ≤ afl L := by
  unfold afl
  apply Real.sSup_nonneg
  intro x hx
  exact hx.1.le

/-- Locally uniform zero bound. -/
theorem zero_bound (L : ℕ) {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ R : ℝ, ∀ᶠ a : ℝ in 𝓝 a0, ∀ z : ℂ, Qleft (a : ℂ) z L = 0 → ‖z‖ ≤ R := by
  have hG : Continuous fun p : ℝ × ℂ => Gsc (p.1 : ℂ) p.2 L :=
    Continuous.comp (g := fun p : ℂ × ℂ => Gsc p.1 p.2 L) (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2))
      (Gsc_continuous L) phi_continuous
  have hne : Gsc (a0 : ℂ) 0 L ≠ 0 := Gsc_zero_ne _ (by exact_mod_cast ha0.ne') L
  have hev : ∀ᶠ p in 𝓝 (a0, (0 : ℂ)), Gsc (p.1 : ℂ) p.2 L ≠ 0 :=
    hG.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεb⟩ := hev
  refine ⟨1 / ε, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, ?_⟩
  intro a ha z hz
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at hlt
    have : 0 < 1 / ε := by positivity
    linarith
  have hu : dist z⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv, inv_lt_comm₀ (norm_pos_iff.2 hz0) hε]
    simpa using hlt
  have hpair : dist (a, z⁻¹) (a0, 0) < ε := by
    rw [Prod.dist_eq]
    exact max_lt ha hu
  have hG0 := hεb hpair
  apply hG0
  have e := Qleft_eq_scaled (a : ℂ) z hz0 L
  rw [hz] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hz0)

theorem Qleft_real_continuous (L : ℕ) : Continuous fun p : ℝ × ℂ => Qleft (p.1 : ℂ) p.2 L :=
  Continuous.comp (g := fun p : ℂ × ℂ => Qleft p.1 p.2 L) (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2))
    (Qleft_continuous L) phi_continuous

lemma aux_ineq (x y v : ℂ) : ‖x‖ ≤ ‖y - v‖ + ‖x - y‖ + ‖v‖ := by
  calc ‖x‖ = ‖(y - v) + (x - y) + v‖ := by congr 1; ring
    _ ≤ ‖(y - v) + (x - y)‖ + ‖v‖ := norm_add_le _ _
    _ ≤ (‖y - v‖ + ‖x - y‖) + ‖v‖ := by gcongr; exact norm_add_le _ _

lemma tube_lt {K : Set ℂ} (hK : IsCompact K) {g : ℝ × ℂ → ℝ} (hg : Continuous g) {a0 c : ℝ}
    (h : ∀ z ∈ K, g (a0, z) < c) : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ K, g (a, z) < c :=
  hK.eventually_forall_of_forall_eventually (P := fun a z => g (a, z) < c) fun z hz =>
    hg.continuousAt.eventually_lt continuousAt_const (h z hz)

lemma tube_ne {K : Set ℂ} (hK : IsCompact K) {F : ℝ × ℂ → ℂ} (hF : Continuous F) {a0 : ℝ}
    (h : ∀ z ∈ K, F (a0, z) ≠ 0) : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ K, F (a, z) ≠ 0 :=
  hK.eventually_forall_of_forall_eventually (P := fun a z => F (a, z) ≠ 0) fun z hz =>
    hF.continuousAt.eventually_ne (h z hz)

/-- Openness: a zero in the open right half plane persists. -/
theorem P_stable (L : ℕ) {a0 : ℝ} (ha0 : 0 < a0) {z0 : ℂ} (hz0 : 0 < z0.re)
    (hQ : Qleft (a0 : ℂ) z0 L = 0) :
    ∀ᶠ a : ℝ in 𝓝 a0, ∃ z : ℂ, 0 < z.re ∧ Qleft (a : ℂ) z L = 0 := by
  have hfd : Differentiable ℂ fun z => Qleft (a0 : ℂ) z L := Qleft_differentiable _ L
  have hnot : ¬ (∀ᶠ z in 𝓝 z0, Qleft (a0 : ℂ) z L = 0) := by
    intro h
    have hA : AnalyticOnNhd ℂ (fun z => Qleft (a0 : ℂ) z L) univ :=
      fun z _ => hfd.analyticAt z
    have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z0) h
    obtain ⟨R, hR⟩ := zero_bound L ha0
    have hR0 := hR.self_of_nhds
    have h1 : Qleft (a0 : ℂ) ((|R| + 1 : ℝ) : ℂ) L = 0 := hall (mem_univ _)
    have h2 := hR0 _ h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self R]
  have hiso := ((hfd.analyticAt z0).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0 > 0, ∀ z, z ≠ z0 → dist z z0 < r0 → Qleft (a0 : ℂ) z L ≠ 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
    obtain ⟨ε, hε, h⟩ := hiso
    exact ⟨ε, hε, fun z hne hd => h hd (by simpa using hne)⟩
  set s : ℝ := min (r0 / 2) (z0.re / 2) with hs_def
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ r0 / 2 := min_le_left _ _
  have hs2 : s ≤ z0.re / 2 := min_le_right _ _
  have hsph : ∀ z ∈ sphere z0 s, Qleft (a0 : ℂ) z L ≠ 0 := by
    intro z hz
    rw [mem_sphere] at hz
    exact hr0' z (by rintro rfl; simp at hz; linarith) (by rw [hz]; linarith)
  have hmem : z0 + (s : ℂ) ∈ sphere z0 s := by simp [abs_of_pos hs]
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z0 s).exists_isMinOn ⟨_, hmem⟩
    hfd.continuous.norm.continuousOn
  set ε : ℝ := ‖Qleft (a0 : ℂ) zm L‖ with hε_def
  have hε : 0 < ε := norm_pos_iff.2 (hsph zm hzm)
  have hεle : ∀ z ∈ sphere z0 s, ε ≤ ‖Qleft (a0 : ℂ) z L‖ := fun z hz => isMinOn_iff.1 hmin z hz
  have hcont2 : Continuous fun p : ℝ × ℂ => Qleft (a0 : ℂ) p.2 L :=
    Continuous.comp (g := fun p : ℂ × ℂ => Qleft p.1 p.2 L)
      (f := fun p : ℝ × ℂ => ((a0 : ℂ), p.2)) (Qleft_continuous L)
      (continuous_const.prodMk continuous_snd)
  have htube : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ closedBall z0 s,
      ‖Qleft (a : ℂ) z L - Qleft (a0 : ℂ) z L‖ < ε / 4 :=
    tube_lt (g := fun p : ℝ × ℂ => ‖Qleft (p.1 : ℂ) p.2 L - Qleft (a0 : ℂ) p.2 L‖)
      (isCompact_closedBall z0 s) (((Qleft_real_continuous L).sub hcont2).norm)
      (fun z _ => by
        show ‖Qleft (a0 : ℂ) z L - Qleft (a0 : ℂ) z L‖ < ε / 4
        rw [sub_self, norm_zero]; linarith)
  filter_upwards [htube] with a ha
  have hg0 : ‖Qleft (a : ℂ) z0 L‖ < ε / 4 := by
    have := ha z0 (mem_closedBall_self hs.le)
    rwa [hQ, sub_zero] at this
  obtain ⟨z, hz, hgz⟩ := exists_zero_of_small_center (f := fun z => Qleft (a : ℂ) z L)
    (ε := ε / 2) hs (Qleft_differentiable _ L).differentiableOn
    (by show ‖Qleft (a : ℂ) z0 L‖ < ε / 2 / 2; linarith)
    (by
      intro w hw
      have h1 := ha w (sphere_subset_closedBall hw)
      have h2 := hεle w hw
      have h3 := aux_ineq (Qleft (a0 : ℂ) w L) (Qleft (a : ℂ) w L) (Qleft (a : ℂ) z0 L)
      show ε / 2 ≤ ‖Qleft (a : ℂ) w L - Qleft (a : ℂ) z0 L‖
      rw [norm_sub_rev] at h1
      linarith)
  refine ⟨z, ?_, hgz⟩
  have hd : ‖z - z0‖ ≤ s := by simpa [dist_eq_norm] using hz
  have := Complex.abs_re_le_norm (z - z0)
  rw [Complex.sub_re] at this
  have := (abs_le.1 (this.trans hd)).1
  linarith

/-- No imaginary-axis zero above `afl L` (this is the definition of `afl`, and `a = 1`). -/
theorem no_axis_zero (L : ℕ) {a : ℝ} (ha : afl L < a) (ha1 : a ≤ 1) {z : ℂ} (hz : z.re = 0) :
    Qleft (a : ℂ) z L ≠ 0 := by
  intro hq
  have ha0 : 0 < a := lt_of_le_of_lt (afl_nonneg L) ha
  rcases ha1.lt_or_eq with hlt | heq
  · have hmem : a ∈ sigmaSet L := by
      refine ⟨ha0, hlt, z.im, ?_⟩
      have : (I * (z.im : ℂ)) = z := by
        apply Complex.ext <;> simp [hz]
      rw [this]; exact hq
    have hbdd : BddAbove (sigmaSet L) := ⟨1, fun x hx => hx.2.1.le⟩
    exact absurd (le_csSup hbdd hmem) (not_le.2 ha)
  · subst heq
    simp only [Complex.ofReal_one] at hq
    rw [Qleft_one_closed] at hq
    have hne : 2 * (L - 1) ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hq
      exact one_ne_zero hq
    have := pow_eq_zero_iff hne |>.1 hq
    have hre := congrArg Complex.re this
    simp [hz] at hre

/-- Closedness: absence of a right-half-plane zero persists. -/
theorem notP_stable (L : ℕ) {a0 : ℝ} (h0 : afl L < a0) (h1 : a0 ≤ 1)
    (hn : ¬ ∃ z : ℂ, 0 < z.re ∧ Qleft (a0 : ℂ) z L = 0) :
    ∀ᶠ a : ℝ in 𝓝 a0, ¬ ∃ z : ℂ, 0 < z.re ∧ Qleft (a : ℂ) z L = 0 := by
  have ha0 : 0 < a0 := lt_of_le_of_lt (afl_nonneg L) h0
  obtain ⟨R, hR⟩ := zero_bound L ha0
  have hKc : IsCompact (closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hK : ∀ z ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}, Qleft (a0 : ℂ) z L ≠ 0 := by
    intro z hz hq
    have hre : 0 ≤ z.re := hz.2
    rcases hre.lt_or_eq with hpos | hzero
    · exact hn ⟨z, hpos, hq⟩
    · exact no_axis_zero L h0 h1 hzero.symm hq
  have htube : ∀ᶠ a : ℝ in 𝓝 a0, ∀ z ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re},
      Qleft (a : ℂ) z L ≠ 0 :=
    tube_ne (F := fun p : ℝ × ℂ => Qleft (p.1 : ℂ) p.2 L) hKc (Qleft_real_continuous L) hK
  filter_upwards [hR, htube] with a hRa hta
  rintro ⟨z, hz, hq⟩
  exact hta z ⟨mem_closedBall_zero_iff.2 (hRa z hq), hz.le⟩ hq

end LastCrossingAux

open Complex Metric Filter Topology Set LastCrossingAux

/-- **Theorem `thm:last` (paper 19).**  Above `afl L`, all zeros of `Qleft a · L` have `Re < 0`. -/
theorem lastCrossing : LastCrossing := by
  intro L a ha ha1 z hz
  by_contra hre
  push Not at hre
  have ha0 : 0 < a := lt_of_le_of_lt (afl_nonneg L) ha
  let P : ℝ → Prop := fun b => ∃ w : ℂ, 0 < w.re ∧ Qleft (b : ℂ) w L = 0
  have hP1 : ¬ P 1 := by
    rintro ⟨w, hw, hq⟩
    simp only [Complex.ofReal_one] at hq
    rw [Qleft_one_closed] at hq
    have hne : 2 * (L - 1) ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hq
      exact one_ne_zero hq
    have := pow_eq_zero_iff hne |>.1 hq
    have hre := congrArg Complex.re this
    simp at hre
    linarith
  have hnP : ¬ P a := by
    let u : Set ℝ := {b | ∀ᶠ c in 𝓝 b, P c}
    let v : Set ℝ := {b | ∀ᶠ c in 𝓝 b, ¬ P c}
    have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
    have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
    have hdisj : Disjoint u v := by
      refine Set.disjoint_left.2 fun b hb1 hb2 => ?_
      obtain ⟨c, hc1, hc2⟩ := (hb1.and hb2).exists
      exact hc2 hc1
    have hcover : Ioc (afl L) 1 ⊆ u ∪ v := by
      intro b hb
      by_cases hpb : P b
      · obtain ⟨w, hw, hq⟩ := hpb
        left
        exact P_stable L (lt_of_le_of_lt (afl_nonneg L) hb.1) hw hq
      · right
        exact notP_stable L hb.1 hb.2 hpb
    have h1mem : (1 : ℝ) ∈ Ioc (afl L) 1 := ⟨lt_of_lt_of_le ha ha1, le_rfl⟩
    rcases isPreconnected_Ioc.subset_or_subset hu hv hdisj hcover with h | h
    · exact absurd (h h1mem).self_of_nhds hP1
    · exact (h ⟨ha, ha1⟩).self_of_nhds
  rcases hre.lt_or_eq with hpos | hzero
  · exact hnP ⟨z, hpos, hz⟩
  · exact no_axis_zero L ha ha1 hzero.symm hz

end FixedEndCylinder
end SteinGate
