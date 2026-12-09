/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Generalized Picard Theorem and Parametric Contractions (Pražák 2024, Section 2)

This file formalizes the Generalized Banach Contraction Theorem for parametric operators $\Phi(\lambda, x)$
(Theorem 7) and the Generalized Picard Theorem for parameter-dependent Carathéodory ODEs $x' = f(t, x, p)$
(Theorem 8).

Theorem 8 is restated per the paper-#12 design spec §4.1 (2026-09-16): the source's
hypothesis 3 (continuity of `p ↦ ∫ f(s, x(s), p) ds` from the parameter space into the
continuous functions on `I`) is included in the **pointwise-in-t** form (for each fixed
`x` continuous on `I` and each `t ∈ I`, `p ↦ ∫ s in t0..t, f (s, x s, p)` is continuous);
the continuous-dependence-in-(x0, p0) conclusion of the source is **out of scope** (not
claimed). The proof uses successive approximations with explicit pointwise error bounds
(the `L¹` kernel `m` is only a.e.-Lipschitz, so a genuine contraction in a bounded
function space is unavailable for a general bounded interval `I` — solutions may be
unbounded, e.g. `x' = -1/t` on `(0,1)`), and uniqueness is obtained from a self-contained
zero-constant integral Gronwall inequality (the parallel Gronwall file is developed
independently in another task). The `hParam` hypothesis is included for faithfulness to
the source statement; the existence/uniqueness proof at the fixed parameter `p0` does not
vary the parameter and hence does not use it.

## Roadmap
* GeneralizedBanachContraction — ✔
* GeneralizedPicardTheorem — ✔
* picard_measurable_along_curve — ✔
* picard_integrableOn_along_curve — ✔
* picard_integral_equation_solution — ✔
* picard_gronwall — ✔
-/
import Mathlib
import SteinGate.Caratheodory.CaratheodoryConditions
import SteinGate.Caratheodory.UniquenessGronwall

namespace SteinGate

open Real Set MeasureTheory Filter Bornology intervalIntegral

open MeasureTheory
open scoped Topology ENNReal NNReal

/-- `ACOnInterval` is monotone in the interval. -/
lemma ACOnInterval.mono_set {n : ℕ} (x : ℝ → (Fin n → ℝ)) {I J : Set ℝ} (hIJ : I ⊆ J)
    (hJ : ACOnInterval x J) : ACOnInterval x I := by
  intro ε hε
  rcases hJ ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro k a b hab hpair hlen
  exact h k a b (fun i => ⟨hIJ (hab i).1, hIJ (hab i).2.1, (hab i).2.2⟩) hpair hlen

/-- `ACOnInterval` is invariant under adding a constant. -/
lemma ACOnInterval.const_add {n : ℕ} (c : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) {I : Set ℝ}
    (hx : ACOnInterval x I) : ACOnInterval (fun t => c + x t) I := by
  intro ε hε
  rcases hx ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro k a b hab hpair hlen
  calc
    (∑ i, ‖(c + x (b i)) - (c + x (a i))‖) = ∑ i, ‖x (b i) - x (a i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      abel
    _ ≤ ε := h k a b hab hpair hlen

/-- A Carathéodory solution is continuous on its interval: local absolute continuity on
    compact subintervals gives pointwise continuity (at an endpoint of `I`, continuity is
    meant within `I`). -/
lemma picard_solution_continuousOn {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I)
    (hSol : IsCaratheodorySolution f Ω x I) : ContinuousOn x I := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_cases hb : ∃ b ∈ I, t < b
  · rcases hb with ⟨b, hbI, htb⟩
    by_cases ha : ∃ a ∈ I, a < t
    · rcases ha with ⟨a, haI, hat⟩
      let J : Set ℝ := uIcc a b
      have hJ_sub : J ⊆ I := hI.uIcc_subset haI hbI
      have hAC : ACOnInterval x J := hSol.2.1 J isCompact_uIcc hJ_sub
      have hcontJ : ContinuousOn x J := ac_implies_continuous x J hAC
      have htJ : t ∈ J := mem_uIcc_of_le hat.le htb.le
      rcases (Metric.continuousOn_iff.mp hcontJ) t htJ ε hε with ⟨δ, hδ, hδ'⟩
      refine ⟨min δ (min (t - a) (b - t)), by positivity, ?_⟩
      intro u hu huδ
      have huJ : u ∈ J := by
        have hta : |u - t| < t - a := by
          have : dist u t < t - a := lt_of_lt_of_le huδ ((min_le_right _ _).trans (min_le_left _ _))
          simpa [Real.dist_eq] using this
        have htb' : |u - t| < b - t := by
          have : dist u t < b - t := lt_of_lt_of_le huδ ((min_le_right _ _).trans (min_le_right _ _))
          simpa [Real.dist_eq] using this
        have hua : a ≤ u := by
          have h := abs_lt.mp hta
          linarith
        have hub : u ≤ b := by
          have h := abs_lt.mp htb'
          linarith
        exact mem_uIcc_of_le hua hub
      exact hδ' u huJ (lt_of_lt_of_le huδ (min_le_left _ _))
    · let J : Set ℝ := uIcc t b
      have hJ_sub : J ⊆ I := hI.uIcc_subset ht hbI
      have hAC : ACOnInterval x J := hSol.2.1 J isCompact_uIcc hJ_sub
      have hcontJ : ContinuousOn x J := ac_implies_continuous x J hAC
      have htJ : t ∈ J := mem_uIcc_of_le le_rfl htb.le
      rcases (Metric.continuousOn_iff.mp hcontJ) t htJ ε hε with ⟨δ, hδ, hδ'⟩
      refine ⟨min δ (b - t), by positivity, ?_⟩
      intro u hu huδ
      have huJ : u ∈ J := by
        have htb' : |u - t| < b - t := by
          have : dist u t < b - t := lt_of_lt_of_le huδ (min_le_right _ _)
          simpa [Real.dist_eq] using this
        have hut : t ≤ u := by
          by_contra hut
          exact ha ⟨u, hu, lt_of_not_ge hut⟩
        have hub : u ≤ b := by
          have h := abs_lt.mp htb'
          linarith
        exact mem_uIcc_of_le hut hub
      exact hδ' u huJ (lt_of_lt_of_le huδ (min_le_left _ _))
  · by_cases ha : ∃ a ∈ I, a < t
    · rcases ha with ⟨a, haI, hat⟩
      let J : Set ℝ := uIcc a t
      have hJ_sub : J ⊆ I := hI.uIcc_subset haI ht
      have hAC : ACOnInterval x J := hSol.2.1 J isCompact_uIcc hJ_sub
      have hcontJ : ContinuousOn x J := ac_implies_continuous x J hAC
      have htJ : t ∈ J := mem_uIcc_of_le hat.le le_rfl
      rcases (Metric.continuousOn_iff.mp hcontJ) t htJ ε hε with ⟨δ, hδ, hδ'⟩
      refine ⟨min δ (t - a), by positivity, ?_⟩
      intro u hu huδ
      have huJ : u ∈ J := by
        have hta : |u - t| < t - a := by
          have : dist u t < t - a := lt_of_lt_of_le huδ (min_le_right _ _)
          simpa [Real.dist_eq] using this
        have hua : a ≤ u := by
          have h := abs_lt.mp hta
          linarith
        have hut : u ≤ t := by
          by_contra hut
          exact hb ⟨u, hu, lt_of_not_ge hut⟩
        exact mem_uIcc_of_le hua hut
      exact hδ' u huJ (lt_of_lt_of_le huδ (min_le_left _ _))
    · -- I = {t}
      refine ⟨1, by norm_num, ?_⟩
      intro u hu huδ
      have hut : u = t := by
        by_contra hut
        cases lt_or_gt_of_ne hut with
        | inl hlt => exact ha ⟨u, hu, hlt⟩
        | inr hgt => exact hb ⟨u, hu, hgt⟩
      simpa [hut] using hε

/-- Measurability of `t ↦ f (t, v, p)` for a fixed vector `v` on a compact `J ⊆ I`:
    the Carathéodory cylinders around the points `(t, v)` (`v` arbitrary, since
    `Ω = I ×ˢ univ`) cover `J`, and a.e. measurability glues over a finite subcover. -/
lemma picard_fixedVector_aemeasurable {n : ℕ} {P : Type*}
    (I : Set ℝ) (f : ℝ × (Fin n → ℝ) × P → (Fin n → ℝ))
    (hCAR : ∀ p : P, CaratheodoryFun (fun (t, x) => f (t, x, p)) (I ×ˢ univ))
    (p : P) {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ I) (v : Fin n → ℝ) :
    AEMeasurable (fun t : ℝ => f (t, v, p)) (volume.restrict J) := by
  classical
  have hcyl (t : J) : ∃ δ > 0, ∃ Δ > 0, OpenCylinder t.1 v δ Δ ⊆ I ×ˢ univ ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Ioo (t.1 - δ) (t.1 + δ)) ∧
        (∀ x ∈ Metric.ball v Δ, AEStronglyMeasurable (fun s => f (s, x, p))
          (volume.restrict (Ioo (t.1 - δ) (t.1 + δ)))) ∧
        (∀ᵐ s ∂(volume.restrict (Ioo (t.1 - δ) (t.1 + δ))), ContinuousOn (fun x => f (s, x, p)) (Metric.ball v Δ)) ∧
        (∀ᵐ s ∂(volume.restrict (Ioo (t.1 - δ) (t.1 + δ))), ∀ x ∈ Metric.ball v Δ, ‖f (s, x, p)‖ ≤ m s) :=
    hCAR p ⟨t.1, v⟩ (by exact ⟨hJ_sub t.2, trivial⟩)
  let δ : J → ℝ := fun t => (hcyl t).choose
  have hδpos : ∀ t : J, 0 < δ t := fun t => (hcyl t).choose_spec.1
  have hcover : J ⊆ ⋃ t : J, Ioo (t.1 - δ t) (t.1 + δ t) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    have hδt : 0 < δ ⟨t, ht⟩ := hδpos ⟨t, ht⟩
    constructor <;> linarith
  rcases hJ_comp.elim_finite_subcover (fun t : J => Ioo (t.1 - δ t) (t.1 + δ t))
    (fun t => isOpen_Ioo) hcover with ⟨s, hs⟩
  have hmeas_full (t : J) (ht : t ∈ s) :
      AEStronglyMeasurable (fun u : ℝ => f (u, v, p))
        (volume.restrict (Ioo (t.1 - δ t) (t.1 + δ t))) := by
    rcases (hcyl t).choose_spec with ⟨_, hrest⟩
    rcases hrest with ⟨Δ, hΔpos, _, hm'⟩
    rcases hm' with ⟨_, _, hmeas, _, _⟩
    exact hmeas v (Metric.mem_ball_self hΔpos)
  have hmeas_piece (t : J) (ht : t ∈ s) :
      AEMeasurable (fun u : ℝ => f (u, v, p))
        (volume.restrict (J ∩ Ioo (t.1 - δ t) (t.1 + δ t))) := by
    have hmono : volume.restrict (J ∩ Ioo (t.1 - δ t) (t.1 + δ t)) ≤
        volume.restrict (Ioo (t.1 - δ t) (t.1 + δ t)) :=
      Measure.restrict_mono_set volume (by intro u hu; exact hu.2)
    exact (hmeas_full t ht).aemeasurable.mono_measure hmono
  let pieces : {t : J // t ∈ s} → Set ℝ := fun t => J ∩ Ioo (t.1.1 - δ t.1) (t.1.1 + δ t.1)
  have hJ_eq : J = ⋃ t : {t : J // t ∈ s}, pieces t := by
    ext u
    constructor
    · intro hu
      have hu' := hs hu
      rcases Set.mem_iUnion.mp hu' with ⟨t, hmem1⟩
      rcases Set.mem_iUnion.mp hmem1 with ⟨ht, hmem⟩
      refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
      simpa [pieces] using ⟨hu, hmem⟩
    · intro hu
      rcases Set.mem_iUnion.mp hu with ⟨t, hmem1⟩
      exact hmem1.1
  have hmeas_union : AEMeasurable (fun u : ℝ => f (u, v, p)) (volume.restrict (⋃ t : {t : J // t ∈ s}, pieces t)) := by
    refine AEMeasurable.iUnion (fun t => ?_)
    simpa [pieces] using hmeas_piece t.1 t.2
  rwa [← hJ_eq] at hmeas_union

/-- Composition measurability (Carathéodory superposition): for a continuous curve `x` on a
    compact `J ⊆ I`, the map `t ↦ f (t, x t, p)` is a.e. strongly measurable on `J`.
    Step-function approximations of `x` (`StronglyMeasurable.approx`) converge pointwise;
    the a.e.-Lipschitz bound `hLip` turns this into a.e. convergence of the compositions
    with a uniform rate (the a.e. continuity of `CaratheodoryFun` Def. 2(ii) alone gives
    pointwise a.e. convergence; `hLip` is retained here for the quantitative bound used
    by the Picard iteration, not for measurability per se). -/
lemma picard_measurable_along_curve {n : ℕ} {P : Type*}
    (I : Set ℝ) (f : ℝ × (Fin n → ℝ) × P → (Fin n → ℝ))
    (hCAR : ∀ p : P, CaratheodoryFun (fun (t, x) => f (t, x, p)) (I ×ˢ univ))
    (m : ℝ → ℝ) (_hm : IntegrableOn m I)
    (hLip : ∀ᵐ t ∂(volume.restrict I), ∀ (x y : Fin n → ℝ) (p : P), ‖f (t, x, p) - f (t, y, p)‖ ≤ m t * ‖x - y‖)
    (p : P) {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ I)
    (x : ℝ → (Fin n → ℝ)) (hx_cont : ContinuousOn x J) :
    AEStronglyMeasurable (fun t : ℝ => f (t, x t, p)) (volume.restrict J) := by
  classical
  have hLip_J : ∀ᵐ t ∂(volume.restrict J), ∀ (x y : Fin n → ℝ) (p' : P),
      ‖f (t, x, p') - f (t, y, p')‖ ≤ |m t| * ‖x - y‖ := by
    have hLip_J' : ∀ᵐ t ∂(volume.restrict J), ∀ (x y : Fin n → ℝ) (p' : P),
        ‖f (t, x, p') - f (t, y, p')‖ ≤ m t * ‖x - y‖ :=
      ae_restrict_of_ae_restrict_of_subset hJ_sub hLip
    filter_upwards [hLip_J'] with t ht x y p'
    calc
      ‖f (t, x, p') - f (t, y, p')‖ ≤ m t * ‖x - y‖ := ht x y p'
      _ ≤ |m t| * ‖x - y‖ := by gcongr; exact le_abs_self m t
  have hx_sm : StronglyMeasurable (J.domRestrict x) := hx_cont.domRestrict.stronglyMeasurable
  let φ : ℕ → SimpleFunc J (Fin n → ℝ) := fun k => hx_sm.approx k
  have hφ_tendsto : ∀ t : J, Tendsto (fun k => φ k t) atTop (𝓝 (x t.1)) := hx_sm.tendsto_approx
  let xk : ℕ → ℝ → (Fin n → ℝ) := fun k t => if h : t ∈ J then φ k ⟨t, h⟩ else 0
  have hxk_tendsto : ∀ t : ℝ, t ∈ J → Tendsto (fun k => xk k t) atTop (𝓝 (x t)) := by
    intro t ht
    simpa [xk, ht] using hφ_tendsto ⟨t, ht⟩
  have hterm_meas (k : ℕ) (v : Fin n → ℝ) :
      AEMeasurable (fun t : ℝ => if xk k t = v then f (t, v, p) else 0) (volume.restrict J) := by
    have hcell_meas : MeasurableSet ((fun u : J => u.1) '' (φ k ⁻¹' {v})) := by
      have hsub_meas : MeasurableSet J := hJ_comp.measurableSet
      have hembed : MeasurableEmbedding ((↑) : J → ℝ) := MeasurableEmbedding.subtype_coe hsub_meas
      exact hembed.measurableSet_image.mpr ((φ k).measurableSet_preimage {v})
    have hcell_eq : ∀ t : ℝ, t ∈ J → (t ∈ (fun u : J => u.1) '' (φ k ⁻¹' {v}) ↔ xk k t = v) := by
      intro t ht
      constructor
      · intro hmem
        rcases hmem with ⟨u, hu, rfl⟩
        have hmemJ : u.1 ∈ J := u.2
        have hφ : φ k u = v := by simpa using hu
        simpa [xk, hmemJ] using hφ
      · intro h
        refine ⟨⟨t, ht⟩, ?_, rfl⟩
        simpa [xk, ht] using h
    have hA : AEMeasurable (fun t : ℝ => f (t, v, p)) (volume.restrict J) :=
      picard_fixedVector_aemeasurable I f hCAR p hJ_comp hJ_sub v
    have hA_cell : AEMeasurable (fun t : ℝ => f (t, v, p)) ((volume.restrict J).restrict ((fun u : J => u.1) '' (φ k ⁻¹' {v}))) :=
      hA.restrict
    have hind : AEMeasurable (((fun u : J => u.1) '' (φ k ⁻¹' {v})).indicator (fun t : ℝ => f (t, v, p)))
        (volume.restrict J) :=
      (aemeasurable_indicator_iff hcell_meas).2 hA_cell
    refine hind.congr ?_
    have hJ_ae : ∀ᵐ t ∂(volume.restrict J), t ∈ J := ae_restrict_mem hJ_comp.measurableSet
    filter_upwards [hJ_ae] with t ht
    simp only [Set.indicator_apply]
    by_cases h : t ∈ (fun u : J => u.1) '' (φ k ⁻¹' {v})
    · simp [(hcell_eq t ht).1 h, h]
    · have hne : xk k t ≠ v := by
        intro hv
        exact h ((hcell_eq t ht).2 hv)
      simp [h, hne]
  have hmeas_k (k : ℕ) : AEMeasurable (fun t : ℝ => f (t, xk k t, p)) (volume.restrict J) := by
    have hdecomp : ∀ᵐ t ∂(volume.restrict J),
        f (t, xk k t, p) = ∑ v ∈ (φ k).range, (if xk k t = v then f (t, v, p) else 0) := by
      have hJ_ae : ∀ᵐ t ∂(volume.restrict J), t ∈ J := ae_restrict_mem hJ_comp.measurableSet
      filter_upwards [hJ_ae] with t ht
      have hmem : xk k t ∈ (φ k).range := by
        simp [xk, ht]
      have hone : (∑ v ∈ (φ k).range, (if xk k t = v then f (t, v, p) else 0)) = f (t, xk k t, p) := by
        calc
          (∑ v ∈ (φ k).range, (if xk k t = v then f (t, v, p) else 0))
              = (if xk k t = xk k t then f (t, xk k t, p) else 0) := by
                exact Finset.sum_eq_single (xk k t)
                  (fun b hb hne => by
                    have hne' : xk k t ≠ b := fun h => hne h.symm
                    simp [hne'])
                  (fun hnot => False.elim (hnot hmem))
          _ = f (t, xk k t, p) := by simp
      exact hone.symm
    have hsum_meas : AEMeasurable (fun t : ℝ => ∑ v ∈ (φ k).range, (if xk k t = v then f (t, v, p) else 0))
        (volume.restrict J) := by
      refine Finset.induction_on (φ k).range ?_ ?_
      · simp
      · intro v s hvs ih
        have hsum_eq : (fun t : ℝ => ∑ x ∈ insert v s, (if xk k t = x then f (t, x, p) else 0))
            = (fun t : ℝ => (if xk k t = v then f (t, v, p) else 0))
              + fun t : ℝ => ∑ x ∈ s, (if xk k t = x then f (t, x, p) else 0) := by
          funext t
          simp [Finset.sum_insert hvs]
        rw [hsum_eq]
        exact (hterm_meas k v).add ih
    refine hsum_meas.congr ?_
    exact EventuallyEq.symm hdecomp
  have hconv : ∀ᵐ t ∂(volume.restrict J),
      Tendsto (fun k => f (t, xk k t, p)) atTop (𝓝 (f (t, x t, p))) := by
    have hJ_ae : ∀ᵐ t ∂(volume.restrict J), t ∈ J := ae_restrict_mem hJ_comp.measurableSet
    filter_upwards [hLip_J, hJ_ae] with t ht hmemJ
    have hle : ∀ k, ‖f (t, xk k t, p) - f (t, x t, p)‖ ≤ |m t| * ‖xk k t - x t‖ := fun k =>
      ht (xk k t) (x t) p
    have hxk0 : Tendsto (fun k => xk k t - x t) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => (x t : Fin n → ℝ)) atTop (𝓝 (x t)) := tendsto_const_nhds
      simpa using (hxk_tendsto t hmemJ).sub hc
    have hnorm_xk : Tendsto (fun k => ‖xk k t - x t‖) atTop (𝓝 0) := by
      simpa using hxk0.norm
    have hrhs0 : Tendsto (fun k => |m t| * ‖xk k t - x t‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hnorm_xk)
    have hnorm : Tendsto (fun k => ‖f (t, xk k t, p) - f (t, x t, p)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hrhs0
        (fun k => norm_nonneg (f (t, xk k t, p) - f (t, x t, p))) hle
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hmeas_k k).aestronglyMeasurable) hconv

/-- Pražák Theorem 7 (Generalized Banach Contraction Theorem):
    Let `Λ, X` be metric spaces, where `X` is complete and non-empty.
    Let `Φ : Λ × X → X` be continuous in `λ` for each fixed `x`, and satisfy uniform contraction:
    `∃ κ ∈ (0, 1), ∀ λ x y, ‖Φ(λ, x) - Φ(λ, y)‖ ≤ κ ‖x - y‖`.
    Then:
    (i) For each `λ ∈ Λ`, there is a unique fixed point `x(λ) ∈ X` such that `Φ(λ, x(λ)) = x(λ)`.
    (ii) The map `λ ↦ x(λ)` is continuous `Λ → X`.
    (iii) `‖y - x(λ)‖ ≤ (1 - κ)⁻¹ ‖y - Φ(λ, y)‖` for all `λ ∈ Λ, y ∈ X`. -/
theorem generalized_banach_contraction {L X : Type*} [MetricSpace L] [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (Φ : L × X → X) (h_cont : ∀ x : X, Continuous (fun l : L => Φ (l, x)))
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h_contract : ∀ (l : L) (x y : X), dist (Φ (l, x)) (Φ (l, y)) ≤ κ * dist x y) :
    (∀ (l : L), ∃! x : X, Φ (l, x) = x) ∧
    (∃ (x_map : L → X), Continuous x_map ∧ ∀ l, Φ (l, x_map l) = x_map l) ∧
    (∀ (x_map : L → X), (∀ l, Φ (l, x_map l) = x_map l) →
      ∀ (l : L) (y : X), dist y (x_map l) ≤ (1 - κ)⁻¹ * dist y (Φ (l, y))) := by
  let κ' : ℝ≥0 := ⟨κ, hκ0.le⟩
  have hκ'_lt_one : κ' < (1 : ℝ≥0) := by exact_mod_cast hκ1
  have h_fixed (l : L) : ∃! x : X, Φ (l, x) = x := by
    let f := fun x : X => Φ (l, x)
    have h_contract_l : LipschitzWith κ' f :=
      LipschitzWith.of_dist_le_mul (fun x y => h_contract l x y)
    have h_contracting : ContractingWith κ' f := ⟨hκ'_lt_one, h_contract_l⟩
    have hx : edist (Classical.arbitrary X) (f (Classical.arbitrary X)) ≠ ∞ := by
      simp
    have h_exists := h_contracting.exists_fixedPoint (Classical.arbitrary X) hx
    rcases h_exists with ⟨y, hy, hy_tendsto, hy_dist⟩
    have h_unique : ∀ z, f z = z → z = y := by
      intro z hz
      have h_noninf : edist y z ≠ ∞ := by simp
      rcases h_contracting.eq_or_edist_eq_top_of_fixedPoints hy (by
        simpa [Function.IsFixedPt] using hz) with (h | h)
      · exact h.symm
      · exfalso; exact h_noninf h
    exact ⟨y, hy, h_unique⟩
  have h_exists_map : ∃ x_map : L → X, ∀ l, Φ (l, x_map l) = x_map l :=
    ⟨fun l => (h_fixed l).choose, fun l => (h_fixed l).choose_spec.1⟩
  rcases h_exists_map with ⟨x_map, h_fixed_map⟩
  have h_cont_map : Continuous x_map := by
    rw [Metric.continuous_iff]
    intro l ε hε
    let δ := (1 - κ) * ε
    have hδ_pos : 0 < δ := by nlinarith
    have h_cont_at_l : ContinuousAt (fun l' : L => Φ (l', x_map l)) l :=
      h_cont (x_map l) |>.continuousAt
    have h_ball_mem : Metric.ball (Φ (l, x_map l)) (δ / 2) ∈ 𝓝 (Φ (l, x_map l)) :=
      Metric.ball_mem_nhds _ (by nlinarith)
    have h_preimage : (fun l' : L => Φ (l', x_map l))⁻¹' (Metric.ball (Φ (l, x_map l)) (δ / 2)) ∈ 𝓝 l :=
      h_cont_at_l h_ball_mem
    rcases Metric.mem_nhds_iff.mp h_preimage with ⟨η, hη_pos, hη⟩
    refine ⟨η, hη_pos, ?_⟩
    intro l' hl'
    have h_approx : dist (x_map l') (x_map l) ≤ (1 - κ)⁻¹ * dist (Φ (l', x_map l)) (Φ (l, x_map l)) := by
      have h_fixed_l' : Φ (l', x_map l') = x_map l' := h_fixed_map l'
      have h_fixed_l : Φ (l, x_map l) = x_map l := h_fixed_map l
      have h_triangle : dist (x_map l') (x_map l) ≤ κ * dist (x_map l') (x_map l) + dist (Φ (l', x_map l)) (Φ (l, x_map l)) := by
        calc
          dist (x_map l') (x_map l) = dist (Φ (l', x_map l')) (Φ (l, x_map l)) := by rw [h_fixed_l', h_fixed_l]
          _ ≤ dist (Φ (l', x_map l')) (Φ (l', x_map l)) + dist (Φ (l', x_map l)) (Φ (l, x_map l)) := dist_triangle _ _ _
          _ ≤ κ * dist (x_map l') (x_map l) + dist (Φ (l', x_map l)) (Φ (l, x_map l)) := by
            gcongr; exact h_contract l' _ _
      have hpos : 0 < 1 - κ := by nlinarith
      have hineq : (1 - κ) * dist (x_map l') (x_map l) ≤ dist (Φ (l', x_map l)) (Φ (l, x_map l)) := by
        nlinarith
      calc
        dist (x_map l') (x_map l) = (1 - κ)⁻¹ * ((1 - κ) * dist (x_map l') (x_map l)) := by
          field_simp [hpos.ne']
        _ ≤ (1 - κ)⁻¹ * dist (Φ (l', x_map l)) (Φ (l, x_map l)) := by gcongr
    have h_ball : dist (Φ (l', x_map l)) (Φ (l, x_map l)) < δ / 2 := by
      have h_mem : l' ∈ (fun l' : L => Φ (l', x_map l))⁻¹' (Metric.ball (Φ (l, x_map l)) (δ / 2)) :=
        hη (Metric.mem_ball.mpr (by simpa [dist_comm] using hl'))
      simpa [Metric.mem_ball, dist_comm] using h_mem
    have : dist (x_map l') (x_map l) < ε := by
      calc
        dist (x_map l') (x_map l) ≤ (1 - κ)⁻¹ * dist (Φ (l', x_map l)) (Φ (l, x_map l)) := h_approx
        _ < (1 - κ)⁻¹ * (δ / 2) := by gcongr
        _ = (1 - κ)⁻¹ * ((1 - κ) * ε / 2) := by rfl
        _ = (1 - κ)⁻¹ * (1 - κ) * (ε / 2) := by ring
        _ = 1 * (ε / 2) := by rw [inv_mul_cancel₀ (by nlinarith [hκ1] : 1 - κ ≠ 0)]
        _ = ε / 2 := by simp
        _ < ε := by nlinarith
    exact Metric.mem_ball.mpr this
  have h_error : ∀ (x_map' : L → X), (∀ l, Φ (l, x_map' l) = x_map' l) →
      ∀ (l : L) (y : X), dist y (x_map' l) ≤ (1 - κ)⁻¹ * dist y (Φ (l, y)) := by
    intro x_map' h_fixed' l y
    have h_triangle : dist y (x_map' l) ≤ dist y (Φ (l, y)) + κ * dist y (x_map' l) := by
      calc
        dist y (x_map' l) = dist y (Φ (l, x_map' l)) := by rw [h_fixed' l]
        _ ≤ dist y (Φ (l, y)) + dist (Φ (l, y)) (Φ (l, x_map' l)) := dist_triangle _ _ _
        _ ≤ dist y (Φ (l, y)) + κ * dist y (x_map' l) := by gcongr; exact h_contract l _ _
    have hpos : 0 < 1 - κ := by nlinarith
    have hineq : (1 - κ) * dist y (x_map' l) ≤ dist y (Φ (l, y)) := by nlinarith
    calc
      dist y (x_map' l) = (1 - κ)⁻¹ * ((1 - κ) * dist y (x_map' l)) := by
        field_simp [hpos.ne']
      _ ≤ (1 - κ)⁻¹ * dist y (Φ (l, y)) := by gcongr
  refine ⟨h_fixed, ⟨x_map, h_cont_map, h_fixed_map⟩, h_error⟩

/-- Norm bound for a signed interval integral of a function dominated by `m * D` on `[l, r]`. -/
lemma picard_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (m : ℝ → ℝ) (D l r a b : ℝ) (hD0 : 0 ≤ D) (hm_nn : ∀ s, 0 ≤ m s)
    (hm_int : IntegrableOn m (Icc l r))
    (hg : ∀ᵐ s ∂(volume.restrict (Icc l r)), ‖g s‖ ≤ m s * D)
    (hla : l ≤ a) (har : a ≤ r) (hlb : l ≤ b) (hbr : b ≤ r) :
    ‖∫ s in a..b, g s‖ ≤ D * ∫ s in Icc l r, m s := by
  have hlr : l ≤ r := hla.trans har
  have hmI : IntervalIntegrable m volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]; exact hm_int
  have hmD : IntervalIntegrable (fun s => m s * D) volume l r := hmI.mul_const D
  have hfull : ∫ s in Icc l r, m s = ∫ s in l..r, m s := by
    rw [intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]
  have hD : ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ r → ‖∫ s in a..b, g s‖ ≤ D * ∫ s in Icc l r, m s := by
    intro a b hla hab hbr
    have hg' : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc a b → ‖g s‖ ≤ m s * D := by
      have : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc l r → ‖g s‖ ≤ m s * D :=
        (ae_restrict_iff' measurableSet_Icc).1 hg
      filter_upwards [this] with s hs hs'
      exact hs ⟨hla.trans hs'.1.le, hs'.2.trans hbr⟩
    have hmDab : IntervalIntegrable (fun s => m s * D) volume a b :=
      hmD.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hlr]; exact Icc_subset_Icc hla hbr)
    refine (norm_integral_le_of_norm_le hab hg' hmDab).trans ?_
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc l r)] fun s => m s * D :=
      Filter.Eventually.of_forall fun s => mul_nonneg (hm_nn s) hD0
    calc ∫ s in a..b, m s * D ≤ ∫ s in l..r, m s * D :=
          intervalIntegral.integral_mono_interval hla hab hbr hnn hmD
      _ = D * ∫ s in Icc l r, m s := by
          rw [intervalIntegral.integral_mul_const, hfull, mul_comm]
  rcases le_total a b with hab | hab
  · exact hD a b hla hab hbr
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact hD b a hlb hab har


lemma picard_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (m : ℝ → ℝ) (l r c : ℝ) (hcl : l ≤ c) (hcr : c ≤ r) (y : E)
    (hm_nn : ∀ s, 0 ≤ m s) (hm_int : IntegrableOn m (Icc l r))
    (hm_half : ∫ s in Icc l r, m s ≤ 1 / 2)
    (hF_int : ∀ x : ℝ → E, ContinuousOn x (Icc l r) → IntegrableOn (fun s => F s (x s)) (Icc l r))
    (hF_lip : ∀ᵐ s ∂(volume.restrict (Icc l r)), ∀ u v, ‖F s u - F s v‖ ≤ m s * ‖u - v‖) :
    ∃ z : ℝ → E, ContinuousOn z (Icc l r) ∧ ∀ t ∈ Icc l r, z t = y + ∫ s in c..t, F s (z s) := by
  have hlr : l ≤ r := hcl.trans hcr
  let ext : C(Icc l r, E) → ℝ → E := fun z => IccExtend hlr z
  have hext_cont : ∀ z, Continuous (ext z) := fun z => z.continuous.Icc_extend'
  have hext_mem : ∀ z t (ht : t ∈ Icc l r), ext z t = z ⟨t, ht⟩ :=
    fun z t ht => IccExtend_of_mem hlr z ht
  have hint : ∀ z, IntervalIntegrable (fun s => F s (ext z s)) volume l r := fun z => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
    exact hF_int _ (hext_cont z).continuousOn
  have hprim : ∀ z, ContinuousOn (fun b => ∫ s in c..b, F s (ext z s)) (Icc l r) := by
    intro z
    have := intervalIntegral.continuousOn_primitive_interval' (hint z) (a := c)
      (by rw [uIcc_of_le hlr]; exact ⟨hcl, hcr⟩)
    rwa [uIcc_of_le hlr] at this
  let Φ : C(Icc l r, E) → C(Icc l r, E) := fun z =>
    ⟨fun t => y + ∫ s in c..(t : ℝ), F s (ext z s),
      continuous_const.add ((hprim z).comp_continuous continuous_subtype_val (fun t => t.2))⟩
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    have hK : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
    rw [hK]
    refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
    have ht := t.2
    have hD0 : 0 ≤ dist z w := dist_nonneg
    show dist (y + ∫ s in c..(t : ℝ), F s (ext z s)) (y + ∫ s in c..(t : ℝ), F s (ext w s)) ≤ _
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · have hb := picard_norm_integral_le (fun s => F s (ext z s) - F s (ext w s)) m (dist z w) l r c t
        hD0 hm_nn hm_int ?_ hcl hcr ht.1 ht.2
      · calc _ ≤ dist z w * ∫ s in Icc l r, m s := hb
          _ ≤ dist z w * (1 / 2) := by gcongr
          _ = 1 / 2 * dist z w := by ring
      · filter_upwards [hF_lip] with s hs
        refine (hs _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (hm_nn s)
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (projIcc l r hlr s)
    · exact (hint z).mono_set (by rw [uIcc_of_le hlr]; exact uIcc_subset_Icc ⟨hcl, hcr⟩ ht)
    · exact (hint w).mono_set (by rw [uIcc_of_le hlr]; exact uIcc_subset_Icc ⟨hcl, hcr⟩ ht)
  have : Nonempty (C(Icc l r, E)) := ⟨0⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := Φ) hΦ
  set zs := ContractingWith.fixedPoint Φ hΦ
  refine ⟨ext zs, (hext_cont zs).continuousOn, fun t ht => ?_⟩
  rw [hext_mem zs t ht]
  have := congrArg (fun q : C(Icc l r, E) => q ⟨t, ht⟩) hfix
  simpa [Φ] using this.symm


/-- `x` solves the Picard integral equation `x t = x0 + ∫_{t0}^t F s (x s) ds` on `A`. -/
def PicardSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (t0 : ℝ) (x0 : E) (x : ℝ → E) (A : Set ℝ) : Prop :=
  ContinuousOn x A ∧ ∀ t ∈ A, x t = x0 + ∫ s in t0..t, F s (x s)

lemma picard_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (K : Set ℝ)
    (hF_int : ∀ p q, Icc p q ⊆ K → ∀ x : ℝ → E, ContinuousOn x (Icc p q) →
      IntegrableOn (fun s => F s (x s)) (Icc p q))
    (t0 : ℝ) (x0 : E) (p q l r c : ℝ) (hAK : Icc p q ⊆ K) (hBK : Icc l r ⊆ K)
    (ht0 : t0 ∈ Icc p q) (hcA : c ∈ Icc p q) (hcB : c ∈ Icc l r)
    (hAB : ∀ t, t ∈ Icc p q → t ∈ Icc l r → t = c)
    (x z : ℝ → E) (hx : PicardSolOn F t0 x0 x (Icc p q))
    (hz : ContinuousOn z (Icc l r)) (hzeq : ∀ t ∈ Icc l r, z t = x c + ∫ s in c..t, F s (z s)) :
    PicardSolOn F t0 x0 (fun t => if t ∈ Icc p q then x t else z t) (Icc p q ∪ Icc l r) := by
  set w : ℝ → E := fun t => if t ∈ Icc p q then x t else z t with hw
  have hzc : z c = x c := by simpa using hzeq c hcB
  have hwA : ∀ t ∈ Icc p q, w t = x t := fun t ht => by simp only [hw, ht, ↓reduceIte]
  have hwB : ∀ t ∈ Icc l r, w t = z t := by
    intro t ht
    by_cases h : t ∈ Icc p q
    · have := hAB t h ht
      subst this
      rw [hwA _ h, hzc]
    · simp only [hw, h, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · exact (hx.1.congr hwA).union_of_isClosed (hz.congr hwB) isClosed_Icc isClosed_Icc
  · have hA_int : ∀ a b, a ∈ Icc p q → b ∈ Icc p q →
        IntervalIntegrable (fun s => F s (w s)) volume a b := by
      intro a b ha hb
      have hsub : uIcc a b ⊆ Icc p q := uIcc_subset_Icc ha hb
      refine IntegrableOn.intervalIntegrable ?_
      have h1 : IntegrableOn (fun s => F s (x s)) (uIcc a b) :=
        (hF_int _ _ (hsub.trans hAK) x (hx.1.mono hsub))
      refine h1.congr_fun (fun s hs => ?_) measurableSet_uIcc
      rw [hwA s (hsub hs)]
    have hB_int : ∀ a b, a ∈ Icc l r → b ∈ Icc l r →
        IntervalIntegrable (fun s => F s (w s)) volume a b := by
      intro a b ha hb
      have hsub : uIcc a b ⊆ Icc l r := uIcc_subset_Icc ha hb
      refine IntegrableOn.intervalIntegrable ?_
      have h1 : IntegrableOn (fun s => F s (z s)) (uIcc a b) :=
        (hF_int _ _ (hsub.trans hBK) z (hz.mono hsub))
      refine h1.congr_fun (fun s hs => ?_) measurableSet_uIcc
      rw [hwB s (hsub hs)]
    rintro t (ht | ht)
    · rw [hwA t ht, hx.2 t ht]
      congr 1
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [hwA s (uIcc_subset_Icc ht0 ht hs)]
    · rw [hwB t ht, hzeq t ht, hx.2 c hcA]
      have h1 : ∫ s in t0..c, F s (x s) = ∫ s in t0..c, F s (w s) := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [hwA s (uIcc_subset_Icc ht0 hcA hs)]
      have h2 : ∫ s in c..t, F s (z s) = ∫ s in c..t, F s (w s) := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [hwB s (uIcc_subset_Icc hcB ht hs)]
      rw [h1, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hA_int _ _ ht0 hcA) (by
          have := hB_int c t hcB ht
          exact this)]


lemma picard_exists_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (m : ℝ → ℝ) (a b t0 : ℝ) (hat : a ≤ t0) (htb : t0 ≤ b) (x0 : E)
    (hm_nn : ∀ s, 0 ≤ m s) (hm_int : IntegrableOn m (Icc a b))
    (hF_int : ∀ p q, Icc p q ⊆ Icc a b → ∀ x : ℝ → E, ContinuousOn x (Icc p q) →
      IntegrableOn (fun s => F s (x s)) (Icc p q))
    (hF_lip : ∀ᵐ s ∂(volume.restrict (Icc a b)), ∀ u v, ‖F s u - F s v‖ ≤ m s * ‖u - v‖) :
    ∃ x : ℝ → E, PicardSolOn F t0 x0 x (Icc a b) := by
  have hab : a ≤ b := hat.trans htb
  have hmI : IntervalIntegrable m volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hm_int
  -- uniform smallness of `∫ m` over short intervals
  have hMc : ContinuousOn (fun t => ∫ s in a..t, m s) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hmI (a := a)
      (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
    rwa [uIcc_of_le hab] at this
  obtain ⟨δ, hδ, hδM⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hMc) (1 / 2) (by norm_num)
  have hhalf : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v - u < δ → ∫ s in Icc u v, m s ≤ 1 / 2 := by
    intro u v hau huv hvb hlen
    have h1 := hδM u ⟨hau, huv.trans hvb⟩ v ⟨hau.trans huv, hvb⟩
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hlen)
    have hmuv : IntervalIntegrable m volume u v := hmI.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hau hvb)
    have hmau : IntervalIntegrable m volume a u := hmI.mono_set (by
      rw [uIcc_of_le (hau.trans le_rfl |>.trans le_rfl), uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl (huv.trans hvb))
    have h2 : (∫ s in a..v, m s) - (∫ s in a..u, m s) = ∫ s in u..v, m s :=
      intervalIntegral.integral_interval_sub_left (hmI.mono_set (by
        rw [uIcc_of_le (hau.trans (huv.trans le_rfl)), uIcc_of_le hab]
        exact Icc_subset_Icc le_rfl hvb)) hmau
    rw [Real.dist_eq, abs_sub_comm, h2] at h1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    exact (le_abs_self _).trans h1.le
  set η : ℝ := δ / 2 with hη
  have hηpos : 0 < η := by positivity
  have key : ∀ k : ℕ, ∃ x : ℝ → E, PicardSolOn F t0 x0 x
      (Icc (max a (t0 - k * η)) (min b (t0 + k * η))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => x0, continuousOn_const, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, max_eq_right hat,
        min_eq_right htb] at ht
      have : t = t0 := le_antisymm ht.2 ht.1
      subst this
      simp
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      have hkη : 0 ≤ (k : ℝ) * η := by positivity
      set p := max a (t0 - k * η) with hp
      set q := min b (t0 + k * η) with hq
      set r' := min b (t0 + ((k + 1 : ℕ) : ℝ) * η) with hr'
      set l' := max a (t0 - ((k + 1 : ℕ) : ℝ) * η) with hl'
      have hk1 : ((k + 1 : ℕ) : ℝ) * η = k * η + η := by push_cast; ring
      have hap : a ≤ p := le_max_left _ _
      have hpt : p ≤ t0 := max_le hat (by linarith)
      have htq : t0 ≤ q := le_min htb (by linarith)
      have hqb : q ≤ b := min_le_left _ _
      have hpq : p ≤ q := hpt.trans htq
      have hqr : q ≤ r' := le_min hqb (by
        have := min_le_right b (t0 + k * η)
        rw [hk1]; linarith)
      have hrb : r' ≤ b := min_le_left _ _
      have htr : t0 ≤ r' := le_min htb (by rw [hk1]; linarith)
      have hl'p : l' ≤ p := max_le hap (by
        have := le_max_right a (t0 - k * η)
        rw [hk1]; linarith)
      have hal' : a ≤ l' := le_max_left _ _
      have hrq : r' - q < δ := by
        by_cases h : b ≤ t0 + k * η
        · have : q = b := min_eq_left h
          have : r' ≤ b := hrb
          linarith
        · replace h := not_le.1 h
          have : q = t0 + k * η := min_eq_right h.le
          have : r' ≤ t0 + (k * η + η) := (min_le_right _ _).trans (by rw [hk1])
          linarith
      have hpl : p - l' < δ := by
        by_cases h : t0 - k * η ≤ a
        · have : p = a := max_eq_left h
          have : a ≤ l' := hal'
          linarith
        · replace h := not_le.1 h
          have : p = t0 - k * η := max_eq_right h.le
          have : t0 - (k * η + η) ≤ l' := by rw [← hk1]; exact le_max_right _ _
          linarith
      -- right extension
      obtain ⟨z, hz, hzeq⟩ := picard_step F m q r' q le_rfl hqr (x q) hm_nn
        (hm_int.mono_set (Icc_subset_Icc (hap.trans hpq) hrb))
        (hhalf q r' (hap.trans hpq) hqr hrb hrq)
        (fun y hy => hF_int q r' (Icc_subset_Icc (hap.trans hpq) hrb) y hy)
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (hap.trans hpq) hrb) hF_lip)
      have hAK : Icc p q ⊆ Icc a b := Icc_subset_Icc hap hqb
      have hglue1 := picard_glue F (Icc a b) hF_int t0 x0 p q q r' q hAK
        (Icc_subset_Icc (hap.trans hpq) hrb) ⟨hpt, htq⟩ ⟨hpq, le_rfl⟩ ⟨le_rfl, hqr⟩
        (fun t ht1 ht2 => le_antisymm ht1.2 ht2.1) x z hx hz hzeq
      rw [Icc_union_Icc_eq_Icc hpq hqr] at hglue1
      set w1 : ℝ → E := fun t => if t ∈ Icc p q then x t else z t with hw1
      -- left extension
      obtain ⟨z', hz', hzeq'⟩ := picard_step F m l' p p hl'p le_rfl (w1 p) hm_nn
        (hm_int.mono_set (Icc_subset_Icc hal' (hpq.trans hqb)))
        (hhalf l' p hal' hl'p (hpq.trans hqb) hpl)
        (fun y hy => hF_int l' p (Icc_subset_Icc hal' (hpq.trans hqb)) y hy)
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hal' (hpq.trans hqb)) hF_lip)
      have hglue2 := picard_glue F (Icc a b) hF_int t0 x0 p r' l' p p (Icc_subset_Icc hap hrb)
        (Icc_subset_Icc hal' (hpq.trans hqb)) ⟨hpt, htr⟩ ⟨le_rfl, hpq.trans hqr⟩ ⟨hl'p, le_rfl⟩
        (fun t ht1 ht2 => le_antisymm ht2.2 ht1.1) w1 z' hglue1 hz' hzeq'
      rw [Set.union_comm, Icc_union_Icc_eq_Icc hl'p (hpq.trans hqr)] at hglue2
      exact ⟨_, hglue2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / η)
  have hkη : b - a ≤ k * η := (div_le_iff₀ hηpos).1 hk
  obtain ⟨x, hx⟩ := key k
  rw [max_eq_left (by linarith), min_eq_left (by linarith)] at hx
  exact ⟨x, hx⟩

/-- Local-Lipschitz hypothesis in compact form: on every compact `J ⊆ I`, `f` is `l`-Lipschitz
in the state with `l ≥ 0` integrable on `J`. -/
def LocLipOn {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  ∀ J : Set ℝ, IsCompact J → J ⊆ I → ∃ l : ℝ → ℝ, (∀ s, 0 ≤ l s) ∧ IntegrableOn l J ∧
    ∀ᵐ t ∂(volume.restrict J), ∀ u v, ‖f (t, u) - f (t, v)‖ ≤ l t * ‖u - v‖

/-- Compact-form local Lipschitz bound implies the per-cylinder form (Definition 6). -/
lemma locLipOn_cylinder {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (I : Set ℝ)
    (hI_open : IsOpen I) (hLip : LocLipOn f I) :
    ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ I ×ˢ (univ : Set (Fin n → ℝ)) →
      ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ I ×ˢ (univ : Set (Fin n → ℝ)) ∧
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x y,
          ‖f (t, x) - f (t, y)‖ ≤ l t * ‖x - y‖) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open t ht
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ I := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  obtain ⟨l, -, hl_int, hl_lip⟩ := hLip _ isCompact_Icc hsub
  refine ⟨ε / 2, by positivity, 1, one_pos, ?_, l, hl_int.mono_set Ioo_subset_Icc_self,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hl_lip⟩
  intro ⟨s, z⟩ hs
  exact ⟨Ioo_subset_Icc_self.trans hsub hs.1, trivial⟩

/-- Uniqueness on the interval of definition: two Carathéodory solutions on `I` with the same
value at `t0 ∈ I` agree on all of `I`. -/
theorem caratheodory_lipschitz_interval_uniqueness {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (I : Set ℝ) (hI_open : IsOpen I)
    (hI_conn : OrdConnected I) (hLip : LocLipOn f I) (t0 : ℝ) (ht0 : t0 ∈ I)
    (x y : ℝ → (Fin n → ℝ))
    (hx : IsCaratheodorySolution f (I ×ˢ univ) x I)
    (hy : IsCaratheodorySolution f (I ×ˢ univ) y I) (hxy : x t0 = y t0) :
    ∀ t ∈ I, x t = y t := fun t ht =>
  caratheodory_generalized_lipschitz_uniqueness f (I ×ˢ univ)
    (locLipOn_cylinder f I hI_open hLip) x y I I hI_conn hI_conn t0 hx hy ⟨ht0, ht0⟩ hxy t ⟨ht, ht⟩

/-- Global existence for Carathéodory systems that are locally `L¹`-Lipschitz on an open
interval `I`: there is a solution defined on all of `I`. -/
theorem caratheodory_lipschitz_global_existence {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (I : Set ℝ) (hI_open : IsOpen I)
    (hI_conn : OrdConnected I) (hCAR : CaratheodoryFun f (I ×ˢ univ))
    (hLip : LocLipOn f I) (t0 : ℝ) (ht0 : t0 ∈ I) (x0 : Fin n → ℝ) :
    ∃ x : ℝ → (Fin n → ℝ), IsCaratheodorySolution f (I ×ˢ univ) x I ∧ x t0 = x0 := by
  set F : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s u => f (s, u) with hF
  have hFint : ∀ p q, Icc p q ⊆ I → ∀ x : ℝ → (Fin n → ℝ), ContinuousOn x (Icc p q) →
      IntegrableOn (fun s => F s (x s)) (Icc p q) := fun p q hpq x hx =>
    caratheodory_integrableOn_compact f (I ×ˢ univ) hCAR x hx
      (fun t ht => ⟨hpq ht, trivial⟩) isCompact_Icc subset_rfl
  have hex : ∀ a b, a ≤ t0 → t0 ≤ b → Icc a b ⊆ I →
      ∃ x : ℝ → (Fin n → ℝ), PicardSolOn F t0 x0 x (Icc a b) := by
    intro a b hat htb hab
    obtain ⟨l, hl_nn, hl_int, hl_lip⟩ := hLip (Icc a b) isCompact_Icc hab
    exact picard_exists_Icc F l a b t0 hat htb x0 hl_nn hl_int
      (fun p q hpq x hx => hFint p q (hpq.trans hab) x hx) hl_lip
  -- a Picard solution on a compact interval is a Carathéodory solution there
  have hcar : ∀ a b x, Icc a b ⊆ I → t0 ∈ Icc a b → PicardSolOn F t0 x0 x (Icc a b) →
      IsCaratheodorySolution f (I ×ˢ univ) x (Icc a b) := by
    intro a b x hab ht0m hx
    rw [caratheodory_integral_equivalence f (I ×ˢ univ) hCAR x (Icc a b) ordConnected_Icc hx.1
      (fun t ht => ⟨hab ht, trivial⟩)]
    intro t1 h1 t2 h2
    have i1 : IntervalIntegrable (fun s => f (s, x s)) volume t0 t1 :=
      (hFint _ _ ((uIcc_subset_Icc ht0m h1).trans hab) x (hx.1.mono (uIcc_subset_Icc ht0m h1))).intervalIntegrable
    have i2 : IntervalIntegrable (fun s => f (s, x s)) volume t0 t2 :=
      (hFint _ _ ((uIcc_subset_Icc ht0m h2).trans hab) x (hx.1.mono (uIcc_subset_Icc ht0m h2))).intervalIntegrable
    rw [hx.2 t1 h1, hx.2 t2 h2, ← intervalIntegral.integral_interval_sub_left i2 i1]
    abel
  have hLipI : LocLipOn f I := hLip
  have huniq : ∀ a b x y, Icc a b ⊆ I → t0 ∈ Icc a b → PicardSolOn F t0 x0 x (Icc a b) →
      PicardSolOn F t0 x0 y (Icc a b) → ∀ t ∈ Icc a b, x t = y t := by
    intro a b x y hab ht0m hx hy
    have hLip' : LocLipOn f (Icc a b) := fun J hJ hJs => hLip J hJ (hJs.trans hab)
    have hopen : ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ I ×ˢ (univ : Set (Fin n → ℝ)) →
      ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ I ×ˢ (univ : Set (Fin n → ℝ)) ∧
      ∃ l : ℝ → ℝ, IntegrableOn l (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x y,
          ‖f (t, x) - f (t, y)‖ ≤ l t * ‖x - y‖) := locLipOn_cylinder f I hI_open hLip
    intro t ht
    exact caratheodory_generalized_lipschitz_uniqueness f (I ×ˢ univ) hopen x y (Icc a b) (Icc a b)
      ordConnected_Icc ordConnected_Icc t0 (hcar a b x hab ht0m hx) (hcar a b y hab ht0m hy)
      ⟨ht0m, ht0m⟩ (by rw [hx.2 t0 ht0m, hy.2 t0 ht0m]; simp) t ⟨ht, ht⟩
  -- global definition by patching
  have hsol : ∀ t ∈ I, ∃ x : ℝ → (Fin n → ℝ),
      PicardSolOn F t0 x0 x (Icc (min t0 t) (max t0 t)) := by
    intro t ht
    exact hex _ _ (min_le_left _ _) (le_max_left _ _) (by
      have := hI_conn.uIcc_subset ht0 ht
      exact this)
  choose! X hX using hsol
  set x : ℝ → (Fin n → ℝ) := fun t => X t t with hx
  have hagree : ∀ a b y, a ≤ t0 → t0 ≤ b → Icc a b ⊆ I → PicardSolOn F t0 x0 y (Icc a b) →
      ∀ t ∈ Icc a b, x t = y t := by
    intro a b y hat htb hab hy t ht
    have htI : t ∈ I := hab ht
    have hsub : Icc (min t0 t) (max t0 t) ⊆ Icc a b :=
      uIcc_subset_Icc ⟨hat, htb⟩ ht
    have ht0m : t0 ∈ Icc (min t0 t) (max t0 t) := ⟨min_le_left _ _, le_max_left _ _⟩
    have := huniq (min t0 t) (max t0 t) (X t) y (hsub.trans hab) ht0m (hX t htI)
      ⟨hy.1.mono hsub, fun s hs => hy.2 s (hsub hs)⟩ t ⟨min_le_right _ _, le_max_right _ _⟩
    exact this
  have hxpic : ∀ a b, a ≤ t0 → t0 ≤ b → Icc a b ⊆ I → PicardSolOn F t0 x0 x (Icc a b) := by
    intro a b hat htb hab
    obtain ⟨y, hy⟩ := hex a b hat htb hab
    have h := hagree a b y hat htb hab hy
    refine ⟨hy.1.congr h, fun t ht => ?_⟩
    rw [h t ht, hy.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [h s (uIcc_subset_Icc ⟨hat, htb⟩ ht hs)]
  have hx0 : x t0 = x0 := by
    have := (hX t0 ht0).2 t0 ⟨min_le_left _ _, le_max_left _ _⟩
    simpa using this
  have hcont : ContinuousOn x I := by
    rw [hI_open.continuousOn_iff]
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open t ht
    have hm1 : t - ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have hm2 : t + ε / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have hsub : Icc (min t0 (t - ε / 2)) (max t0 (t + ε / 2)) ⊆ I := by
      have h1 : min t0 (t - ε / 2) ∈ I := by
        rcases min_choice t0 (t - ε / 2) with h | h <;> rw [h] <;> assumption
      have h2 : max t0 (t + ε / 2) ∈ I := by
        rcases max_choice t0 (t + ε / 2) with h | h <;> rw [h] <;> assumption
      exact hI_conn.out h1 h2
    have hc := (hxpic _ _ (min_le_left _ _) (le_max_left _ _) hsub).1
    refine hc.continuousAt (Icc_mem_nhds ?_ ?_)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨x, ?_, hx0⟩
  rw [caratheodory_integral_equivalence f (I ×ˢ univ) hCAR x I hI_conn hcont
    (fun t ht => ⟨ht, trivial⟩)]
  intro t1 h1 t2 h2
  have haI : min t0 (min t1 t2) ∈ I := by
    rcases min_choice t0 (min t1 t2) with h | h <;> rw [h]
    · exact ht0
    · rcases min_choice t1 t2 with h' | h' <;> rw [h'] <;> assumption
  have hbI : max t0 (max t1 t2) ∈ I := by
    rcases max_choice t0 (max t1 t2) with h | h <;> rw [h]
    · exact ht0
    · rcases max_choice t1 t2 with h' | h' <;> rw [h'] <;> assumption
  set a := min t0 (min t1 t2)
  set b := max t0 (max t1 t2)
  have hat : a ≤ t0 := min_le_left _ _
  have htb : t0 ≤ b := le_max_left _ _
  have hab : Icc a b ⊆ I := hI_conn.out haI hbI
  have hpic := hxpic a b hat htb hab
  have ht0m : t0 ∈ Icc a b := ⟨hat, htb⟩
  have h1' : t1 ∈ Icc a b := ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have h2' : t2 ∈ Icc a b := ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have i1 : IntervalIntegrable (fun s => f (s, x s)) volume t0 t1 :=
    (hFint _ _ ((uIcc_subset_Icc ht0m h1').trans hab) x (hpic.1.mono (uIcc_subset_Icc ht0m h1'))).intervalIntegrable
  have i2 : IntervalIntegrable (fun s => f (s, x s)) volume t0 t2 :=
    (hFint _ _ ((uIcc_subset_Icc ht0m h2').trans hab) x (hpic.1.mono (uIcc_subset_Icc ht0m h2'))).intervalIntegrable
  rw [hpic.2 t1 h1', hpic.2 t2 h2', ← intervalIntegral.integral_interval_sub_left i2 i1]
  abel

/-- Pražák Theorem 8 (Generalized Picard Theorem), existence and uniqueness on the interval
    of definition:
    Let `I ⊂ ℝ` be a bounded open interval, `Π` a metric space of parameters.
    Assume `f(t,x,p)` satisfies Carathéodory conditions in `(t,x)` for fixed `p`,
    is `L¹`-Lipschitz in `x` uniform in `p`, and `p ↦ ∫ f(s, x(s), p) ds` is continuous.
    Then there exists an AC solution `x` to `x' = f(t,x,p0)`, `x(t0) = x0` on all of `I`,
    and it is unique **on `I`**: every Carathéodory solution `y` on `I` with `y t0 = x0`
    coincides with `x` at every point of `I`. (Uniqueness cannot be asserted for the whole
    function `x : ℝ → ℝⁿ`, because a solution on `I` only constrains `x` on `I`; this is the
    standard formulation, cf. Coddington–Levinson Ch. III §10.) Intervals `I` are open here
    because `CaratheodoryFun f (I ×ˢ univ)` forces `I` to be open, and `OrdConnected I` is the
    "interval" hypothesis (without it uniqueness fails on a disconnected `I`). -/
theorem generalized_picard_theorem {n : ℕ} {P : Type*} [MetricSpace P]
    (I : Set ℝ) (hI_conn : OrdConnected I) (hI_bdd : IsBounded I)
    (f : ℝ × (Fin n → ℝ) × P → (Fin n → ℝ))
    (hCAR : ∀ p : P, CaratheodoryFun (fun (t, x) => f (t, x, p)) (I ×ˢ univ))
    (m : ℝ → ℝ) (hm : IntegrableOn m I)
    (hLip : ∀ᵐ t ∂(volume.restrict I), ∀ (x y : Fin n → ℝ) (p : P), ‖f (t, x, p) - f (t, y, p)‖ ≤ m t * ‖x - y‖)
    (t0 : ℝ) (ht0 : t0 ∈ I)
    (hParam : ∀ (x : ℝ → (Fin n → ℝ)) (_ : ContinuousOn x I) (t : ℝ) (_ : t ∈ I),
      Continuous (fun p : P => ∫ s in t0..t, f (s, x s, p)))
    (x0 : Fin n → ℝ) (p0 : P) :
    ∃ x : ℝ → (Fin n → ℝ),
      IsCaratheodorySolution (fun (t, y) => f (t, y, p0)) (I ×ˢ univ) x I ∧ x t0 = x0 ∧
      ∀ y : ℝ → (Fin n → ℝ),
        IsCaratheodorySolution (fun (t, y) => f (t, y, p0)) (I ×ˢ univ) y I → y t0 = x0 →
        ∀ t ∈ I, y t = x t := by
  have hopen : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδ, Δ, hΔ, hcyl, -⟩ := hCAR p0 (t, 0) ⟨ht, trivial⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) ?_
    intro s hs
    exact (hcyl (show (s, (0 : Fin n → ℝ)) ∈ OpenCylinder t 0 δ Δ from
      ⟨by simpa using hs, Metric.mem_ball_self hΔ⟩)).1
  have hLipI : LocLipOn (fun (t, y) => f (t, y, p0)) I := by
    intro J hJ hJI
    refine ⟨fun s => |m s|, fun s => abs_nonneg _, (hm.mono_set hJI).abs, ?_⟩
    have hJ' := ae_restrict_of_ae_restrict_of_subset hJI hLip
    filter_upwards [hJ'] with s hs u v
    exact (hs u v p0).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨x, hx, hx0⟩ := caratheodory_lipschitz_global_existence
    (fun (t, y) => f (t, y, p0)) I hopen hI_conn (hCAR p0) hLipI t0 ht0 x0
  refine ⟨x, hx, hx0, fun y hy hy0 t ht => ?_⟩
  exact caratheodory_lipschitz_interval_uniqueness (fun (t, y) => f (t, y, p0)) I hopen hI_conn
    hLipI t0 ht0 y x hy hx (hy0.trans hx0.symm) t ht

end SteinGate
