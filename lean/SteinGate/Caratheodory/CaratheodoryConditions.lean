/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Carathéodory Conditions and AC Solutions (Pražák 2024, Section 1)

This file formalizes Carathéodory right-hand sides $f \in \mathrm{CAR}(\Omega)$, Carathéodory AC
solutions, Lemma 3 (local integrability along continuous curves), and Lemma 4 (the integral
equation equivalence $x(t_2) - x(t_1) = \int_{t_1}^{t_2} f(s,x(s)) ds$).

## Roadmap
* OpenCylinder — ✔
* CaratheodoryFun — ✔ (Def. 2(ii): a.e.-in-`t` continuity on the whole ball, not only at the centre)
* IsCaratheodorySolution — ✔
* caratheodory_integrableOn_compact — ✔ (Lemma 3)
* caratheodory_integral_equivalence — ✔
* peano_cylinder_shrink — ✔ (cylinder shrinking for Theorem 6)
* euler_frozen_integrable — ✔ (frozen-integrand integrability for Euler steps)
* eulerFwdVal / euler_step_norm_bound / eulerFwdVal_bound — ✔ (forward Euler march + node bound)
* eulerBwdVal / eulerBwdVal_bound — ✔ (backward Euler march mirror, via subagent)
* euler_ball_of_half / euler_int_le_half — ✔ (ball/window-cap micro-helpers)
* eulerFrozen / eulerFrozen_mem — ✔ (frozen node-value map + ball containment)
* eulerFrozen_fwd_cell / eulerFrozen_bwd_cell / eulerFrozen_fwd_tail /
  eulerFrozen_bwd_tail — ✔ (mesh-cell constancy, floor arithmetic)
* euler_node_mem_fwd / euler_node_mem_bwd — ✔ (node ball-membership corollaries)
* eulerFrozen_fwd_piece — ✔ (step-cell ae-transfer + integrability)
* eulerFrozen_integrableOn_fwd — ✔ (forward cover + finite gluing)
* eulerFrozen_bwd_piece / eulerFrozen_integrableOn_bwd — ✔ (backward mirror, via subagent)
* eulerFrozen_integrableOn_compact — ✔ (top J = J⁺ ∪ J⁻ split)
* eulerInterp / eulerInterp_continuousOn — ✔ (interpolant + continuity via L1 AC)
* eulerFrozen_norm_bound — ✔ (majorant bound a.e. on window)
* eulerInterp_mem_closedBall — ✔ (interpolant values in closedBall Δ/2)
* eulerBCF — ✔ (approximant as BCF; note `→ᵇ` notation broken on this toolchain)
* eulerInterp_modulus — ✔ (mesh-independent modulus via telescoping + ∫m AC)
* eulerSeqMesh_pos / eulerSeqMesh_cal / eulerSeq — ✔ (calibrated sequence packaging)
* eulerSeq_range_closedBall / eulerSeq_equicontinuous / eulerSeq_subseq — ✔
  (Ascoli input + uniform-limit extraction)
* eulerFrozen_stepCongr / eulerFrozen_fwd_ae / eulerFrozen_bwd_ae — ✔
  (step integral congruence + constancy-ae wrappers)
* eulerInterp_node_fwd / eulerFrozen_sub_interp_fwd — ✔ (node agreement + V−x bound)
* peano_caratheodory_existence — ✔
-/
import Mathlib
import SteinGate.Caratheodory.AbsolutelyContinuous

namespace SteinGate

open Real Set MeasureTheory Filter
open scoped Topology ENNReal Classical

open MeasureTheory

/-- Open cylinder `Q(t0, x0; δ, Δ) = (t0 - δ, t0 + δ) × U(x0, Δ)` in `ℝ × ℝ^n`. -/
def OpenCylinder {n : ℕ} (t0 : ℝ) (x0 : Fin n → ℝ) (δ Δ : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  (Ioo (t0 - δ) (t0 + δ)) ×ˢ (Metric.ball x0 Δ)

/-- Function `f : ℝ × ℝ^n → ℝ^n` satisfies Carathéodory conditions on `Ω ⊆ ℝ × ℝ^n`
    (Pražák Def. 2): near every point `(t0, x0) ∈ Ω` there is a cylinder on which
    (i) for each fixed `x` in the cross-section ball, `t ↦ f(t, x)` is a.e. strongly
    measurable; (ii) for a.e. `t`, `f(t, ·)` is continuous on the **whole** ball
    `U(x0, Δ)` (not merely at the centre); and (iii) `‖f(t, x)‖ ≤ m(t)` a.e. in `t`
    for all `x` in the ball, with `m ∈ L¹`. -/
def CaratheodoryFun {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ))) : Prop :=
  ∀ (pt : ℝ × (Fin n → ℝ)), pt ∈ Ω →
    ∃ δ > 0, ∃ Δ > 0, OpenCylinder pt.1 pt.2 δ Δ ⊆ Ω ∧
      ∃ (m : ℝ → ℝ), IntegrableOn m (Ioo (pt.1 - δ) (pt.1 + δ)) ∧
        (∀ x ∈ Metric.ball pt.2 Δ, AEStronglyMeasurable (fun t => f (t, x)) (volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ)))) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ContinuousOn (fun x => f (t, x)) (Metric.ball pt.2 Δ)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo (pt.1 - δ) (pt.1 + δ))), ∀ x ∈ Metric.ball pt.2 Δ, ‖f (t, x)‖ ≤ m t)

/-- A function `x : ℝ → ℝ^n` defined on an interval `I` is a Solution to `x' = f(t,x)` in the sense of Carathéodory if:
    (1) `graph x ⊆ Ω`,
    (2) `x ∈ AC_loc(I)`,
    (3) `x'(t) = f(t, x(t))` for a.e. `t ∈ I`. -/
def IsCaratheodorySolution {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, (t, x t) ∈ Ω) ∧
  ACLocOnInterval x I ∧
  (∀ᵐ t ∂(volume.restrict I), HasDerivAt x (f (t, x t)) t)

/-- If `(x, J)` is a Carathéodory solution, then so is `(x, I)` for any `I ⊆ J`. -/
lemma IsCaratheodorySolution.restrict {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (x : ℝ → (Fin n → ℝ)) (I J : Set ℝ)
    (hSol : IsCaratheodorySolution f Ω x J) (hSub : I ⊆ J) : IsCaratheodorySolution f Ω x I := by
  obtain ⟨h_graph, h_ac, h_deriv⟩ := hSol
  refine ⟨fun t ht => h_graph t (hSub ht), ?_, ?_⟩
  · intro K hK_comp hK_sub
    exact h_ac K hK_comp (hK_sub.trans hSub)
  · let N : Set ℝ := {t | ¬ HasDerivAt x (f (t, x t)) t}
    have h_null_J : volume.restrict J N = 0 := by
      rw [MeasureTheory.ae_iff] at h_deriv; exact h_deriv
    have h_null_I : volume.restrict I N = 0 := by
      have h_le_N : volume.restrict I N ≤ volume.restrict J N :=
        Measure.le_iff'.mp (Measure.restrict_mono_set volume hSub) N
      have h_nonneg : 0 ≤ volume.restrict I N := by simp
      apply le_antisymm ?_ h_nonneg
      calc
        volume.restrict I N ≤ volume.restrict J N := h_le_N
        _ = 0 := h_null_J
    rw [MeasureTheory.ae_iff]
    exact h_null_I

/-- Pražák Lemma 3: if `f ∈ CAR(Ω)` and `x` is continuous on `I` with `graph x ⊆ Ω`,
    then `t ↦ f(t, x t)` is integrable on every compact `J ⊆ I`. -/
lemma caratheodory_integrableOn_compact {n : ℕ}
    (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (ℝ × (Fin n → ℝ)))
    (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) {I : Set ℝ} (h_cont : ContinuousOn x I)
    (h_graph : ∀ t ∈ I, (t, x t) ∈ Ω) {J : Set ℝ}
    (hJ_comp : IsCompact J) (hJ_sub : J ⊆ I) :
    IntegrableOn (fun t => f (t, x t)) J := by
  classical
  rcases J.eq_empty_or_nonempty with h | hne
  · subst h
    exact integrableOn_empty
  -- Cylinder data around each point of the curve over `J`
  have hpt (t : J) : ∃ δ > 0, ∃ Δ > 0,
      OpenCylinder t.1 (x t.1) δ Δ ⊆ Ω ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Ioo (t.1 - δ) (t.1 + δ)) ∧
        (∀ y ∈ Metric.ball (x t.1) Δ,
          AEStronglyMeasurable (fun s => f (s, y)) (volume.restrict (Ioo (t.1 - δ) (t.1 + δ)))) ∧
        (∀ᵐ s ∂(volume.restrict (Ioo (t.1 - δ) (t.1 + δ))),
          ContinuousOn (fun y => f (s, y)) (Metric.ball (x t.1) Δ)) ∧
        (∀ᵐ s ∂(volume.restrict (Ioo (t.1 - δ) (t.1 + δ))),
          ∀ y ∈ Metric.ball (x t.1) Δ, ‖f (s, y)‖ ≤ m s) :=
    hCAR (t.1, x t.1) (h_graph t.1 (hJ_sub t.2))
  choose δ hδpos Δ hΔpos _hcyl m hint hmeas _hcont_ae hbound using hpt
  -- Cover the compact graph by the corresponding open cylinders
  have hmap_cont : ContinuousOn (fun t : ℝ => (t, x t)) I :=
    ContinuousOn.prodMk continuousOn_id h_cont
  have hgraph_comp : IsCompact ((fun t : ℝ => (t, x t)) '' J) :=
    IsCompact.image_of_continuousOn hJ_comp (hmap_cont.mono hJ_sub)
  have hgcov : ((fun t : ℝ => (t, x t)) '' J) ⊆
      ⋃ t : J, OpenCylinder t.1 (x t.1) (δ t) (Δ t) := by
    rintro _ ⟨t, ht, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    refine ⟨?_, Metric.mem_ball_self (hΔpos ⟨t, ht⟩)⟩
    rw [Set.mem_Ioo]
    constructor <;> linarith [hδpos ⟨t, ht⟩]
  rcases hgraph_comp.elim_finite_subcover
      (fun t : J => OpenCylinder t.1 (x t.1) (δ t) (Δ t))
      (fun t => isOpen_Ioo.prod Metric.isOpen_ball) hgcov with ⟨s, hs⟩
  -- Pieces of `J` lying in each cylinder (graph-wise); cover `J`, measurable
  let pieces : ↥J → Set ℝ := fun j =>
    ((fun t : ℝ => (t, x t)) ⁻¹'
      OpenCylinder j.1 (x j.1) (δ j) (Δ j)) ∩ J
  have hpiece_meas (j : ↥J) : MeasurableSet (pieces j) := by
    have hopen : IsOpen (OpenCylinder j.1 (x j.1) (δ j) (Δ j)) :=
      isOpen_Ioo.prod Metric.isOpen_ball
    have hJ_cont : ContinuousOn (fun t : ℝ => (t, x t)) J := hmap_cont.mono hJ_sub
    obtain ⟨u, hu_open, hu_eq⟩ := continuousOn_iff'.mp hJ_cont _ hopen
    have heq : pieces j = J ∩ u := by
      show ((fun t : ℝ => (t, x t)) ⁻¹' OpenCylinder j.1 (x j.1) (δ j) (Δ j)) ∩ J = J ∩ u
      rw [hu_eq]
      exact Set.inter_comm u J
    rw [heq]
    exact hJ_comp.measurableSet.inter hu_open.measurableSet
  have hpiece_cover : J = ⋃ j ∈ s, pieces j := by
    ext t
    constructor
    · intro ht
      have hmem : (t, x t) ∈ ⋃ i ∈ s, OpenCylinder i.1 (x i.1) (δ i) (Δ i) :=
        hs ⟨t, ht, rfl⟩
      obtain ⟨j, hjs, hj⟩ := Set.mem_iUnion₂.mp hmem
      refine Set.mem_iUnion₂.mpr ⟨j, hjs, ?_⟩
      exact ⟨hj, ht⟩
    · intro ht
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp ht
      exact hj.2
  -- Measurability of `t ↦ f(t, x t)` on `J` via step-function approximation
  have hJ_x_cont : ContinuousOn x J := h_cont.mono hJ_sub
  have hx_sm : StronglyMeasurable (J.domRestrict x) :=
    hJ_x_cont.domRestrict.stronglyMeasurable
  let φ : ℕ → SimpleFunc J (Fin n → ℝ) := fun k => hx_sm.approx k
  have hφ_tendsto : ∀ t : J, Tendsto (fun k => φ k t) atTop (𝓝 (x t.1)) := hx_sm.tendsto_approx
  let xk : ℕ → ℝ → (Fin n → ℝ) := fun k t => if h : t ∈ J then φ k ⟨t, h⟩ else 0
  have hxk_tendsto : ∀ t : ℝ, t ∈ J → Tendsto (fun k => xk k t) atTop (𝓝 (x t)) := by
    intro t ht
    simpa [xk, ht] using hφ_tendsto ⟨t, ht⟩
  -- Every piece sits inside its cylinder's time window and cross-section ball
  have hsub_pieces (j : ↥J) : pieces j ⊆ Ioo (j.1 - δ j) (j.1 + δ j) := by
    rintro t ⟨ht_cyl, _⟩
    change (t, x t) ∈ (Ioo (j.1 - δ j) (j.1 + δ j)) ×ˢ Metric.ball (x j.1) (Δ j) at ht_cyl
    exact (Set.mem_prod.mp ht_cyl).1
  have hball_mem (j : ↥J) {t : ℝ} (ht : t ∈ pieces j) :
      x t ∈ Metric.ball (x j.1) (Δ j) := by
    obtain ⟨ht_cyl, _⟩ := ht
    change (t, x t) ∈ (Ioo (j.1 - δ j) (j.1 + δ j)) ×ˢ Metric.ball (x j.1) (Δ j) at ht_cyl
    exact (Set.mem_prod.mp ht_cyl).2
  -- On each piece the integrand is an a.e. limit of measurable clamped
  -- approximants, dominated by the Carathéodory bound `m j`
  have hint_piece (j : ↥J) : IntegrableOn (fun t => f (t, x t)) (pieces j) := by
    have hmeas_gk (k : ℕ) :
        AEMeasurable
          (fun t : ℝ => if xk k t ∈ Metric.ball (x j.1) (Δ j) then f (t, xk k t) else 0)
          (volume.restrict (pieces j)) := by
      let vals : Finset (Fin n → ℝ) :=
        (φ k).range.filter (· ∈ Metric.ball (x j.1) (Δ j))
      have hcell_eq (v : Fin n → ℝ) (t : ℝ) (ht : t ∈ pieces j) :
          (t ∈ (fun u : J => u.1) '' ((φ k) ⁻¹' {v}) ↔ xk k t = v) := by
        constructor
        · intro hmem
          rcases hmem with ⟨u, hu, rfl⟩
          have hmemJ : u.1 ∈ J := u.2
          have hφ : φ k u = v := by simpa using hu
          simpa [xk, hmemJ] using hφ
        · intro h
          refine ⟨⟨t, ht.2⟩, ?_, rfl⟩
          simpa [xk, ht.2] using h
      have hind (v : Fin n → ℝ) (hv : v ∈ Metric.ball (x j.1) (Δ j)) :
          AEMeasurable
            (((fun u : J => u.1) '' ((φ k) ⁻¹' {v})).indicator (fun t : ℝ => f (t, v)))
            (volume.restrict (pieces j)) := by
        have hcells_meas : MeasurableSet ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})) := by
          have hembed : MeasurableEmbedding ((↑) : J → ℝ) :=
            MeasurableEmbedding.subtype_coe hJ_comp.measurableSet
          exact hembed.measurableSet_image.mpr ((φ k).measurableSet_preimage {v})
        have hsub :
            ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})) ∩ pieces j
              ⊆ Ioo (j.1 - δ j) (j.1 + δ j) := by
          rintro t ⟨_, ht⟩
          exact hsub_pieces j ht
        have hA : AEMeasurable (fun t : ℝ => f (t, v))
            (volume.restrict (Ioo (j.1 - δ j) (j.1 + δ j))) :=
          (hmeas j v hv).aemeasurable
        have hA_cell : AEMeasurable (fun t : ℝ => f (t, v))
            (volume.restrict (((fun u : J => u.1) '' ((φ k) ⁻¹' {v})) ∩ pieces j)) :=
          hA.mono_measure (Measure.restrict_mono_set volume hsub)
        have hA_cell2 : AEMeasurable (fun t : ℝ => f (t, v))
            ((volume.restrict (pieces j)).restrict ((fun u : J => u.1) '' ((φ k) ⁻¹' {v}))) := by
          rw [Measure.restrict_restrict hcells_meas]
          exact hA_cell
        exact (aemeasurable_indicator_iff hcells_meas).2 hA_cell2
      have hdecomp : ∀ᵐ t ∂(volume.restrict (pieces j)),
          (if xk k t ∈ Metric.ball (x j.1) (Δ j) then f (t, xk k t) else 0)
            = ∑ v ∈ vals,
              ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})).indicator (fun t : ℝ => f (t, v)) t := by
        filter_upwards [ae_restrict_mem (hpiece_meas j)] with t ht
        by_cases hin : xk k t ∈ Metric.ball (x j.1) (Δ j)
        · rw [ite_eq_left hin]
          have hmem : xk k t ∈ (φ k).range := by simp [xk, ht.2]
          have hinF : xk k t ∈ vals := Finset.mem_filter.mpr ⟨hmem, hin⟩
          have hcell_mem : t ∈ (fun u : J => u.1) '' ((φ k) ⁻¹' {xk k t}) := by
            refine ⟨⟨t, ht.2⟩, ?_, rfl⟩
            simp [xk, ht.2]
          simp only [Set.indicator_apply]
          rw [Finset.sum_eq_single (xk k t)
            (fun b _ hne => ite_eq_right fun hcell => hne (((hcell_eq b t ht).1 hcell).symm))
            (fun hnot => False.elim (hnot hinF)),
            ite_eq_left hcell_mem]
        · rw [ite_eq_right hin]
          symm
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [Set.indicator_apply]
          exact ite_eq_right fun hcell => hin <| by
            have hxkv : xk k t = v := (hcell_eq v t ht).1 hcell
            rw [hxkv]
            exact (Finset.mem_filter.mp hv).2
      have hsum_meas : AEMeasurable
          (fun t : ℝ => ∑ v ∈ vals,
            ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})).indicator (fun t : ℝ => f (t, v)) t)
          (volume.restrict (pieces j)) := by
        have hgen : ∀ s ⊆ vals, AEMeasurable
            (fun t : ℝ => ∑ v ∈ s,
              ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})).indicator (fun t : ℝ => f (t, v)) t)
            (volume.restrict (pieces j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            simp
          | insert v s' hvs ih =>
            intro hsub'
            have hv : v ∈ (φ k).range.filter (· ∈ Metric.ball (x j.1) (Δ j)) :=
              hsub' (Finset.mem_insert_self v s')
            have hball : v ∈ Metric.ball (x j.1) (Δ j) := (Finset.mem_filter.mp hv).2
            have hsub2 : s' ⊆ vals := fun x hx => hsub' (Finset.mem_insert_of_mem hx)
            have hsum_eq : (fun t : ℝ => ∑ x ∈ insert v s',
                ((fun u : J => u.1) '' ((φ k) ⁻¹' {x})).indicator (fun t : ℝ => f (t, x)) t)
                = (fun t : ℝ =>
                    ((fun u : J => u.1) '' ((φ k) ⁻¹' {v})).indicator (fun t : ℝ => f (t, v)) t)
                + fun t : ℝ => ∑ x ∈ s',
                    ((fun u : J => u.1) '' ((φ k) ⁻¹' {x})).indicator (fun t : ℝ => f (t, x)) t := by
              funext t
              simp [Finset.sum_insert hvs]
            rw [hsum_eq]
            exact (hind v hball).add (ih hsub2)
        exact hgen vals (fun x hx => hx)
      refine hsum_meas.congr ?_
      exact EventuallyEq.symm hdecomp
    have hconv : ∀ᵐ t ∂(volume.restrict (pieces j)),
        Tendsto (fun k => if xk k t ∈ Metric.ball (x j.1) (Δ j) then f (t, xk k t) else 0)
          atTop (𝓝 (f (t, x t))) := by
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset (hsub_pieces j) (_hcont_ae j),
          ae_restrict_mem (hpiece_meas j)] with t hct ht
      have hball : x t ∈ Metric.ball (x j.1) (Δ j) := hball_mem j ht
      have hevin : ∀ᶠ k in atTop, xk k t ∈ Metric.ball (x j.1) (Δ j) :=
        tendsto_def.mp (hxk_tendsto t ht.2) _
          (Metric.isOpen_ball.mem_nhds hball)
      have hcont_at : ContinuousAt (fun y => f (t, y)) (x t) :=
        hct.continuousAt (Metric.isOpen_ball.mem_nhds hball)
      have hlim : Tendsto (fun k => f (t, xk k t)) atTop (𝓝 (f (t, x t))) :=
        hcont_at.tendsto.comp (hxk_tendsto t ht.2)
      refine Tendsto.congr' ?_ hlim
      exact hevin.mono fun k hk => (ite_eq_left hk).symm
    have hsf : AEStronglyMeasurable (fun t : ℝ => f (t, x t))
        (volume.restrict (pieces j)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hmeas_gk k).aestronglyMeasurable) hconv
    refine Integrable.mono' ((hint j).mono_set (hsub_pieces j)) hsf ?_
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset (hsub_pieces j) (hbound j),
        ae_restrict_mem (hpiece_meas j)] with t ht hmem
    exact ht (x t) (hball_mem j hmem)
  rw [hpiece_cover]
  exact integrableOn_finset_iUnion.mpr (fun i _ => hint_piece i)

/-- Pražák Lemma 4: A continuous function `x : I → ℝ^n` with `graph x ⊆ Ω` is an AC solution
    to `x' = f(t,x)` if and only if it satisfies the integral equation
    `x(t2) - x(t1) = ∫ s in t1..t2, f(s, x(s))` for all `t1, t2 ∈ I`. -/
theorem caratheodory_integral_equivalence {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) (hI : OrdConnected I) (h_cont : ContinuousOn x I)
    (h_graph : ∀ t ∈ I, (t, x t) ∈ Ω) :
    IsCaratheodorySolution f Ω x I ↔
    ∀ (t1 : ℝ), t1 ∈ I → ∀ (t2 : ℝ), t2 ∈ I → x t2 - x t1 = ∫ s in t1..t2, f (s, x s) := by
  constructor
  · intro hSol t1 ht1 t2 ht2
    obtain ⟨_, hACloc, hderiv⟩ := hSol
    have hACt : ACOnInterval x (Set.uIcc t1 t2) :=
      hACloc (Set.uIcc t1 t2) isCompact_uIcc (hI.uIcc_subset ht1 ht2)
    have hvec : AbsolutelyContinuousOnInterval x t1 t2 :=
      ACOnInterval_implies_absolutelyContinuousOnInterval x (Set.uIcc t1 t2)
        Set.ordConnected_uIcc hACt t1 t2 Set.left_mem_uIcc Set.right_mem_uIcc
    have hcomp : ∀ k, AbsolutelyContinuousOnInterval (fun t => x t k) t1 t2 :=
      fun k => absolutelyContinuousOnInterval_apply x t1 t2 hvec k
    have hderiv_uIcc : ∀ᵐ t ∂(volume.restrict (Set.uIoc t1 t2)), HasDerivAt x (f (t, x t)) t :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.uIoc_subset_uIcc.trans (hI.uIcc_subset ht1 ht2)) hderiv
    have hcomp_ae : ∀ k, (fun s => deriv (fun t => x t k) s) =ᵐ[volume.restrict (Set.uIoc t1 t2)]
        (fun s => f (s, x s) k) := by
      intro k
      filter_upwards [hderiv_uIcc] with s hs
      exact (hasDerivAt_pi.mp hs k).deriv
    have hcomp_int : ∀ k, IntervalIntegrable (fun s => deriv (fun t => x t k) s) volume t1 t2 :=
      fun k => (hcomp k).intervalIntegrable_deriv
    have hcomp_ae' : ∀ k, ∀ᵐ s ∂volume, s ∈ Set.uIoc t1 t2 →
        deriv (fun t => x t k) s = f (s, x s) k :=
      fun k => (ae_restrict_iff' measurableSet_uIoc).mp (hcomp_ae k)
    have hf_int : ∀ k, IntervalIntegrable (fun s => f (s, x s) k) volume t1 t2 := by
      intro k
      have hci := hcomp_int k
      rw [intervalIntegrable_iff] at hci ⊢
      exact hci.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hcomp_ae' k))
    have hf_eq : ∀ k, ∫ s in t1..t2, f (s, x s) k = x t2 k - x t1 k := by
      intro k
      rw [← intervalIntegral.integral_congr_ae (hcomp_ae' k)]
      exact (hcomp k).integral_deriv_eq_sub
    have hfvec_int : IntervalIntegrable (fun s => f (s, x s)) volume t1 t2 := by
      constructor
      · exact integrable_pi_iff.mpr (fun k => (hf_int k).1)
      · exact integrable_pi_iff.mpr (fun k => (hf_int k).2)
    have h_ftc : ∫ s in t1..t2, f (s, x s) = x t2 - x t1 := by
      funext k
      have hcomm := (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
        (fun v => by
          have hd := dist_le_pi_dist v 0 k
          simpa [dist_eq_norm] using hd) |>.intervalIntegral_comp_comm hfvec_int
      simp only [LinearMap.mkContinuous_apply, LinearMap.proj_apply] at hcomm
      rw [Pi.sub_apply, ← hf_eq k, ← hcomm]
    exact h_ftc.symm
  · intro hInt
    refine ⟨h_graph, ?_, ?_⟩
    · intro J hJ_comp hJ_sub
      rcases J.eq_empty_or_nonempty with hJ | hJne
      · subst hJ
        intro ε hε
        refine ⟨1, one_pos, fun k a b hab _hpair _hlen => ?_⟩
        rcases k with _ | k
        · rw [Fin.sum_univ_zero]
          exact hε.le
        · exact absurd (hab 0).1 (fun h => (Set.mem_empty_iff_false _).mp h)
      · have hsInfJ : sInf J ∈ J := hJ_comp.sInf_mem hJne
        have hsSupJ : sSup J ∈ J := hJ_comp.sSup_mem hJne
        have hK_sub : Icc (sInf J) (sSup J) ⊆ I :=
          hI.out' (hJ_sub hsInfJ) (hJ_sub hsSupJ)
        have hintK : IntegrableOn (fun s => f (s, x s)) (Icc (sInf J) (sSup J)) :=
          caratheodory_integrableOn_compact f Ω hCAR x h_cont h_graph isCompact_Icc hK_sub
        have hJK : J ⊆ Icc (sInf J) (sSup J) := fun t ht =>
          mem_Icc.2 ⟨csInf_le hJ_comp.bddBelow ht, le_csSup hJ_comp.bddAbove ht⟩
        have hACg :
            ACOnInterval (fun t => ∫ s in sInf J..t, f (s, x s)) (Icc (sInf J) (sSup J)) :=
          L1_indefinite_integral_ac (fun s => f (s, x s)) (Icc (sInf J) (sSup J))
            Set.ordConnected_Icc (sInf J)
            (left_mem_Icc.2 (csInf_le hJ_comp.bddBelow hsSupJ)) hintK
        have hx_eq : ∀ t ∈ Icc (sInf J) (sSup J),
            x t = x (sInf J) + ∫ s in sInf J..t, f (s, x s) := by
          intro t ht
          have h1 := hInt (sInf J) (hJ_sub hsInfJ) t (hK_sub ht)
          calc x t = x (sInf J) + (x t - x (sInf J)) := by abel
            _ = x (sInf J) + ∫ s in sInf J..t, f (s, x s) := by rw [h1]
        have hACx : ACOnInterval x (Icc (sInf J) (sSup J)) := by
          intro ε hε
          obtain ⟨δ, hδ0, hdelta⟩ := hACg ε hε
          refine ⟨δ, hδ0, ?_⟩
          intro k a b hab hpair hlen
          have hsum : (∑ i, ‖x (b i) - x (a i)‖)
              = ∑ i, ‖(∫ s in sInf J..b i, f (s, x s)) - (∫ s in sInf J..a i, f (s, x s))‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hx_eq (b i) (hab i).2.1, hx_eq (a i) (hab i).1]
            have hcancel : (x (sInf J) + ∫ s in sInf J..b i, f (s, x s))
                - (x (sInf J) + ∫ s in sInf J..a i, f (s, x s))
                = (∫ s in sInf J..b i, f (s, x s)) - (∫ s in sInf J..a i, f (s, x s)) := by
              abel
            rw [hcancel]
          rw [hsum]
          exact hdelta k a b hab hpair hlen
        intro ε hε
        obtain ⟨δ, hδ0, hdelta⟩ := hACx ε hε
        exact ⟨δ, hδ0, fun k a b hab hpair hlen =>
          hdelta k a b (fun i => ⟨hJK (hab i).1, hJK (hab i).2.1, (hab i).2.2⟩) hpair hlen⟩
    · have hkey : ∀ t, t ∉ interior I → (∀ w ∈ I, t ≤ w) ∨ (∀ w ∈ I, w ≤ t) := by
        intro t hnint
        by_contra h
        push Not at h
        obtain ⟨⟨w, hwI, hwt⟩, ⟨v, hvI, htv⟩⟩ := h
        have hsub : Icc w v ⊆ I := hI.out' hwI hvI
        have hmem : t ∈ interior I :=
          mem_interior.2 ⟨Ioo w v, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo,
            mem_Ioo.2 ⟨hwt, htv⟩⟩
        exact absurd hmem hnint
      have hmin : Set.Subsingleton {t | t ∈ I ∧ ∀ w ∈ I, t ≤ w} := by
        rintro a ha b hb
        exact le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
      have hmax : Set.Subsingleton {t | t ∈ I ∧ ∀ w ∈ I, w ≤ t} := by
        rintro a ha b hb
        exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
      have hbdry_sub : I \ interior I ⊆
          {t | t ∈ I ∧ ∀ w ∈ I, t ≤ w} ∪ {t | t ∈ I ∧ ∀ w ∈ I, w ≤ t} := by
        rintro t ⟨hti, hn⟩
        rcases hkey t hn with h | h
        · exact Or.inl ⟨hti, h⟩
        · exact Or.inr ⟨hti, h⟩
      have hbdry_fin : (I \ interior I).Finite :=
        (hmin.finite.union hmax.finite).subset hbdry_sub
      have hbdry0 : volume (I \ interior I) = 0 := hbdry_fin.measure_zero volume
      have hbdry_ae : ∀ᵐ t ∂volume, t ∉ I \ interior I := by
        rw [MeasureTheory.ae_iff]
        exact measure_mono_null (fun t ht => Classical.not_not.mp ht) hbdry0
      have hFTC_all : ∀ᵐ t ∂volume, ∀ pq : ℚ × ℚ, (pq.1:ℝ) < pq.2 →
          Icc (pq.1:ℝ) pq.2 ⊆ I → t ∈ Ioo (pq.1:ℝ) pq.2 →
          HasDerivAt x (f (t, x t)) t := by
        rw [ae_all_iff]
        intro pq
        obtain ⟨c, d⟩ := pq
        obtain h | hn := Classical.em ((c:ℝ) < d ∧ Icc (c:ℝ) d ⊆ I)
        · obtain ⟨hlt, hsub⟩ := h
          have hintK : IntegrableOn (fun s => f (s, x s)) (Icc (c:ℝ) d) :=
            caratheodory_integrableOn_compact f Ω hCAR x h_cont h_graph isCompact_Icc hsub
          have hintU : IntegrableOn (fun s => f (s, x s)) (uIcc (c:ℝ) d) := by
            rw [Set.uIcc_of_le hlt.le]
            exact hintK
          have hII : IntervalIntegrable (fun s => f (s, x s)) volume (c:ℝ) d :=
            intervalIntegrable_iff.mpr (hintU.mono Set.uIoc_subset_uIcc le_rfl)
          have hFTC := IntervalIntegrable.ae_hasDerivAt_integral hII
          rw [Set.uIcc_of_le hlt.le] at hFTC
          have hx_eq : ∀ y ∈ I, x y = x (c:ℝ) + ∫ u in (c:ℝ)..y, f (u, x u) := by
            intro y hy
            have h1 := hInt (c:ℝ) (hsub (left_mem_Icc.2 hlt.le)) y hy
            calc x y = x (c:ℝ) + (x y - x (c:ℝ)) := by abel
              _ = x (c:ℝ) + ∫ u in (c:ℝ)..y, f (u, x u) := by rw [h1]
          filter_upwards [hFTC] with t ht
          intro _ _ htIoo
          have htmem : t ∈ Icc (c:ℝ) d := Ioo_subset_Icc_self htIoo
          have hF := ht htmem (c:ℝ) (left_mem_Icc.2 hlt.le)
          have hF2 :
              HasDerivAt (fun y => x (c:ℝ) + ∫ u in (c:ℝ)..y, f (u, x u)) (f (t, x t)) t :=
            HasDerivAt.const_add (x (c:ℝ)) hF
          have hI_nbhd : I ∈ 𝓝 t := by
            refine mem_interior_iff_mem_nhds.1
              (mem_interior.2 ⟨Ioo (c:ℝ) d, ?_, isOpen_Ioo, htIoo⟩)
            exact Ioo_subset_Icc_self.trans hsub
          have hcong : x =ᶠ[𝓝 t] (fun y => x (c:ℝ) + ∫ u in (c:ℝ)..y, f (u, x u)) := by
            filter_upwards [hI_nbhd] with y hy
            exact hx_eq y hy
          exact hF2.congr_of_eventuallyEq hcong
        · refine Filter.Eventually.of_forall fun a hlt hsub _ => ?_
          exact absurd ⟨hlt, hsub⟩ hn
      refine (ae_restrict_iff' hI.measurableSet).2 ?_
      filter_upwards [hFTC_all, hbdry_ae] with t htF htnb
      intro hti
      by_cases hint : t ∈ interior I
      · rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
          with ⟨ε, _εpos, hεball⟩
        obtain ⟨p, _hp1, hp2⟩ := exists_rat_btwn (by linarith : t - ε / 2 < t)
        obtain ⟨q, hq1, _hq2⟩ := exists_rat_btwn (by linarith : t < t + ε / 2)
        have hpq : (p:ℝ) < q := by linarith
        have hpqI : Icc (p:ℝ) q ⊆ I := by
          intro s hsc
          obtain ⟨hsp, hsq⟩ := mem_Icc.1 hsc
          have hds : dist s t < ε := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith
          exact hεball (Metric.mem_ball.2 hds)
        exact htF (p, q) hpq hpqI (mem_Ioo.2 ⟨hp2, hq1⟩)
      · exact absurd ((Set.mem_sdiff t).2 ⟨hti, hint⟩) htnb

/-- Cylinder shrinking (Peano Theorem 6 setup): given CAR cylinder data at `(t0, x0)`,
    shrink the time radius so the majorant's integral over the window is at most `Δ / 2`.
    Any curve starting at `x0` whose increments are bounded by `∫ m` then stays in the ball. -/
lemma peano_cylinder_shrink (t0 : ℝ)
    (δ₀ Δ : ℝ) (hδ₀ : 0 < δ₀) (hΔ : 0 < Δ)
    (m : ℝ → ℝ) (hint : IntegrableOn m (Ioo (t0 - δ₀) (t0 + δ₀))) :
    ∃ δ > 0, δ ≤ δ₀ ∧
      ∫ x in Ioo (t0 - δ) (t0 + δ), ‖m x‖ ∂volume ≤ Δ / 2 := by
  classical
  have hfin : (∫⁻ x, ‖m x‖ₑ ∂(volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀)))) ≠ ⊤ :=
    hint.hasFiniteIntegral.ne
  obtain ⟨δ', hδ'pos, hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : (0 : ℝ) < Δ / 2))
  -- A positive radius `r` with `ofReal r < δ'` (handling `δ' = ⊤`)
  have hr : ∃ r > 0, ENNReal.ofReal r < δ' := by
    by_cases htop : δ' = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨δ'.toReal / 2, by
          have := ENNReal.toReal_pos hδ'pos.ne' htop
          linarith, ?_⟩
      have hpos : 0 < δ'.toReal := ENNReal.toReal_pos hδ'pos.ne' htop
      have hlt : ENNReal.ofReal (δ'.toReal / 2) < ENNReal.ofReal δ'.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at hlt
  obtain ⟨r, hrpos, hrle⟩ := hr
  refine ⟨min δ₀ (r / 2), by positivity, min_le_left _ _, ?_⟩
  set s : Set ℝ := Ioo (t0 - min δ₀ (r / 2)) (t0 + min δ₀ (r / 2)) with hs_def
  have hsub : s ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ₀ (r / 2)]) (by linarith [min_le_left δ₀ (r / 2)])
  have hμs : volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀)) s < δ' := by
    have hmeas : (volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀))) s = volume s := by
      rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub]
    rw [hmeas, Real.volume_Ioo]
    have h2 : (t0 + min δ₀ (r / 2)) - (t0 - min δ₀ (r / 2)) = 2 * min δ₀ (r / 2) := by ring
    rw [h2]
    have hbound : 2 * min δ₀ (r / 2) ≤ r := by
      have := min_le_right δ₀ (r / 2)
      linarith
    calc ENNReal.ofReal (2 * min δ₀ (r / 2)) ≤ ENNReal.ofReal r :=
          ENNReal.ofReal_le_ofReal hbound
      _ < δ' := hrle
  have hsmall : (∫⁻ x in s, ‖m x‖ₑ ∂(volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀)))) <
      ENNReal.ofReal (Δ / 2) := hδ' s hμs
  have hrr : ((volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀))).restrict s) = volume.restrict s :=
    Measure.restrict_restrict_of_subset hsub
  have hsmall' : (∫⁻ x in s, ‖m x‖ₑ ∂volume) < ENNReal.ofReal (Δ / 2) := by
    have : (∫⁻ x in s, ‖m x‖ₑ ∂(volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀)))) =
        ∫⁻ x in s, ‖m x‖ₑ ∂volume := by
      show ∫⁻ x, ‖m x‖ₑ ∂((volume.restrict (Ioo (t0 - δ₀) (t0 + δ₀))).restrict s) = _
      rw [hrr]
    rwa [this] at hsmall
  have hsm : AEStronglyMeasurable m (volume.restrict s) :=
    hint.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set volume hsub)
  rw [integral_norm_eq_lintegral_enorm hsm]
  have hlt := (ENNReal.toReal_lt_toReal hsmall'.ne_top ENNReal.ofReal_ne_top).mpr hsmall'
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Δ / 2)] at hlt
  exact hlt.le

/-- Frozen-integrand integrability (Euler step for Theorem 6): on a fixed CAR cylinder,
    `s ↦ f (s, v)` is integrable on every compact `J` in the time window, for any frozen
    `v` in the cross-section ball. This is Lemma 3 along the constant curve `t ↦ v`;
    the Euler approximants freeze the second argument at mesh nodes, so every step
    integral is well-defined. Proved while mathlib has no Schauder/Brouwer fixed-point
    theorem (only Schauder bases / Brouwer algebras, both unrelated), hence the
    compactness (Euler/Arzelà–Ascoli) route for Peano existence. -/
lemma euler_frozen_integrable {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (v : Fin n → ℝ) (hv : v ∈ Metric.ball x0 Δ)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δ₀) (t0 + δ₀)) :
    IntegrableOn (fun s => f (s, v)) J := by
  have hI : ∀ t ∈ Ioo (t0 - δ₀) (t0 + δ₀), (t, (fun _ : ℝ => v) t) ∈ Ω :=
    fun t ht => hcyl (Set.mk_mem_prod ht hv)
  exact caratheodory_integrableOn_compact f Ω hCAR (fun _ => v)
    continuousOn_const hI hJ_comp hJ_sub

/-- Forward Euler march (Theorem 6 construction): values at the mesh nodes
    `t0 + j*h`, defined by the integral-Euler step with the integrand frozen at the
    current node value. Total (junk integrals are still values, so no ball containment
    is needed for the definition); the bound lemma below shows nodes stay in the ball. -/
noncomputable def eulerFwdVal {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x0
  | j + 1 => eulerFwdVal f t0 h x0 j
      + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h), f (s, eulerFwdVal f t0 h x0 j)

/-- Single Euler-step bound: the frozen-integrand integral over `[a, b]` is bounded by
    the majorant's integral over `Ioc a b`. Needs only the a.e. bound (no integrability
    of `f` itself: `norm_integral_le_integral_norm` is unconditional). -/
lemma euler_step_norm_bound {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (a b : ℝ) (ha : t0 - δs < a) (hb : b < t0 + δs) (hab : a ≤ b)
    (v : Fin n → ℝ) (hv : v ∈ Metric.ball x0 Δ) :
    ‖∫ s in a..b, f (s, v)‖ ≤ ∫ x in Ioc a b, ‖m x‖ ∂volume := by
  have hIcc : Icc a b ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    exact ⟨by linarith, by linarith⟩
  have hIcc0 : Icc a b ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    hIcc.trans (Ioo_subset_Ioo (by linarith) (by linarith))
  have hfv : IntegrableOn (fun s => f (s, v)) (Icc a b) :=
    euler_frozen_integrable f Ω hCAR t0 x0 δ₀ Δ hcyl v hv isCompact_Icc hIcc0
  have hmv : IntegrableOn (fun x => ‖m x‖) (Icc a b) :=
    IntegrableOn.mono_set (Integrable.norm hint_s) hIcc
  have hfv_Ioc : IntegrableOn (fun s => f (s, v)) (Ioc a b) :=
    IntegrableOn.mono_set hfv Ioc_subset_Icc_self
  have hmv_Ioc : IntegrableOn (fun x => ‖m x‖) (Ioc a b) :=
    IntegrableOn.mono_set hmv Ioc_subset_Icc_self
  calc ‖∫ s in a..b, f (s, v)‖ ≤ ∫ x in a..b, ‖f (x, v)‖ ∂volume :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ x in Ioc a b, ‖f (x, v)‖ ∂volume := by
        rw [intervalIntegral.integral_of_le hab]
    _ ≤ ∫ x in Ioc a b, ‖m x‖ ∂volume := by
        apply setIntegral_mono_ae_restrict (Integrable.norm hfv_Ioc) hmv_Ioc
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans hIcc) hbound_s,
          ae_restrict_mem measurableSet_Ioc] with t ht hmem
        calc ‖f (t, v)‖ ≤ m t := ht v hv
          _ ≤ |m t| := le_abs_self _
          _ = ‖m t‖ := (Real.norm_eq_abs _).symm

/-- Forward-march bound: the `j`-th Euler node stays within the accumulated majorant
    integral over `Ioc t0 (t0 + j*h)`, hence (via the window cap) in the ball. The mesh
    is required to stay in the working half `j*h ≤ δs/2`, so all step intervals sit
    strictly inside the shrunk window. -/
lemma eulerFwdVal_bound {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (h : ℝ) (hh : 0 < h)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    ‖eulerFwdVal f t0 h x0 j - x0‖ ≤ ∫ x in Ioc t0 (t0 + (j : ℝ) * h), ‖m x‖ ∂volume := by
  induction j with
  | zero =>
    simp only [eulerFwdVal, Nat.cast_zero, zero_mul, add_zero, sub_self, norm_zero,
      Ioc_self, setIntegral_empty]
    exact le_refl _
  | succ j ih =>
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hj
    have hexpand : ((j : ℝ) + 1) * h = (j : ℝ) * h + h := by ring
    have hj' : (j : ℝ) * h ≤ δs / 2 := by nlinarith [hj, hh.le]
    have hjnn : (0 : ℝ) ≤ (j : ℝ) * h :=
      mul_nonneg (Nat.cast_nonneg _) hh.le
    have ih' := ih hj'
    have hIoc_j : Ioc t0 (t0 + (j : ℝ) * h) ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      constructor <;> linarith
    have hmv_win : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
      Integrable.norm hint_s
    have hmem : eulerFwdVal f t0 h x0 j ∈ Metric.ball x0 Δ := by
      have hle : ‖eulerFwdVal f t0 h x0 j - x0‖ ≤ Δ / 2 :=
        le_trans ih' (le_trans
          (setIntegral_mono_set hmv_win (ae_of_all _ (fun x => norm_nonneg (m x)))
            (ae_of_all _ (fun x hx => hIoc_j hx))) hInt)
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
    have ha : t0 - δs < t0 + (j : ℝ) * h := by linarith [hjnn]
    have hb : t0 + ((j : ℝ) + 1) * h < t0 + δs := by
      rw [hexpand]; linarith
    have hab : t0 + (j : ℝ) * h ≤ t0 + ((j : ℝ) + 1) * h := by
      rw [hexpand]; linarith [hh.le]
    have hstep := euler_step_norm_bound f Ω hCAR t0 x0 δ₀ Δ hcyl δs hδs_le m
      hbound_s hint_s _ _ ha hb hab _ hmem
    have hIoc_step : Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h) ⊆
        Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      rw [hexpand] at hxb
      constructor <;> linarith
    have hint1 : IntegrableOn (fun x => ‖m x‖) (Ioc t0 (t0 + (j : ℝ) * h)) :=
      IntegrableOn.mono_set hmv_win hIoc_j
    have hint2 : IntegrableOn (fun x => ‖m x‖)
        (Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :=
      IntegrableOn.mono_set hmv_win hIoc_step
    have hval : eulerFwdVal f t0 h x0 (j + 1) - x0
        = (eulerFwdVal f t0 h x0 j - x0)
          + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
            f (s, eulerFwdVal f t0 h x0 j) := by
      simp only [eulerFwdVal]
      abel
    have hunion : Ioc t0 (t0 + ((j : ℝ) + 1) * h)
        = Ioc t0 (t0 + (j : ℝ) * h) ∪ Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h) :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (by rw [hexpand]; linarith [hh.le])).symm
    have hdisj : Disjoint (Ioc t0 (t0 + (j : ℝ) * h))
        (Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) := by
      rw [Ioc_disjoint_Ioc]
      calc min (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)
          = t0 + (j : ℝ) * h := min_eq_left (by rw [hexpand]; linarith [hh.le])
        _ ≤ max t0 (t0 + (j : ℝ) * h) := le_max_right _ _
    rw [hcast]
    calc ‖eulerFwdVal f t0 h x0 (j + 1) - x0‖
        = ‖(eulerFwdVal f t0 h x0 j - x0)
            + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
              f (s, eulerFwdVal f t0 h x0 j)‖ := by rw [hval]
      _ ≤ ‖eulerFwdVal f t0 h x0 j - x0‖
            + ‖∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
              f (s, eulerFwdVal f t0 h x0 j)‖ := norm_add_le _ _
      _ ≤ (∫ x in Ioc t0 (t0 + (j : ℝ) * h), ‖m x‖ ∂volume)
            + (∫ x in Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h), ‖m x‖ ∂volume) :=
          add_le_add ih' hstep
      _ = ∫ x in Ioc t0 (t0 + ((j : ℝ) + 1) * h), ‖m x‖ ∂volume := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]

/-- Backward Euler march (mirror of `eulerFwdVal`): values at the mesh nodes `t0 - j*h`,
    marching LEFT from `t0`, with the integrand frozen at the current node value.
    The step interval is written with lower ≤ upper so `euler_step_norm_bound`
    applies directly. -/
noncomputable def eulerBwdVal {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x0
  | j + 1 => eulerBwdVal f t0 h x0 j
      - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h), f (s, eulerBwdVal f t0 h x0 j)

/-- Backward-march bound (mirror of `eulerFwdVal_bound`): the `j`-th Euler node stays
    within the accumulated majorant integral over `Ioc (t0 - j*h) t0`, hence (via the
    window cap) in the ball. The mesh is required to stay in the working half
    `j*h ≤ δs/2`, so all step intervals sit strictly inside the shrunk window. -/
lemma eulerBwdVal_bound {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (h : ℝ) (hh : 0 < h)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    ‖eulerBwdVal f t0 h x0 j - x0‖ ≤ ∫ x in Ioc (t0 - (j : ℝ) * h) t0, ‖m x‖ ∂volume := by
  induction j with
  | zero =>
    simp only [eulerBwdVal, Nat.cast_zero, zero_mul, sub_zero, sub_self, norm_zero,
      Ioc_self, setIntegral_empty]
    exact le_refl _
  | succ j ih =>
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hj
    have hexpand : ((j : ℝ) + 1) * h = (j : ℝ) * h + h := by ring
    have hj' : (j : ℝ) * h ≤ δs / 2 := by nlinarith [hj, hh.le]
    have hjnn : (0 : ℝ) ≤ (j : ℝ) * h :=
      mul_nonneg (Nat.cast_nonneg _) hh.le
    have ih' := ih hj'
    have hIoc_j : Ioc (t0 - (j : ℝ) * h) t0 ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      constructor <;> linarith
    have hmv_win : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
      Integrable.norm hint_s
    have hmem : eulerBwdVal f t0 h x0 j ∈ Metric.ball x0 Δ := by
      have hle : ‖eulerBwdVal f t0 h x0 j - x0‖ ≤ Δ / 2 :=
        le_trans ih' (le_trans
          (setIntegral_mono_set hmv_win (ae_of_all _ (fun x => norm_nonneg (m x)))
            (ae_of_all _ (fun x hx => hIoc_j hx))) hInt)
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
    have ha : t0 - δs < t0 - ((j : ℝ) + 1) * h := by linarith
    have hb : t0 - (j : ℝ) * h < t0 + δs := by linarith
    have hab : t0 - ((j : ℝ) + 1) * h ≤ t0 - (j : ℝ) * h := by
      rw [hexpand]; linarith [hh.le]
    have hstep := euler_step_norm_bound f Ω hCAR t0 x0 δ₀ Δ hcyl δs hδs_le m
      hbound_s hint_s _ _ ha hb hab _ hmem
    have hIoc_step : Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h) ⊆
        Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      constructor <;> linarith
    have hint_tail : IntegrableOn (fun x => ‖m x‖) (Ioc (t0 - (j : ℝ) * h) t0) :=
      IntegrableOn.mono_set hmv_win hIoc_j
    have hint_step : IntegrableOn (fun x => ‖m x‖)
        (Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) :=
      IntegrableOn.mono_set hmv_win hIoc_step
    have hval : eulerBwdVal f t0 h x0 (j + 1) - x0
        = (eulerBwdVal f t0 h x0 j - x0)
          - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
            f (s, eulerBwdVal f t0 h x0 j) := by
      simp only [eulerBwdVal]
      abel
    have hunion : Ioc (t0 - ((j : ℝ) + 1) * h) t0
        = Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h) ∪ Ioc (t0 - (j : ℝ) * h) t0 :=
      (Ioc_union_Ioc_eq_Ioc (by rw [hexpand]; linarith [hh.le]) (by linarith [hjnn])).symm
    have hdisj : Disjoint (Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))
        (Ioc (t0 - (j : ℝ) * h) t0) := by
      rw [Ioc_disjoint_Ioc]
      calc min (t0 - (j : ℝ) * h) t0
          = t0 - (j : ℝ) * h := min_eq_left (by linarith [hjnn])
        _ ≤ max (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h) := le_max_right _ _
    rw [hcast]
    calc ‖eulerBwdVal f t0 h x0 (j + 1) - x0‖
        = ‖(eulerBwdVal f t0 h x0 j - x0)
            - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
              f (s, eulerBwdVal f t0 h x0 j)‖ := by rw [hval]
      _ ≤ ‖eulerBwdVal f t0 h x0 j - x0‖
            + ‖∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
              f (s, eulerBwdVal f t0 h x0 j)‖ := norm_sub_le _ _
      _ ≤ (∫ x in Ioc (t0 - (j : ℝ) * h) t0, ‖m x‖ ∂volume)
            + (∫ x in Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h), ‖m x‖ ∂volume) :=
          add_le_add ih' hstep
      _ = ∫ x in Ioc (t0 - ((j : ℝ) + 1) * h) t0, ‖m x‖ ∂volume := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_step hint_tail]
          exact add_comm _ _

/-- Node values within `Δ/2` of `x0` lie in the open ball (the strict inequality that
    keeps Euler values inside the cylinder). -/
lemma euler_ball_of_half {n : ℕ} (x0 v : Fin n → ℝ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hv : ‖v - x0‖ ≤ Δ / 2) : v ∈ Metric.ball x0 Δ := by
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

/-- The majorant integral over any sub-interval of the shrunk window is at most `Δ/2`. -/
lemma euler_int_le_half (t0 : ℝ) (δs Δ : ℝ)
    (m : ℝ → ℝ)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (a b : ℝ) (hsub : Ioc a b ⊆ Ioo (t0 - δs) (t0 + δs)) :
    ∫ x in Ioc a b, ‖m x‖ ∂volume ≤ Δ / 2 :=
  le_trans (setIntegral_mono_set (Integrable.norm hint_s)
    (ae_of_all _ (fun x => norm_nonneg (m x)))
    (ae_of_all _ (fun _ hx => hsub hx))) hInt

/-- Frozen node-value map (Theorem 6 construction): at `s ≥ t0` the forward node value
    at mesh index `min N ⌊(s - t0)/h⌋₊`, at `s < t0` the backward analogue. The `min N`
    clamp keeps indices in range; every value lies in the ball (see `eulerFrozen_mem`),
    so `s ↦ f (s, eulerFrozen … s)` is majorized by `m` everywhere. -/
noncomputable def eulerFrozen {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N : ℕ) : ℝ → (Fin n → ℝ) :=
  fun s => if s < t0 then eulerBwdVal f t0 h x0 (min N ⌊(t0 - s) / h⌋₊)
    else eulerFwdVal f t0 h x0 (min N ⌊(s - t0) / h⌋₊)

/-- Every frozen value lies in the cross-section ball. Needs the mesh calibration
    `(N:ℝ)*h = δs/2` so clamped indices stay in the working half. -/
lemma eulerFrozen_mem {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2) :
    ∀ s : ℝ, eulerFrozen f t0 h x0 N s ∈ Metric.ball x0 Δ := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  intro s
  unfold eulerFrozen
  split_ifs with hs
  · -- backward side
    have hkle : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ δs / 2 := by
      have h1 : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      calc ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right h1 hh.le
        _ = δs / 2 := hmesh
    have hb := eulerBwdVal_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt h hh _ hkle
    have hsub : Ioc (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) t0 ⊆
        Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have hnn : (0 : ℝ) ≤ ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h :=
        mul_nonneg (Nat.cast_nonneg _) hh.le
      constructor <;> linarith
    exact euler_ball_of_half x0 _ Δ hΔ (le_trans hb (euler_int_le_half t0 δs Δ m
      hint_s hInt _ _ hsub))
  · -- forward side
    have hkle : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ δs / 2 := by
      have h1 : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      calc ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right h1 hh.le
        _ = δs / 2 := hmesh
    have hb := eulerFwdVal_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt h hh _ hkle
    have hsub : Ioc t0 (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) ⊆
        Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have hnn : (0 : ℝ) ≤ ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h :=
        mul_nonneg (Nat.cast_nonneg _) hh.le
      constructor <;> linarith
    exact euler_ball_of_half x0 _ Δ hΔ (le_trans hb (euler_int_le_half t0 δs Δ m
      hint_s hInt _ _ hsub))

/-- Forward mesh cell: on `Ico (t0 + j*h) (t0 + (j+1)*h)` (`j < N`) the frozen map is
    the `j`-th forward node value. Pure floor arithmetic. -/
lemma eulerFrozen_fwd_cell {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N j : ℕ) (hh : 0 < h) (hjN : j < N)
    (s : ℝ) (hs : s ∈ Ico (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :
    eulerFrozen f t0 h x0 N s = eulerFwdVal f t0 h x0 j := by
  have hjnn : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hts : t0 ≤ s := by linarith [hs.1]
  have hs0 : ¬ s < t0 := by linarith
  have hnndiv : (0 : ℝ) ≤ (s - t0) / h := div_nonneg (by linarith) hh.le
  have h1 : (j : ℝ) ≤ (s - t0) / h := by
    rw [le_div_iff₀ hh]
    linarith [hs.1]
  have h2 : (s - t0) / h < (j : ℝ) + 1 := by
    rw [div_lt_iff₀ hh]
    linarith [hs.2]
  have hfl : ⌊(s - t0) / h⌋₊ = j := (Nat.floor_eq_iff hnndiv).mpr ⟨h1, h2⟩
  simp only [eulerFrozen, ite_eq_right hs0, hfl, min_eq_right hjN.le]

/-- Backward mesh cell: on `Ioc (t0 - (j+1)*h) (t0 - j*h)` (`j < N`) the frozen map is
    the `j`-th backward node value. At the shared endpoint `s = t0` both sides are `x0`. -/
lemma eulerFrozen_bwd_cell {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N j : ℕ) (hh : 0 < h) (hjN : j < N)
    (s : ℝ) (hs : s ∈ Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) :
    eulerFrozen f t0 h x0 N s = eulerBwdVal f t0 h x0 j := by
  have hjnn : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  by_cases hs0 : s < t0
  · have hnndiv : (0 : ℝ) ≤ (t0 - s) / h := div_nonneg (by linarith [hs.2]) hh.le
    have h1 : (j : ℝ) ≤ (t0 - s) / h := by
      rw [le_div_iff₀ hh]
      linarith [hs.2]
    have h2 : (t0 - s) / h < (j : ℝ) + 1 := by
      rw [div_lt_iff₀ hh]
      linarith [hs.1]
    have hfl : ⌊(t0 - s) / h⌋₊ = j := (Nat.floor_eq_iff hnndiv).mpr ⟨h1, h2⟩
    simp only [eulerFrozen, ite_eq_left hs0, hfl, min_eq_right hjN.le]
  · have hjh : (j : ℝ) * h ≤ 0 := by linarith [hs.2]
    have hj0r : (j : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) j) with h | h
      · linarith
      · exfalso; have hpos := mul_pos h hh; linarith
    have hj0 : j = 0 := by
      exact_mod_cast le_antisymm hj0r (Nat.cast_nonneg (α := ℝ) j)
    subst hj0
    have hst : t0 = s := by
      have h2 := hs.2
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
      exact le_antisymm (le_of_not_gt hs0) h2
    subst hst
    have h0 : ⌊(t0 - t0) / h⌋₊ = 0 := by simp [sub_self, zero_div]
    simp only [eulerFrozen, ite_eq_right (lt_irrefl t0), h0,
      min_eq_right (Nat.zero_le N), eulerFwdVal, eulerBwdVal]

/-- Forward tail: at/after the last node the frozen map is the `N`-th forward value. -/
lemma eulerFrozen_fwd_tail {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N : ℕ) (hh : 0 < h)
    (s : ℝ) (hs : s ∈ Ici (t0 + (N : ℝ) * h)) :
    eulerFrozen f t0 h x0 N s = eulerFwdVal f t0 h x0 N := by
  have hs0 : ¬ s < t0 := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hs' : t0 + (N : ℝ) * h ≤ s := hs
    have : t0 ≤ s := by linarith
    linarith
  have hle : (N : ℝ) ≤ (s - t0) / h := by
    rw [le_div_iff₀ hh]
    have hs' : t0 + (N : ℝ) * h ≤ s := hs
    linarith
  have hfl : N ≤ ⌊(s - t0) / h⌋₊ := Nat.le_floor hle
  simp only [eulerFrozen, ite_eq_right hs0, min_eq_left hfl]

/-- Backward tail: at/before the last backward node the frozen map is the `N`-th
    backward value (`s = t0` falls back to `x0` on both sides). -/
lemma eulerFrozen_bwd_tail {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N : ℕ) (hh : 0 < h)
    (s : ℝ) (hs : s ∈ Iic (t0 - (N : ℝ) * h)) :
    eulerFrozen f t0 h x0 N s = eulerBwdVal f t0 h x0 N := by
  by_cases hs0 : s < t0
  · have hle : (N : ℝ) ≤ (t0 - s) / h := by
      rw [le_div_iff₀ hh]
      have hs' : s ≤ t0 - (N : ℝ) * h := hs
      linarith
    have hfl : N ≤ ⌊(t0 - s) / h⌋₊ := Nat.le_floor hle
    simp only [eulerFrozen, ite_eq_left hs0, min_eq_left hfl]
  · have hNh : (N : ℝ) * h ≤ 0 := by
      have hs' : s ≤ t0 - (N : ℝ) * h := hs
      linarith
    have hN0r : (N : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) N) with h | h
      · linarith
      · exfalso; have hpos := mul_pos h hh; linarith
    have hN0 : N = 0 := by
      exact_mod_cast le_antisymm hN0r (Nat.cast_nonneg (α := ℝ) N)
    subst hN0
    have hst : t0 = s := by
      have h2 : s ≤ t0 - ((0 : ℕ) : ℝ) * h := hs
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
      exact le_antisymm (le_of_not_gt hs0) h2
    subst hst
    have h0 : ⌊(t0 - t0) / h⌋₊ = 0 := by simp [sub_self, zero_div]
    simp only [eulerFrozen, ite_eq_right (lt_irrefl t0), h0,
      min_eq_right (Nat.zero_le 0), eulerFwdVal, eulerBwdVal]

/-- Forward node values in mesh range stay in the ball (march bound + window cap). -/
lemma euler_node_mem_fwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (h : ℝ) (hh : 0 < h)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    eulerFwdVal f t0 h x0 j ∈ Metric.ball x0 Δ := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  apply euler_ball_of_half x0 _ Δ hΔ
  refine le_trans (eulerFwdVal_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt h hh j hj) ?_
  apply euler_int_le_half t0 δs Δ m hint_s hInt
  rintro x ⟨hax, hxb⟩
  constructor <;> linarith

/-- Backward node values in mesh range stay in the ball (mirror). -/
lemma euler_node_mem_bwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (h : ℝ) (hh : 0 < h)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    eulerBwdVal f t0 h x0 j ∈ Metric.ball x0 Δ := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  apply euler_ball_of_half x0 _ Δ hΔ
  refine le_trans (eulerBwdVal_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt h hh j hj) ?_
  apply euler_int_le_half t0 δs Δ m hint_s hInt
  rintro x ⟨hax, hxb⟩
  constructor <;> linarith

/-- Forward step-cell integrability: on `J ∩ Icc (t0 + j*h) (t0 + (j+1)*h)` (`j < N`,
    `J` compact in the window) the frozen superposition agrees a.e. with the frozen
    integrand (they differ at most at the right endpoint, a null set) and is integrable. -/
lemma eulerFrozen_fwd_piece {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δs) (t0 + δs))
    (j : ℕ) (hjN : j < N) :
    IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hIoo0 : Ioo (t0 - δs) (t0 + δs) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith [hδs_le]) (by linarith [hδs_le])
  have hjh : (j : ℝ) * h ≤ δs / 2 := by
    rw [← hmesh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hjN)) hh.le
  have hmem_j := euler_node_mem_fwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt h hh j hjh
  have hcell_comp : IsCompact (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :=
    hJ_comp.inter_right isClosed_Icc
  have hcell_meas : MeasurableSet
      (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :=
    hJ_comp.measurableSet.inter isClosed_Icc.measurableSet
  have hcell_sub : (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) ⊆
      Ioo (t0 - δ₀) (t0 + δ₀) :=
    fun s hs => hIoo0 (hJ_sub hs.1)
  have hHint : IntegrableOn (fun s => f (s, eulerFwdVal f t0 h x0 j))
      (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :=
    euler_frozen_integrable f Ω hCAR t0 x0 δ₀ Δ hcyl _ hmem_j hcell_comp hcell_sub
  have hae : (fun s => f (s, eulerFwdVal f t0 h x0 j)) =ᵐ[volume.restrict
      (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))]
      (fun s => f (s, eulerFrozen f t0 h x0 N s)) := by
    show ∀ᵐ s ∂(volume.restrict
      (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))),
      (fun s => f (s, eulerFwdVal f t0 h x0 j)) s
        = (fun s => f (s, eulerFrozen f t0 h x0 N s)) s
    rw [MeasureTheory.ae_iff]
    show volume.restrict (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))
      {s | ¬ (f (s, eulerFwdVal f t0 h x0 j) = f (s, eulerFrozen f t0 h x0 N s))} = 0
    have hsub : {s | ¬ (f (s, eulerFwdVal f t0 h x0 j)
          = f (s, eulerFrozen f t0 h x0 N s))}
        ∩ (J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) ⊆
        {t0 + ((j : ℝ) + 1) * h} := by
      rintro s ⟨hne, hsJ, hsF⟩
      by_contra hsne
      have hne' : s ≠ t0 + ((j : ℝ) + 1) * h :=
        fun heq => hsne (Set.mem_singleton_iff.mpr heq)
      have hlt : s < t0 + ((j : ℝ) + 1) * h := lt_of_le_of_ne hsF.2 hne'
      have hsIco : s ∈ Ico (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h) := ⟨hsF.1, hlt⟩
      exact hne (by rw [eulerFrozen_fwd_cell f t0 h x0 N j hh hjN s hsIco])
    have hvol : volume ({t0 + ((j : ℝ) + 1) * h} : Set ℝ) = 0 := by simp
    rw [Measure.restrict_apply' hcell_meas]
    exact measure_mono_null hsub hvol
  exact IntegrableOn.congr_fun_ae hHint hae

/-- Forward superposition integrability: `F(s) = f (s, eulerFrozen … s)` is integrable
    on every compact `J` in the window lying at/after `t0`. Cover `J` by the `N` mesh
    cells plus the tail cell; step cells via `eulerFrozen_fwd_piece`, the tail cell by
    exact constancy (`eulerFrozen_fwd_tail`). -/
lemma eulerFrozen_integrableOn_fwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δs) (t0 + δs))
    (hJ_fwd : J ⊆ Ici t0) :
    IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) J := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hIoo0 : Ioo (t0 - δs) (t0 + δs) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith [hδs_le]) (by linarith [hδs_le])
  have hrange : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (⋃ j ∈ Finset.range N,
        J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) := by
    rw [integrableOn_finset_iUnion]
    intro j hjN
    exact eulerFrozen_fwd_piece f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh hJ_comp hJ_sub j (Finset.mem_range.mp hjN)
  have htail : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) := by
    have hmem_N := euler_node_mem_fwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt h hh N hmesh.le
    have hcell_comp : IsCompact (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) :=
      hJ_comp.inter_right isClosed_Icc
    have hcell_meas : MeasurableSet (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) :=
      hJ_comp.measurableSet.inter isClosed_Icc.measurableSet
    have hcell_sub : (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) ⊆
        Ioo (t0 - δ₀) (t0 + δ₀) :=
      fun s hs => hIoo0 (hJ_sub hs.1)
    have hHint : IntegrableOn (fun s => f (s, eulerFwdVal f t0 h x0 N))
        (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) :=
      euler_frozen_integrable f Ω hCAR t0 x0 δ₀ Δ hcyl _ hmem_N hcell_comp hcell_sub
    have heq : EqOn (fun s => f (s, eulerFwdVal f t0 h x0 N))
        (fun s => f (s, eulerFrozen f t0 h x0 N s))
        (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) := by
      rintro s ⟨hsJ, hsT⟩
      show f (s, eulerFwdVal f t0 h x0 N) = f (s, eulerFrozen f t0 h x0 N s)
      rw [eulerFrozen_fwd_tail f t0 h x0 N hh s hsT.1]
    exact IntegrableOn.congr_fun hHint heq hcell_meas
  have hcover : J = (⋃ j ∈ Finset.range N,
        J ∩ Icc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))
        ∪ (J ∩ Icc (t0 + (N : ℝ) * h) (t0 + δs)) := by
    ext s
    constructor
    · intro hsJ
      have hsW := hJ_sub hsJ
      have hs0 : t0 ≤ s := hJ_fwd hsJ
      by_cases hkf : min N ⌊(s - t0) / h⌋₊ < N
      · left
        have hflN : ⌊(s - t0) / h⌋₊ < N := by
          by_contra hcon
          push Not at hcon
          have hNN : min N ⌊(s - t0) / h⌋₊ = N := min_eq_left hcon
          omega
        have hkfeq : min N ⌊(s - t0) / h⌋₊ = ⌊(s - t0) / h⌋₊ :=
          min_eq_right (le_of_lt hflN)
        have hnndiv : (0 : ℝ) ≤ (s - t0) / h := div_nonneg (by linarith) hh.le
        have e1 : ((⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ s - t0 :=
          (le_div_iff₀ hh).mp (Nat.floor_le hnndiv)
        have e2 : s - t0 < (((⌊(s - t0) / h⌋₊ : ℕ) : ℝ) + 1) * h :=
          (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
        refine Set.mem_iUnion₂.mpr ⟨min N ⌊(s - t0) / h⌋₊,
          Finset.mem_range.mpr hkf, hsJ, ?_, ?_⟩ <;>
        · rw [hkfeq]; linarith [e1, e2]
      · right
        have hkfN : min N ⌊(s - t0) / h⌋₊ = N := by
          have hle := min_le_left N ⌊(s - t0) / h⌋₊
          omega
        have hsNh : t0 + (N : ℝ) * h ≤ s := by
          by_contra hcon
          push Not at hcon
          have hlt : (s - t0) / h < (N : ℝ) := by
            rw [div_lt_iff₀ hh]
            linarith
          have hflt : ⌊(s - t0) / h⌋₊ < N :=
            (Nat.floor_lt (div_nonneg (by linarith) hh.le)).mpr hlt
          have hltmin : min N ⌊(s - t0) / h⌋₊ < N :=
            lt_of_le_of_lt (min_le_right _ _) hflt
          omega
        exact ⟨hsJ, hsNh, by linarith [hsW.2]⟩
    · rintro (hs | hs)
      · obtain ⟨j, _, hsJ, _⟩ := Set.mem_iUnion₂.mp hs
        exact hsJ
      · exact hs.1
  rw [hcover]
  exact IntegrableOn.union hrange htail

/-- Backward step-cell integrability (mirror of `eulerFrozen_fwd_piece`). -/
lemma eulerFrozen_bwd_piece {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δs) (t0 + δs))
    (j : ℕ) (hjN : j < N) :
    IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hIoo0 : Ioo (t0 - δs) (t0 + δs) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith [hδs_le]) (by linarith [hδs_le])
  have hjh : (j : ℝ) * h ≤ δs / 2 := by
    rw [← hmesh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hjN)) hh.le
  have hmem_j := euler_node_mem_bwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt h hh j hjh
  have hcell_comp : IsCompact (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) :=
    hJ_comp.inter_right isClosed_Icc
  have hcell_meas : MeasurableSet
      (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) :=
    hJ_comp.measurableSet.inter isClosed_Icc.measurableSet
  have hcell_sub : (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) ⊆
      Ioo (t0 - δ₀) (t0 + δ₀) :=
    fun s hs => hIoo0 (hJ_sub hs.1)
  have hHint : IntegrableOn (fun s => f (s, eulerBwdVal f t0 h x0 j))
      (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) :=
    euler_frozen_integrable f Ω hCAR t0 x0 δ₀ Δ hcyl _ hmem_j hcell_comp hcell_sub
  have hae : (fun s => f (s, eulerBwdVal f t0 h x0 j)) =ᵐ[volume.restrict
      (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))]
      (fun s => f (s, eulerFrozen f t0 h x0 N s)) := by
    show ∀ᵐ s ∂(volume.restrict
      (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))),
      (fun s => f (s, eulerBwdVal f t0 h x0 j)) s
        = (fun s => f (s, eulerFrozen f t0 h x0 N s)) s
    rw [MeasureTheory.ae_iff]
    show volume.restrict (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))
      {s | ¬ (f (s, eulerBwdVal f t0 h x0 j) = f (s, eulerFrozen f t0 h x0 N s))} = 0
    have hsub : {s | ¬ (f (s, eulerBwdVal f t0 h x0 j)
          = f (s, eulerFrozen f t0 h x0 N s))}
        ∩ (J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) ⊆
        {t0 - ((j : ℝ) + 1) * h, t0 - (j : ℝ) * h} := by
      rintro s ⟨hne, hsJ, hsF⟩
      by_contra hsne
      have ha : s ≠ t0 - ((j : ℝ) + 1) * h := fun heq => hsne (by simp [heq])
      have hb : s ≠ t0 - (j : ℝ) * h := fun heq => hsne (by simp [heq])
      have hlt1 : t0 - ((j : ℝ) + 1) * h < s :=
        lt_of_le_of_ne hsF.1 (Ne.symm ha)
      have hlt2 : s < t0 - (j : ℝ) * h := lt_of_le_of_ne hsF.2 hb
      have hsIoc : s ∈ Ioc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h) :=
        ⟨hlt1, le_of_lt hlt2⟩
      exact hne (by rw [eulerFrozen_bwd_cell f t0 h x0 N j hh hjN s hsIoc])
    have hvol : volume ({t0 - ((j : ℝ) + 1) * h, t0 - (j : ℝ) * h} : Set ℝ) = 0 :=
      ((Set.finite_singleton _).insert _).measure_zero volume
    rw [Measure.restrict_apply' hcell_meas]
    exact measure_mono_null hsub hvol
  exact IntegrableOn.congr_fun_ae hHint hae

/-- Backward superposition integrability (mirror of `eulerFrozen_integrableOn_fwd`). -/
lemma eulerFrozen_integrableOn_bwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δs) (t0 + δs))
    (hJ_bwd : J ⊆ Iic t0) :
    IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) J := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hIoo0 : Ioo (t0 - δs) (t0 + δs) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith [hδs_le]) (by linarith [hδs_le])
  have hrange : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (⋃ j ∈ Finset.range N,
        J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)) := by
    rw [integrableOn_finset_iUnion]
    intro j hjN
    exact eulerFrozen_bwd_piece f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh hJ_comp hJ_sub j (Finset.mem_range.mp hjN)
  have htail : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) := by
    have hmem_N := euler_node_mem_bwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt h hh N hmesh.le
    have hcell_comp : IsCompact (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) :=
      hJ_comp.inter_right isClosed_Icc
    have hcell_meas : MeasurableSet (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) :=
      hJ_comp.measurableSet.inter isClosed_Icc.measurableSet
    have hcell_sub : (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) ⊆
        Ioo (t0 - δ₀) (t0 + δ₀) :=
      fun s hs => hIoo0 (hJ_sub hs.1)
    have hHint : IntegrableOn (fun s => f (s, eulerBwdVal f t0 h x0 N))
        (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) :=
      euler_frozen_integrable f Ω hCAR t0 x0 δ₀ Δ hcyl _ hmem_N hcell_comp hcell_sub
    have heq : EqOn (fun s => f (s, eulerBwdVal f t0 h x0 N))
        (fun s => f (s, eulerFrozen f t0 h x0 N s))
        (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) := by
      rintro s ⟨hsJ, hsT⟩
      show f (s, eulerBwdVal f t0 h x0 N) = f (s, eulerFrozen f t0 h x0 N s)
      rw [eulerFrozen_bwd_tail f t0 h x0 N hh s hsT.2]
    exact IntegrableOn.congr_fun hHint heq hcell_meas
  have hcover : J = (⋃ j ∈ Finset.range N,
        J ∩ Icc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))
        ∪ (J ∩ Icc (t0 - δs) (t0 - (N : ℝ) * h)) := by
    ext s
    constructor
    · intro hsJ
      have hsW := hJ_sub hsJ
      have hs0 : s ≤ t0 := hJ_bwd hsJ
      by_cases hkf : min N ⌊(t0 - s) / h⌋₊ < N
      · left
        have hflN : ⌊(t0 - s) / h⌋₊ < N := by
          by_contra hcon
          push Not at hcon
          have hNN : min N ⌊(t0 - s) / h⌋₊ = N := min_eq_left hcon
          omega
        have hkfeq : min N ⌊(t0 - s) / h⌋₊ = ⌊(t0 - s) / h⌋₊ :=
          min_eq_right (le_of_lt hflN)
        have hnndiv : (0 : ℝ) ≤ (t0 - s) / h := div_nonneg (by linarith) hh.le
        have e1 : ((⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ t0 - s :=
          (le_div_iff₀ hh).mp (Nat.floor_le hnndiv)
        have e2 : t0 - s < (((⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) + 1) * h :=
          (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
        refine Set.mem_iUnion₂.mpr ⟨min N ⌊(t0 - s) / h⌋₊,
          Finset.mem_range.mpr hkf, hsJ, ?_, ?_⟩ <;>
        · rw [hkfeq]; linarith [e1, e2]
      · right
        have hkfN : min N ⌊(t0 - s) / h⌋₊ = N := by
          have hle := min_le_left N ⌊(t0 - s) / h⌋₊
          omega
        have hsNh : s ≤ t0 - (N : ℝ) * h := by
          by_contra hcon
          push Not at hcon
          have hlt : (t0 - s) / h < (N : ℝ) := by
            rw [div_lt_iff₀ hh]
            linarith
          have hflt : ⌊(t0 - s) / h⌋₊ < N :=
            (Nat.floor_lt (div_nonneg (by linarith) hh.le)).mpr hlt
          have hltmin : min N ⌊(t0 - s) / h⌋₊ < N :=
            lt_of_le_of_lt (min_le_right _ _) hflt
          omega
        exact ⟨hsJ, by linarith [hsW.1], hsNh⟩
    · rintro (hs | hs)
      · obtain ⟨j, _, hsJ, _⟩ := Set.mem_iUnion₂.mp hs
        exact hsJ
      · exact hs.1
  rw [hcover]
  exact IntegrableOn.union hrange htail

/-- Top split: frozen superposition integrability on every compact in the window.
    Split `J = (J ∩ Ici t0) ∪ (J ∩ Iio t0)` and apply the forward/backward lemmas. -/
lemma eulerFrozen_integrableOn_compact {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    {J : Set ℝ} (hJ_comp : IsCompact J) (hJ_sub : J ⊆ Ioo (t0 - δs) (t0 + δs)) :
    IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) J := by
  have hJp : J = (J ∩ Ici t0) ∪ (J ∩ Iic t0) := by
    ext s
    constructor
    · intro hs
      rcases le_total t0 s with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  rw [hJp]
  apply IntegrableOn.union
  · exact eulerFrozen_integrableOn_fwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh (hJ_comp.inter_right isClosed_Ici)
      (fun s hs => hJ_sub hs.1) (fun s hs => hs.2)
  · exact eulerFrozen_integrableOn_bwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh (hJ_comp.inter_right isClosed_Iic)
      (fun s hs => hJ_sub hs.1) (fun s hs => hs.2)

/-- Euler interpolant (Theorem 6 construction): `x_N(t) = x0 + ∫ s in t0..t, F_N(s)`
    with the frozen superposition as integrand. The integral identity holds by
    definition; continuity comes from absolute continuity of the indefinite integral. -/
noncomputable def eulerInterp {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N : ℕ) : ℝ → (Fin n → ℝ) :=
  fun t => x0 + ∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s)

/-- The interpolant is continuous on the working interval
    `Icc (t0 - δs/2) (t0 + δs/2)` (via `L1_indefinite_integral_ac`). -/
lemma eulerInterp_continuousOn {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2) :
    ContinuousOn (eulerInterp f t0 h x0 N) (Icc (t0 - δs / 2) (t0 + δs / 2)) := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hhalf : (0 : ℝ) ≤ δs / 2 := le_of_lt (half_pos hδs)
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith
  have hInt_Jw : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s))
      (Icc (t0 - δs / 2) (t0 + δs / 2)) :=
    eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh isCompact_Icc hJw_sub
  have ht0 : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith, by linarith⟩
  have hAC : ACOnInterval
      (fun t => ∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s))
      (Icc (t0 - δs / 2) (t0 + δs / 2)) :=
    L1_indefinite_integral_ac _ _ Set.ordConnected_Icc t0 ht0 hInt_Jw
  have hcont := ac_implies_continuous _ _ hAC
  have heq : eulerInterp f t0 h x0 N
      = fun t => x0 + ∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s) := rfl
  rw [heq]
  exact ContinuousOn.const_add hcont x0

/-- Majorant bound for the frozen superposition, a.e. on the window. -/
lemma eulerFrozen_norm_bound {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2) :
    ∀ᵐ s ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ‖f (s, eulerFrozen f t0 h x0 N s)‖ ≤ ‖m s‖ := by
  filter_upwards [hbound_s] with t ht
  calc ‖f (t, eulerFrozen f t0 h x0 N t)‖ ≤ m t :=
        ht _ (eulerFrozen_mem f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
          hbound_s hint_s hInt N h hh hmesh t)
    _ ≤ |m t| := le_abs_self _
    _ = ‖m t‖ := (Real.norm_eq_abs _).symm

/-- Interpolant values stay in the closed ball of radius `Δ/2` on the working interval. -/
lemma eulerInterp_mem_closedBall {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    (t : ℝ) (ht : t ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) :
    eulerInterp f t0 h x0 N t ∈ Metric.closedBall x0 (Δ / 2) := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hFb := eulerFrozen_norm_bound f Ω hCAR t0 x0 δ₀ Δ
    hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt N h hh hmesh
  have hmvW : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
    Integrable.norm hint_s
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hid : eulerInterp f t0 h x0 N t - x0
      = ∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s) := by
    show x0 + (∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s)) - x0 = _
    abel
  rw [hid]
  by_cases hle : t0 ≤ t
  · have hIoc : Ioc t0 t ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have htR : t ≤ t0 + δs / 2 := ht.2
      constructor <;> linarith
    have hIcc : Icc t0 t ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have htR : t ≤ t0 + δs / 2 := ht.2
      constructor <;> linarith
    have hFicc : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) (Ioc t0 t) :=
      IntegrableOn.mono_set (eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ
        hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt N h hh hmesh
        isCompact_Icc hIcc) (Ioc_subset_Icc_self : Ioc t0 t ⊆ Icc t0 t)
    calc ‖∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s)‖
          ≤ ∫ x in t0..t, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ = ∫ x in Ioc t0 t, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume := by
          rw [intervalIntegral.integral_of_le hle]
      _ ≤ ∫ x in Ioc t0 t, ‖m x‖ ∂volume := by
          apply setIntegral_mono_ae_restrict (Integrable.norm hFicc)
            (hmvW.mono_set hIoc)
          exact ae_restrict_of_ae_restrict_of_subset hIoc hFb
      _ ≤ Δ / 2 := euler_int_le_half t0 δs Δ m hint_s hInt _ _ hIoc
  · push Not at hle
    have hIoc : Ioc t t0 ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have htL : t0 - δs / 2 ≤ t := ht.1
      constructor <;> linarith
    have hIcc : Icc t t0 ⊆ Ioo (t0 - δs) (t0 + δs) := by
      rintro x ⟨hax, hxb⟩
      have htL : t0 - δs / 2 ≤ t := ht.1
      constructor <;> linarith
    have hFicc : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) (Ioc t t0) :=
      IntegrableOn.mono_set (eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ
        hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt N h hh hmesh
        isCompact_Icc hIcc) (Ioc_subset_Icc_self : Ioc t t0 ⊆ Icc t t0)
    have hsym : (∫ s in t0..t, f (s, eulerFrozen f t0 h x0 N s))
        = -∫ s in t..t0, f (s, eulerFrozen f t0 h x0 N s) :=
      intervalIntegral.integral_symm t t0
    rw [hsym, norm_neg]
    calc ‖∫ s in t..t0, f (s, eulerFrozen f t0 h x0 N s)‖
          ≤ ∫ x in t..t0, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume :=
          intervalIntegral.norm_integral_le_integral_norm hle.le
      _ = ∫ x in Ioc t t0, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume := by
          rw [intervalIntegral.integral_of_le hle.le]
      _ ≤ ∫ x in Ioc t t0, ‖m x‖ ∂volume := by
          apply setIntegral_mono_ae_restrict (Integrable.norm hFicc)
            (hmvW.mono_set hIoc)
          exact ae_restrict_of_ae_restrict_of_subset hIoc hFb
      _ ≤ Δ / 2 := euler_int_le_half t0 δs Δ m hint_s hInt _ _ hIoc

/-- Euler approximant as a bounded continuous function on the working interval
    (for the Arzelà–Ascoli argument). Bound `Δ` from the triangle inequality via `x0`. -/
noncomputable def eulerBCF {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2) :
    BoundedContinuousFunction ↥(Icc (t0 - δs / 2) (t0 + δs / 2)) (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨_, (eulerInterp_continuousOn f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh).domRestrict⟩
    Δ (fun x y => by
      have hx := Metric.mem_closedBall.mp (eulerInterp_mem_closedBall f Ω hCAR t0 x0
        δ₀ Δ hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt N h hh hmesh _ x.2)
      have hy := Metric.mem_closedBall.mp (eulerInterp_mem_closedBall f Ω hCAR t0 x0
        δ₀ Δ hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt N h hh hmesh _ y.2)
      show dist (eulerInterp f t0 h x0 N (x : ℝ))
        (eulerInterp f t0 h x0 N (y : ℝ)) ≤ Δ
      calc dist (eulerInterp f t0 h x0 N (x : ℝ))
            (eulerInterp f t0 h x0 N (y : ℝ))
          ≤ dist (eulerInterp f t0 h x0 N (x : ℝ)) x0
            + dist x0 (eulerInterp f t0 h x0 N (y : ℝ)) := dist_triangle _ _ _
        _ = dist (eulerInterp f t0 h x0 N (x : ℝ)) x0
            + dist (eulerInterp f t0 h x0 N (y : ℝ)) x0 := by rw [dist_comm x0 _]
        _ ≤ Δ / 2 + Δ / 2 := add_le_add hx hy
        _ = Δ := by ring)

/-- Uniform modulus of continuity for all Euler interpolants simultaneously: increments
    are telescoping integrals of the frozen superposition, bounded by the fixed
    majorant integral whose absolute continuity gives a mesh-independent modulus. -/
lemma eulerInterp_modulus {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (ε₀ : ℝ) (hε : 0 < ε₀) :
    ∃ η > 0, ∀ (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2),
      ∀ t₁ t₂ : ℝ, t₁ ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
        t₂ ∈ Icc (t0 - δs / 2) (t0 + δs / 2) → dist t₁ t₂ < η →
        dist (eulerInterp f t0 h x0 N t₁) (eulerInterp f t0 h x0 N t₂) < ε₀ := by
  classical
  have hfin : (∫⁻ x, ‖m x‖ₑ ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs)))) ≠ ⊤ :=
    hint_s.hasFiniteIntegral.ne
  obtain ⟨δ', hδ'pos, hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr hε)
  have hr : ∃ r > 0, ENNReal.ofReal r < δ' := by
    by_cases htop : δ' = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨δ'.toReal / 2, by
          have := ENNReal.toReal_pos hδ'pos.ne' htop
          linarith, ?_⟩
      have hpos : 0 < δ'.toReal := ENNReal.toReal_pos hδ'pos.ne' htop
      have hlt : ENNReal.ofReal (δ'.toReal / 2) < ENNReal.ofReal δ'.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at hlt
  obtain ⟨r, hrpos, hrle⟩ := hr
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hJw : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      Set.uIcc a b ⊆ Icc (t0 - δs / 2) (t0 + δs / 2) := by
    intro a b ha hb x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have ht0Jw : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith [hδs], by linarith [hδs]⟩
  refine ⟨r / 2, by positivity, fun N h hh hmesh t₁ t₂ ht₁ ht₂ hdist => ?_⟩
  have hFb : ∀ᵐ s ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ‖f (s, eulerFrozen f t0 h x0 N s)‖ ≤ ‖m s‖ :=
    eulerFrozen_norm_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh
  have hmvW : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
    Integrable.norm hint_s
  have hII : ∀ t : ℝ, t ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      IntervalIntegrable (fun s => f (s, eulerFrozen f t0 h x0 N s)) volume t0 t := by
    intro t ht
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.mono_set _ Set.uIoc_subset_uIcc
    exact eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_uIcc
      ((hJw t0 t ht0Jw ht).trans hJw_sub)
  have htele : eulerInterp f t0 h x0 N t₂ - eulerInterp f t0 h x0 N t₁
      = ∫ s in t₁..t₂, f (s, eulerFrozen f t0 h x0 N s) := by
    show (x0 + ∫ s in t0..t₂, f (s, eulerFrozen f t0 h x0 N s))
      - (x0 + ∫ s in t0..t₁, f (s, eulerFrozen f t0 h x0 N s)) = _
    calc (x0 + ∫ s in t0..t₂, f (s, eulerFrozen f t0 h x0 N s))
          - (x0 + ∫ s in t0..t₁, f (s, eulerFrozen f t0 h x0 N s))
        = (∫ s in t0..t₂, f (s, eulerFrozen f t0 h x0 N s))
          - ∫ s in t0..t₁, f (s, eulerFrozen f t0 h x0 N s) := by abel
      _ = ∫ s in t₁..t₂, f (s, eulerFrozen f t0 h x0 N s) :=
          intervalIntegral.integral_interval_sub_left (hII t₂ ht₂) (hII t₁ ht₁)
  have hnorm : dist (eulerInterp f t0 h x0 N t₁) (eulerInterp f t0 h x0 N t₂)
      = ‖∫ s in t₁..t₂, f (s, eulerFrozen f t0 h x0 N s)‖ := by
    rw [dist_eq_norm, norm_sub_rev _ _, htele]
  have hsmall_of : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) → a ≤ b → b - a < r →
      ‖∫ s in a..b, f (s, eulerFrozen f t0 h x0 N s)‖ < ε₀ := by
    intro a b ha hb hab hlen
    have hsegC : Icc a b ⊆ Ioo (t0 - δs) (t0 + δs) :=
      (Set.Icc_subset_Icc ha.1 hb.2).trans hJw_sub
    have hseg : Ioc a b ⊆ Ioo (t0 - δs) (t0 + δs) :=
      fun x hx => hsegC (Ioc_subset_Icc_self hx)
    have hFseg : IntegrableOn (fun s => f (s, eulerFrozen f t0 h x0 N s)) (Icc a b) :=
      eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
        hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_Icc hsegC
    have hvol : volume (Ioc a b) < δ' := by
      have hveq : volume (Ioc a b) = ENNReal.ofReal (b - a) := Real.volume_Ioc
      rw [hveq]
      calc ENNReal.ofReal (b - a) < ENNReal.ofReal r :=
            (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hlen
        _ < δ' := hrle
    have hWmeas : MeasurableSet (Ioo (t0 - δs) (t0 + δs)) := measurableSet_Ioo
    have hmu : volume.restrict (Ioo (t0 - δs) (t0 + δs)) (Ioc a b) < δ' := by
      have heq : volume.restrict (Ioo (t0 - δs) (t0 + δs)) (Ioc a b) = volume (Ioc a b) := by
        rw [Measure.restrict_apply' hWmeas,
          Set.inter_eq_self_of_subset_left hseg]
      rw [heq]
      exact hvol
    have hsmall := hδ' _ hmu
    have hsmallV : (∫⁻ x in Ioc a b, ‖m x‖ₑ ∂volume) < ENNReal.ofReal ε₀ := by
      have hrr : ((volume.restrict (Ioo (t0 - δs) (t0 + δs))).restrict (Ioc a b))
          = volume.restrict (Ioc a b) :=
        Measure.restrict_restrict_of_subset hseg
      have heq : (∫⁻ x in Ioc a b, ‖m x‖ₑ ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))))
          = ∫⁻ x in Ioc a b, ‖m x‖ₑ ∂volume := by
        show ∫⁻ x, ‖m x‖ₑ ∂((volume.restrict (Ioo (t0 - δs) (t0 + δs))).restrict (Ioc a b))
          = _
        rw [hrr]
      rwa [heq] at hsmall
    have hsm : AEStronglyMeasurable m (volume.restrict (Ioc a b)) :=
      hint_s.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set volume hseg)
    calc ‖∫ s in a..b, f (s, eulerFrozen f t0 h x0 N s)‖
        ≤ ∫ x in a..b, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in Ioc a b, ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume := by
          rw [intervalIntegral.integral_of_le hab]
      _ ≤ ∫ x in Ioc a b, ‖m x‖ ∂volume := by
          apply setIntegral_mono_ae_restrict
            (IntegrableOn.mono_set (Integrable.norm hFseg)
              (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b))
            (hmvW.mono_set hseg)
          exact ae_restrict_of_ae_restrict_of_subset hseg hFb
      _ < ε₀ := by
          rw [integral_norm_eq_lintegral_enorm hsm]
          have hlt := (ENNReal.toReal_lt_toReal hsmallV.ne_top
            ENNReal.ofReal_ne_top).mpr hsmallV
          rwa [ENNReal.toReal_ofReal hε.le] at hlt
  rw [hnorm]
  by_cases hle : t₁ ≤ t₂
  · have hlen : t₂ - t₁ < r := by
      have hde : dist t₁ t₂ = |t₁ - t₂| := Real.dist_eq _ _
      rw [hde] at hdist
      have h2 := abs_lt.mp hdist
      linarith
    exact hsmall_of t₁ t₂ ht₁ ht₂ hle hlen
  · push Not at hle
    have hlen : t₁ - t₂ < r := by
      have hde : dist t₁ t₂ = |t₁ - t₂| := Real.dist_eq _ _
      rw [hde] at hdist
      have h2 := abs_lt.mp hdist
      linarith
    have hback := hsmall_of t₂ t₁ ht₂ ht₁ hle.le hlen
    have hsym : (∫ s in t₁..t₂, f (s, eulerFrozen f t0 h x0 N s))
        = -∫ s in t₂..t₁, f (s, eulerFrozen f t0 h x0 N s) :=
      intervalIntegral.integral_symm t₂ t₁
    rw [hsym, norm_neg]
    exact hback

/-- Sequence mesh positivity: `(δs/2)/(K+1) > 0`. -/
lemma eulerSeqMesh_pos (δs : ℝ) (hδs : 0 < δs) (K : ℕ) :
    0 < (δs / 2) / ((K : ℝ) + 1) :=
  div_pos (half_pos hδs) (by positivity)

/-- Sequence mesh calibration: `(K+1) * h_K = δs/2`. -/
lemma eulerSeqMesh_cal (δs : ℝ) (K : ℕ) (hK1 : ((K : ℝ) + 1) ≠ 0) :
    ((K + 1 : ℕ) : ℝ) * ((δs / 2) / ((K : ℝ) + 1)) = δs / 2 := by
  have h1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  rw [h1]
  field_simp

/-- Euler sequence: `K`-th approximant with `N = K+1` mesh intervals per side.
    Mesh `→ 0` as `K → ∞` while staying calibrated. -/
noncomputable def eulerSeq {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (K : ℕ) : BoundedContinuousFunction ↥(Icc (t0 - δs / 2) (t0 + δs / 2))
      (Fin n → ℝ) :=
  eulerBCF f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt (K + 1)
    ((δs / 2) / ((K : ℝ) + 1)) (eulerSeqMesh_pos δs hδs K)
    (eulerSeqMesh_cal δs K (by
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      exact hK1.ne'))

/-- Sequence values lie in the closed ball (for the Ascoli compact range). -/
lemma eulerSeq_range_closedBall {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2) :
    ∀ g ∈ Set.range (eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
        hbound_s hint_s hInt),
      ∀ t : ↥(Icc (t0 - δs / 2) (t0 + δs / 2)),
        ⇑g t ∈ Metric.closedBall x0 (Δ / 2) := by
  rintro g ⟨K, rfl⟩ t
  show eulerInterp f t0 ((δs / 2) / ((K : ℝ) + 1)) x0 (K + 1) (t : ℝ)
    ∈ Metric.closedBall x0 (Δ / 2)
  exact eulerInterp_mem_closedBall f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt (K + 1) ((δs / 2) / ((K : ℝ) + 1))
    (eulerSeqMesh_pos δs hδs K)
    (eulerSeqMesh_cal δs K (by
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      exact hK1.ne')) _ t.2

/-- The Euler sequence is equicontinuous (mesh-independent modulus). -/
lemma eulerSeq_equicontinuous {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2) :
    Equicontinuous ((↑) : ↥(Set.range (eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt)) → ↥(Icc (t0 - δs / 2) (t0 + δs / 2)) →
      (Fin n → ℝ)) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := eulerInterp_modulus f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
    hδs_le m hbound_s hint_s hInt ε hε
  refine ⟨η, hη, fun x hx i => ?_⟩
  obtain ⟨K, hK⟩ := i.2
  have hxx : dist (x₀ : ℝ) (x : ℝ) < η := by
    simpa [Subtype.dist_eq, dist_comm] using hx
  have hfun : ∀ t : ↥(Icc (t0 - δs / 2) (t0 + δs / 2)),
      ⇑(eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt K) t
        = eulerInterp f t0 ((δs / 2) / ((K : ℝ) + 1)) x0 (K + 1) (t : ℝ) := by
    intro t
    rfl
  rw [← hK]
  show dist (eulerInterp f t0 ((δs / 2) / ((K : ℝ) + 1)) x0 (K + 1) (x₀ : ℝ))
    (eulerInterp f t0 ((δs / 2) / ((K : ℝ) + 1)) x0 (K + 1) (x : ℝ)) < ε
  exact hmod (K + 1) ((δs / 2) / ((K : ℝ) + 1)) (eulerSeqMesh_pos δs hδs K)
    (eulerSeqMesh_cal δs K (by
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      exact hK1.ne')) _ _ x₀.2 x.2 hxx

/-- Arzelà–Ascoli extraction: a subsequence converges uniformly on the working
    interval to a BCF whose values stay in the closed ball. -/
lemma eulerSeq_subseq {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2) :
    ∃ (g : BoundedContinuousFunction ↥(Icc (t0 - δs / 2) (t0 + δs / 2)) (Fin n → ℝ))
      (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun i => eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
        hδs_le m hbound_s hint_s hInt (φ i)) g atTop ∧
      ∀ t : ↥(Icc (t0 - δs / 2) (t0 + δs / 2)),
        ⇑g t ∈ Metric.closedBall x0 (Δ / 2) := by
  have hAscoli : IsCompact (closure (Set.range (eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl
      δs hδs hδs_le m hbound_s hint_s hInt))) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall x0 (Δ / 2))
      (isCompact_closedBall x0 (Δ / 2)) _
      (fun g t hg => eulerSeq_range_closedBall f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
        hδs_le m hbound_s hint_s hInt g hg t)
      (eulerSeq_equicontinuous f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
        hbound_s hint_s hInt)
  obtain ⟨g, hgmem, φ, hφmono, hφlim⟩ := IsCompact.tendsto_subseq hAscoli
    (fun K => subset_closure (Set.mem_range_self K))
  have hunif := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hφlim
  refine ⟨g, φ, hφmono, hunif, fun t => ?_⟩
  have hval : Tendsto (fun i => ⇑(eulerSeq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt (φ i)) t) atTop (𝓝 (⇑g t)) :=
    hunif.tendsto_at t
  exact IsClosed.mem_of_tendsto (isCompact_closedBall x0 (Δ / 2)).isClosed hval
    (Filter.Eventually.of_forall fun i =>
    eulerSeq_range_closedBall f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt _ (Set.mem_range_self _) t)

/-- Step integral congruence: if the frozen map equals `v` a.e. on a step interval,
    the frozen superposition integrates like the frozen integrand there. -/
lemma eulerFrozen_stepCongr {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N : ℕ)
    (a b : ℝ) (v : Fin n → ℝ)
    (hconst : ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)),
      eulerFrozen f t0 h x0 N s = v) :
    (∫ s in a..b, f (s, eulerFrozen f t0 h x0 N s))
      = ∫ s in a..b, f (s, v) := by
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hconst] with s hs
  show f (s, eulerFrozen f t0 h x0 N s) = f (s, v)
  rw [hs]

/-- Forward constancy a.e.: on the step `uIoc` the frozen map equals the node value
    except possibly at the right endpoint (a null set). -/
lemma eulerFrozen_fwd_ae {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N j : ℕ) (hh : 0 < h) (hjN : j < N) :
    ∀ᵐ s ∂(volume.restrict (Set.uIoc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))),
      eulerFrozen f t0 h x0 N s = eulerFwdVal f t0 h x0 j := by
  have hab : t0 + (j : ℝ) * h ≤ t0 + ((j : ℝ) + 1) * h := by linarith [hh.le]
  rw [Set.uIoc_of_le hab]
  have hcell : MeasurableSet (Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h)) :=
    measurableSet_Ioc
  have hnull : volume.restrict (Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))
      {t0 + ((j : ℝ) + 1) * h} = 0 := by
    have hvol : volume ({t0 + ((j : ℝ) + 1) * h} : Set ℝ) = 0 := by simp
    rw [Measure.restrict_apply' hcell]
    exact measure_mono_null (fun s hs => hs.1) hvol
  have hae : ∀ᵐ s ∂(volume.restrict
      (Ioc (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h))), s ≠ t0 + ((j : ℝ) + 1) * h := by
    rw [MeasureTheory.ae_iff]
    have hset : {s | ¬ s ≠ t0 + ((j : ℝ) + 1) * h} = {t0 + ((j : ℝ) + 1) * h} := by
      ext s
      simp
    rw [hset]
    exact hnull
  filter_upwards [hae, ae_restrict_mem hcell] with s hsne hsmem
  have hsIco : s ∈ Ico (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h) :=
    ⟨le_of_lt hsmem.1, lt_of_le_of_ne hsmem.2 hsne⟩
  exact eulerFrozen_fwd_cell f t0 h x0 N j hh hjN s hsIco

/-- Backward constancy (exact on the step `uIoc`: the cell lemma already handles the
    shared endpoint since both node values there are `x0`). -/
lemma eulerFrozen_bwd_ae {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t0 : ℝ) (h : ℝ) (x0 : Fin n → ℝ) (N j : ℕ) (hh : 0 < h) (hjN : j < N) :
    ∀ᵐ s ∂(volume.restrict (Set.uIoc (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h))),
      eulerFrozen f t0 h x0 N s = eulerBwdVal f t0 h x0 j := by
  have hab : t0 - ((j : ℝ) + 1) * h ≤ t0 - (j : ℝ) * h := by linarith [hh.le]
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact eulerFrozen_bwd_cell f t0 h x0 N j hh hjN s hs

/-- Node agreement (forward): the interpolant at mesh node `t0 + j*h` equals the
    `j`-th Euler node value. Induction with interval additivity + step congruence. -/
lemma eulerInterp_node_fwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    eulerInterp f t0 h x0 N (t0 + (j : ℝ) * h) = eulerFwdVal f t0 h x0 j := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hII : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      IntervalIntegrable (fun s => f (s, eulerFrozen f t0 h x0 N s)) volume a b := by
    intro a b ha hb
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.mono_set _ Set.uIoc_subset_uIcc
    apply eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_uIcc
    intro x hx
    apply hJw_sub
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hmem : ∀ k : ℕ, (k : ℝ) * h ≤ δs / 2 →
      t0 + (k : ℝ) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := by
    intro k hk
    have hnn : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    constructor <;> linarith
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    show x0 + ∫ s in t0..t0, f (s, eulerFrozen f t0 h x0 N s)
      = eulerFwdVal f t0 h x0 0
    rw [intervalIntegral.integral_same, add_zero, eulerFwdVal]
  | succ j ih =>
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hj
    have hexpand : ((j : ℝ) + 1) * h = (j : ℝ) * h + h := by ring
    have hj' : (j : ℝ) * h ≤ δs / 2 := by nlinarith [hj, hh.le]
    have hjN : j < N := by
      have h1 : ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := by linarith [hj, hmesh]
      have h2 : (j : ℝ) + 1 ≤ (N : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hcon2 : (N : ℝ) * h < ((j : ℝ) + 1) * h :=
          mul_lt_mul_of_pos_right hcon hh
        linarith
      have h3 : (j : ℝ) < (N : ℝ) := by linarith
      exact Nat.cast_lt.mp h3
    have hnode0 : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith [hδs], by linarith [hδs]⟩
    have hnodej1 : t0 + ((j : ℝ) + 1) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := by
      have hnn : (0 : ℝ) ≤ ((j : ℝ) + 1) * h :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hh.le
      constructor <;> linarith [hj]
    have hval : eulerInterp f t0 h x0 N (t0 + ((j : ℝ) + 1) * h)
        = (eulerInterp f t0 h x0 N (t0 + (j : ℝ) * h))
          + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
            f (s, eulerFrozen f t0 h x0 N s) := by
      show (x0 + ∫ s in t0..(t0 + ((j : ℝ) + 1) * h), f (s, eulerFrozen f t0 h x0 N s))
        = (x0 + ∫ s in t0..(t0 + (j : ℝ) * h), f (s, eulerFrozen f t0 h x0 N s))
          + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
            f (s, eulerFrozen f t0 h x0 N s)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hII t0 (t0 + (j : ℝ) * h) hnode0 (hmem j hj'))
        (hII (t0 + (j : ℝ) * h) (t0 + ((j : ℝ) + 1) * h) (hmem j hj') hnodej1)]
      abel
    have hstep : (∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
          f (s, eulerFrozen f t0 h x0 N s))
        = ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
          f (s, eulerFwdVal f t0 h x0 j) :=
      eulerFrozen_stepCongr f t0 h x0 N _ _ _ (eulerFrozen_fwd_ae f t0 h x0 N j hh hjN)
    rw [hcast]
    calc eulerInterp f t0 h x0 N (t0 + ((j : ℝ) + 1) * h)
        = (eulerInterp f t0 h x0 N (t0 + (j : ℝ) * h))
          + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
            f (s, eulerFrozen f t0 h x0 N s) := hval
      _ = eulerFwdVal f t0 h x0 j
          + ∫ s in (t0 + (j : ℝ) * h)..(t0 + ((j : ℝ) + 1) * h),
            f (s, eulerFwdVal f t0 h x0 j) := by rw [ih hj', hstep]
      _ = eulerFwdVal f t0 h x0 (j + 1) := by simp only [eulerFwdVal]

/-- Frozen-vs-interpolant bound (forward): `V_K(s) - x_K(s) = -∫_{node..s} F_K`,
    so the gap is at most the majorant integral over the current step. -/
lemma eulerFrozen_sub_interp_fwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    (s : ℝ) (hsW : s ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) (hs0 : t0 ≤ s) :
    ‖eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s‖
      ≤ ∫ x in Ioc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s,
        ‖m x‖ ∂volume := by
  have hneg : -δs ≤ (0 : ℝ) := neg_nonpos.mpr hδs.le
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hII : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      IntervalIntegrable (fun s => f (s, eulerFrozen f t0 h x0 N s)) volume a b := by
    intro a b ha hb
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.mono_set _ Set.uIoc_subset_uIcc
    apply eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_uIcc
    intro x hx
    apply hJw_sub
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hnode0t : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith [hδs], by linarith [hδs]⟩
  have hkf_le : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ δs / 2 := by
    have h1 : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    calc ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right h1 hh.le
      _ = δs / 2 := hmesh
  have hkf_nn : (0 : ℝ) ≤ ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h :=
    mul_nonneg (Nat.cast_nonneg _) hh.le
  have hnode_le : t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ s := by
    have hfl : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) ≤ (s - t0) / h := by
      calc ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ)
          ≤ ((⌊(s - t0) / h⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ ≤ (s - t0) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have hle := (le_div_iff₀ hh).mp hfl
    linarith
  have hnode_mem : t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ∈
      Icc (t0 - δs / 2) (t0 + δs / 2) := by
    constructor
    · linarith [hkf_nn]
    · linarith [hnode_le, hsW.2]
  have hV : eulerFrozen f t0 h x0 N s
      = eulerFwdVal f t0 h x0 (min N ⌊(s - t0) / h⌋₊) := by
    simp only [eulerFrozen, ite_eq_right (show ¬ s < t0 from by linarith)]
  have hagree := eulerInterp_node_fwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt N h hh hmesh _ hkf_le
  have hdiff : eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s
      = -(∫ u in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
        f (u, eulerFrozen f t0 h x0 N u)) := by
    have e1 : eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s
        = eulerInterp f t0 h x0 N (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)
          - eulerInterp f t0 h x0 N s := by
      rw [hV, ← hagree]
    rw [e1]
    show (eulerInterp f t0 h x0 N (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h))
        - (eulerInterp f t0 h x0 N s)
        = -(∫ u in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
          f (u, eulerFrozen f t0 h x0 N u))
    show (x0 + ∫ u in t0..(t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h),
          f (u, eulerFrozen f t0 h x0 N u))
        - (x0 + ∫ u in t0..s, f (u, eulerFrozen f t0 h x0 N u))
        = -(∫ u in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
          f (u, eulerFrozen f t0 h x0 N u))
    have hsub := intervalIntegral.integral_interval_sub_left
      (hII t0 s hnode0t hsW)
      (hII t0 (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) hnode0t hnode_mem)
    calc (x0 + ∫ u in t0..(t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h),
          f (u, eulerFrozen f t0 h x0 N u))
          - (x0 + ∫ u in t0..s, f (u, eulerFrozen f t0 h x0 N u))
        = -((∫ u in t0..s, f (u, eulerFrozen f t0 h x0 N u))
          - ∫ u in t0..(t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h),
            f (u, eulerFrozen f t0 h x0 N u)) := by abel
      _ = -(∫ u in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
          f (u, eulerFrozen f t0 h x0 N u)) := by
          rw [← hsub]
  have hseg : Ioc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s ⊆
      Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hkf_nn, hsW.2]
  have hsegC : Icc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s ⊆
      Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hkf_nn, hsW.2]
  have hFseg : IntegrableOn (fun u => f (u, eulerFrozen f t0 h x0 N u))
      (Icc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s) :=
    eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh isCompact_Icc hsegC
  have hFb : ∀ᵐ u ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ‖f (u, eulerFrozen f t0 h x0 N u)‖ ≤ ‖m u‖ :=
    eulerFrozen_norm_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh
  have hmvW : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
    Integrable.norm hint_s
  rw [hdiff, norm_neg]
  calc ‖∫ u in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
        f (u, eulerFrozen f t0 h x0 N u)‖
      ≤ ∫ x in (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h)..s,
        ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith [hnode_le])
    _ = ∫ x in Ioc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s,
        ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume := by
        rw [intervalIntegral.integral_of_le (by linarith [hnode_le])]
    _ ≤ ∫ x in Ioc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s, ‖m x‖ ∂volume := by
        apply setIntegral_mono_ae_restrict
          (IntegrableOn.mono_set (Integrable.norm hFseg)
            (Ioc_subset_Icc_self : Ioc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s ⊆
              Icc (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) s))
          (hmvW.mono_set hseg)
        exact ae_restrict_of_ae_restrict_of_subset hseg hFb

/-- Node agreement (backward): the interpolant at mesh node `t0 - j*h` equals the
    `j`-th backward Euler node value. -/
lemma eulerInterp_node_bwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    (j : ℕ) (hj : (j : ℝ) * h ≤ δs / 2) :
    eulerInterp f t0 h x0 N (t0 - (j : ℝ) * h) = eulerBwdVal f t0 h x0 j := by
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hII : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      IntervalIntegrable (fun s => f (s, eulerFrozen f t0 h x0 N s)) volume a b := by
    intro a b ha hb
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.mono_set _ Set.uIoc_subset_uIcc
    apply eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_uIcc
    intro x hx
    apply hJw_sub
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hmem : ∀ k : ℕ, (k : ℝ) * h ≤ δs / 2 →
      t0 - (k : ℝ) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := by
    intro k hk
    have hnn : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    constructor <;> linarith
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    show x0 + ∫ s in t0..t0, f (s, eulerFrozen f t0 h x0 N s)
      = eulerBwdVal f t0 h x0 0
    rw [intervalIntegral.integral_same, add_zero, eulerBwdVal]
  | succ j ih =>
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hj
    have hexpand : ((j : ℝ) + 1) * h = (j : ℝ) * h + h := by ring
    have hj' : (j : ℝ) * h ≤ δs / 2 := by nlinarith [hj, hh.le]
    have hjN : j < N := by
      have h1 : ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := by linarith [hj, hmesh]
      have h2 : (j : ℝ) + 1 ≤ (N : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hcon2 : (N : ℝ) * h < ((j : ℝ) + 1) * h :=
          mul_lt_mul_of_pos_right hcon hh
        linarith
      have h3 : (j : ℝ) < (N : ℝ) := by linarith
      exact Nat.cast_lt.mp h3
    have hnodej1 : t0 - ((j : ℝ) + 1) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := by
      have hnn : (0 : ℝ) ≤ ((j : ℝ) + 1) * h :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hh.le
      constructor <;> linarith [hj]
    have hnode0 : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith [hδs], by linarith [hδs]⟩
    have hval : eulerInterp f t0 h x0 N (t0 - ((j : ℝ) + 1) * h)
        = (eulerInterp f t0 h x0 N (t0 - (j : ℝ) * h))
          - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
            f (s, eulerFrozen f t0 h x0 N s) := by
      show (x0 + ∫ s in t0..(t0 - ((j : ℝ) + 1) * h), f (s, eulerFrozen f t0 h x0 N s))
        = (x0 + ∫ s in t0..(t0 - (j : ℝ) * h), f (s, eulerFrozen f t0 h x0 N s))
          - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
            f (s, eulerFrozen f t0 h x0 N s)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hII t0 (t0 - (j : ℝ) * h) hnode0 (hmem j hj'))
        (hII (t0 - (j : ℝ) * h) (t0 - ((j : ℝ) + 1) * h) (hmem j hj') hnodej1),
        intervalIntegral.integral_symm (t0 - ((j : ℝ) + 1) * h) (t0 - (j : ℝ) * h)]
      abel
    have hstep : (∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
          f (s, eulerFrozen f t0 h x0 N s))
        = ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
          f (s, eulerBwdVal f t0 h x0 j) :=
      eulerFrozen_stepCongr f t0 h x0 N _ _ _ (eulerFrozen_bwd_ae f t0 h x0 N j hh hjN)
    rw [hcast]
    calc eulerInterp f t0 h x0 N (t0 - ((j : ℝ) + 1) * h)
        = (eulerInterp f t0 h x0 N (t0 - (j : ℝ) * h))
          - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
            f (s, eulerFrozen f t0 h x0 N s) := hval
      _ = eulerBwdVal f t0 h x0 j
          - ∫ s in (t0 - ((j : ℝ) + 1) * h)..(t0 - (j : ℝ) * h),
            f (s, eulerBwdVal f t0 h x0 j) := by rw [ih hj', hstep]
      _ = eulerBwdVal f t0 h x0 (j + 1) := by simp only [eulerBwdVal]

/-- Frozen-vs-interpolant bound (backward): `V_K(s) - x_K(s) = ∫_{s..node} F_K`,
    so the gap is at most the majorant integral over the current step. -/
lemma eulerFrozen_sub_interp_bwd {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2)
    (s : ℝ) (hsW : s ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) (hs0 : s < t0) :
    ‖eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s‖
      ≤ ∫ x in Ioc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
        ‖m x‖ ∂volume := by
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hII : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      IntervalIntegrable (fun s => f (s, eulerFrozen f t0 h x0 N s)) volume a b := by
    intro a b ha hb
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.mono_set _ Set.uIoc_subset_uIcc
    apply eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
      hδs_le m hbound_s hint_s hInt N h hh hmesh isCompact_uIcc
    intro x hx
    apply hJw_sub
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hnode0t : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith [hδs], by linarith [hδs]⟩
  have hkf_le : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ δs / 2 := by
    have h1 : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    calc ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right h1 hh.le
      _ = δs / 2 := hmesh
  have hkf_nn : (0 : ℝ) ≤ ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h :=
    mul_nonneg (Nat.cast_nonneg _) hh.le
  have hnode_ge : s ≤ t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h := by
    have hfl : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) ≤ (t0 - s) / h := by
      calc ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ)
          ≤ ((⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ ≤ (t0 - s) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have hle := (le_div_iff₀ hh).mp hfl
    linarith
  have hnode_mem : t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ∈
      Icc (t0 - δs / 2) (t0 + δs / 2) := by
    constructor
    · linarith [hkf_le]
    · linarith [hkf_nn, hδs]
  have hV : eulerFrozen f t0 h x0 N s
      = eulerBwdVal f t0 h x0 (min N ⌊(t0 - s) / h⌋₊) := by
    simp only [eulerFrozen, ite_eq_left hs0]
  have hagree := eulerInterp_node_bwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
    hbound_s hint_s hInt N h hh hmesh _ hkf_le
  have hdiff : eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s
      = ∫ u in s..(t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
        f (u, eulerFrozen f t0 h x0 N u) := by
    have e1 : eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s
        = eulerInterp f t0 h x0 N (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h)
          - eulerInterp f t0 h x0 N s := by
      rw [hV, ← hagree]
    rw [e1]
    show (x0 + ∫ u in t0..(t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
          f (u, eulerFrozen f t0 h x0 N u))
        - (x0 + ∫ u in t0..s, f (u, eulerFrozen f t0 h x0 N u))
        = ∫ u in s..(t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
          f (u, eulerFrozen f t0 h x0 N u)
    have hsub := intervalIntegral.integral_interval_sub_left
      (hII t0 (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) hnode0t hnode_mem)
      (hII t0 s hnode0t hsW)
    rw [← hsub]
    abel
  have hsegC : Icc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) ⊆
      Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hkf_nn, hsW.1, hδs]
  have hseg : Ioc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) ⊆
      Ioo (t0 - δs) (t0 + δs) := fun x hx => hsegC (Ioc_subset_Icc_self hx)
  have hFseg : IntegrableOn (fun u => f (u, eulerFrozen f t0 h x0 N u))
      (Icc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h)) :=
    eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh isCompact_Icc hsegC
  have hFb : ∀ᵐ u ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ‖f (u, eulerFrozen f t0 h x0 N u)‖ ≤ ‖m u‖ :=
    eulerFrozen_norm_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh
  have hmvW : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
    Integrable.norm hint_s
  rw [hdiff]
  calc ‖∫ u in s..(t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
        f (u, eulerFrozen f t0 h x0 N u)‖
      ≤ ∫ x in s..(t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
        ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume :=
        intervalIntegral.norm_integral_le_integral_norm hnode_ge
    _ = ∫ x in Ioc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h),
        ‖f (x, eulerFrozen f t0 h x0 N x)‖ ∂volume := by
        rw [intervalIntegral.integral_of_le hnode_ge]
    _ ≤ ∫ x in Ioc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h), ‖m x‖ ∂volume := by
        apply setIntegral_mono_ae_restrict
          (IntegrableOn.mono_set (Integrable.norm hFseg)
            (Ioc_subset_Icc_self : Ioc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) ⊆
              Icc s (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h)))
          (hmvW.mono_set hseg)
        exact ae_restrict_of_ae_restrict_of_subset hseg hFb

/-- Forward node properties: the clamped node index gives a node in the working
    interval, to the left of `s`, within one mesh step. -/
lemma euler_node_props_fwd (t0 δs : ℝ) (hδs : 0 < δs) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (hmesh : (N : ℝ) * h = δs / 2) (s : ℝ)
    (hsW : s ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) (hs0 : t0 ≤ s) :
    t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) ∧
    t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ s ∧
    s - (t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h) ≤ h := by
  have hkf_nn : (0 : ℝ) ≤ ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h :=
    mul_nonneg (Nat.cast_nonneg _) hh.le
  have hnode_le : t0 + ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) * h ≤ s := by
    have hfl : ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ) ≤ (s - t0) / h := by
      calc ((min N ⌊(s - t0) / h⌋₊ : ℕ) : ℝ)
          ≤ ((⌊(s - t0) / h⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ ≤ (s - t0) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have hle := (le_div_iff₀ hh).mp hfl
    linarith
  refine ⟨⟨by linarith [hkf_nn], by linarith [hnode_le, hsW.2]⟩, hnode_le, ?_⟩
  rcases min_choice N ⌊(s - t0) / h⌋₊ with hk | hk
  · rw [hk]
    linarith [hsW.2, hmesh, hh]
  · rw [hk]
    have h1 : (s - t0) / h < ((⌊(s - t0) / h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hh).mp h1
    linarith

/-- Backward node properties (mirror). -/
lemma euler_node_props_bwd (t0 δs : ℝ) (hδs : 0 < δs) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (hmesh : (N : ℝ) * h = δs / 2) (s : ℝ)
    (hsW : s ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) (hs0 : s < t0) :
    t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ∈ Icc (t0 - δs / 2) (t0 + δs / 2) ∧
    s ≤ t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ∧
    (t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h) - s ≤ h := by
  have hkf_nn : (0 : ℝ) ≤ ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h :=
    mul_nonneg (Nat.cast_nonneg _) hh.le
  have hkf_le : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ δs / 2 := by
    have h1 : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    calc ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right h1 hh.le
      _ = δs / 2 := hmesh
  have hnode_ge : s ≤ t0 - ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) * h := by
    have hfl : ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) ≤ (t0 - s) / h := by
      calc ((min N ⌊(t0 - s) / h⌋₊ : ℕ) : ℝ)
          ≤ ((⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ ≤ (t0 - s) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have hle := (le_div_iff₀ hh).mp hfl
    linarith
  refine ⟨⟨by linarith [hkf_le], by linarith [hkf_nn, hδs]⟩, hnode_ge, ?_⟩
  rcases min_choice N ⌊(t0 - s) / h⌋₊ with hk | hk
  · rw [hk]
    linarith [hsW.1, hmesh, hh]
  · rw [hk]
    have h1 : (t0 - s) / h < ((⌊(t0 - s) / h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hh).mp h1
    linarith

/-- Pointwise smallness of `V_K - x_K`, uniform in the mesh: for `h < r` the gap between the
    frozen map and the interpolant at `s` is below `ε`. -/
lemma eulerFrozen_sub_interp_small {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (s : ℝ) (hsW : s ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ (N : ℕ) (h : ℝ) (hh : 0 < h) (hmesh : (N : ℝ) * h = δs / 2), h < r →
      ‖eulerFrozen f t0 h x0 N s - eulerInterp f t0 h x0 N s‖ < ε := by
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have hle : t0 - δs / 2 ≤ t0 + δs / 2 := by linarith
  have ht0 : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith, by linarith⟩
  have hmvW : IntegrableOn (fun x => ‖m x‖) (Ioo (t0 - δs) (t0 + δs)) :=
    Integrable.norm hint_s
  have hmvI : IntervalIntegrable (fun x => ‖m x‖) volume (t0 - δs / 2) (t0 + δs / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact hmvW.mono_set hJw_sub
  have hMc : ContinuousOn (fun b => ∫ x in t0..b, ‖m x‖)
      (Icc (t0 - δs / 2) (t0 + δs / 2)) := by
    have := intervalIntegral.continuousOn_primitive_interval' hmvI
      (by rw [Set.uIcc_of_le hle]; exact ht0)
    rwa [Set.uIcc_of_le hle] at this
  obtain ⟨r, hr, hrr⟩ := Metric.continuousWithinAt_iff.mp (hMc s hsW) ε hε
  have hmII : ∀ x ∈ Icc (t0 - δs / 2) (t0 + δs / 2),
      IntervalIntegrable (fun x => ‖m x‖) volume t0 x := by
    intro x hx
    refine hmvI.mono_set ?_
    rw [Set.uIcc_of_le hle]
    exact Set.uIcc_subset_Icc ht0 hx
  have hdiffM : ∀ a b : ℝ, a ∈ Icc (t0 - δs / 2) (t0 + δs / 2) →
      b ∈ Icc (t0 - δs / 2) (t0 + δs / 2) → a ≤ b →
      ∫ x in Ioc a b, ‖m x‖ ∂volume
        = (∫ x in t0..b, ‖m x‖) - ∫ x in t0..a, ‖m x‖ := by
    intro a b ha hb hab
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_interval_sub_left (hmII b hb) (hmII a ha)).symm
  refine ⟨r, hr, fun N h hh hmesh hhr => ?_⟩
  by_cases hs0 : s < t0
  · obtain ⟨hmem, hge, hcl⟩ := euler_node_props_bwd t0 δs hδs N h hh hmesh s hsW hs0
    have hb := eulerFrozen_sub_interp_bwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh s hsW hs0
    rw [hdiffM _ _ hsW hmem hge] at hb
    have hd := hrr hmem (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.2]
  · push Not at hs0
    obtain ⟨hmem, hle', hcl⟩ := euler_node_props_fwd t0 δs hδs N h hh hmesh s hsW hs0
    have hb := eulerFrozen_sub_interp_fwd f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt N h hh hmesh s hsW hs0
    rw [hdiffM _ _ hmem hsW hle'] at hb
    have hd := hrr hmem (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]

/-- Limit identification for the Euler sequence: if the interpolants along a mesh sequence
    `h_i → 0` converge pointwise on the working interval to `g` (values in the closed ball
    of radius `Δ/2`), then `g` satisfies the integral equation there. Dominated convergence
    plus `eulerFrozen_sub_interp_small` (frozen map and interpolant merge as the mesh
    shrinks) plus a.e. continuity in the state variable. -/
lemma peano_limit_core {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (δ₀ Δ : ℝ) (hΔ : 0 < Δ)
    (hcyl : OpenCylinder t0 x0 δ₀ Δ ⊆ Ω)
    (δs : ℝ) (hδs : 0 < δs) (hδs_le : δs ≤ δ₀)
    (m : ℝ → ℝ)
    (hbound_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ∀ x ∈ Metric.ball x0 Δ, ‖f (t, x)‖ ≤ m t)
    (hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)))
    (hInt : ∫ x in Ioo (t0 - δs) (t0 + δs), ‖m x‖ ∂volume ≤ Δ / 2)
    (hcont_s : ∀ᵐ t ∂(volume.restrict (Ioo (t0 - δs) (t0 + δs))),
      ContinuousOn (fun x => f (t, x)) (Metric.ball x0 Δ))
    (Ns : ℕ → ℕ) (hs : ℕ → ℝ) (hpos : ∀ i, 0 < hs i)
    (hmeshi : ∀ i, (Ns i : ℝ) * hs i = δs / 2)
    (hto : Tendsto hs atTop (𝓝 0)) (g : ℝ → Fin n → ℝ)
    (hlim : ∀ s ∈ Icc (t0 - δs / 2) (t0 + δs / 2),
      Tendsto (fun i => eulerInterp f t0 (hs i) x0 (Ns i) s) atTop (𝓝 (g s)))
    (hgball : ∀ s ∈ Icc (t0 - δs / 2) (t0 + δs / 2), g s ∈ Metric.closedBall x0 (Δ / 2))
    (t : ℝ) (ht : t ∈ Icc (t0 - δs / 2) (t0 + δs / 2)) :
    g t = x0 + ∫ s in t0..t, f (s, g s) := by
  have hJw_sub : Icc (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δs) (t0 + δs) := by
    rintro x ⟨hax, hxb⟩
    constructor <;> linarith [hδs]
  have ht0 : t0 ∈ Icc (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith, by linarith⟩
  have hsubC : uIcc t0 t ⊆ Icc (t0 - δs / 2) (t0 + δs / 2) := Set.uIcc_subset_Icc ht0 ht
  have hsubI : uIoc t0 t ⊆ Icc (t0 - δs / 2) (t0 + δs / 2) :=
    Set.uIoc_subset_uIcc.trans hsubC
  have hsubO : uIoc t0 t ⊆ Ioo (t0 - δs) (t0 + δs) := hsubI.trans hJw_sub
  have hmeas : ∀ i, AEStronglyMeasurable
      (fun s => f (s, eulerFrozen f t0 (hs i) x0 (Ns i) s)) (volume.restrict (uIoc t0 t)) := by
    intro i
    have := eulerFrozen_integrableOn_compact f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt (Ns i) (hs i) (hpos i) (hmeshi i) isCompact_uIcc
      (hsubC.trans hJw_sub)
    exact (this.mono_set Set.uIoc_subset_uIcc).aestronglyMeasurable
  have hdom : ∀ i, ∀ᵐ s ∂volume, s ∈ uIoc t0 t →
      ‖f (s, eulerFrozen f t0 (hs i) x0 (Ns i) s)‖ ≤ ‖m s‖ := by
    intro i
    have h1 := eulerFrozen_norm_bound f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m
      hbound_s hint_s hInt (Ns i) (hs i) (hpos i) (hmeshi i)
    exact (ae_restrict_iff' measurableSet_uIoc).mp
      (ae_restrict_of_ae_restrict_of_subset hsubO h1)
  have hbI : IntervalIntegrable (fun s => ‖m s‖) volume t0 t :=
    intervalIntegrable_iff.mpr (IntegrableOn.mono_set (Integrable.norm hint_s) hsubO)
  have hcont' := (ae_restrict_iff' measurableSet_uIoc).mp
    (ae_restrict_of_ae_restrict_of_subset hsubO hcont_s)
  have hlim_ae : ∀ᵐ s ∂volume, s ∈ uIoc t0 t →
      Tendsto (fun i => f (s, eulerFrozen f t0 (hs i) x0 (Ns i) s)) atTop
        (𝓝 (f (s, g s))) := by
    filter_upwards [hcont'] with s hs_c hsI
    have hsW := hsubI hsI
    have hd : Tendsto (fun i => eulerFrozen f t0 (hs i) x0 (Ns i) s
        - eulerInterp f t0 (hs i) x0 (Ns i) s) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr, hsmall⟩ := eulerFrozen_sub_interp_small f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl
        δs hδs hδs_le m hbound_s hint_s hInt s hsW ε hε
      obtain ⟨I0, hI0⟩ := eventually_atTop.mp (hto.eventually (gt_mem_nhds hr))
      exact ⟨I0, fun i hi => by
        rw [dist_zero_right]
        exact hsmall (Ns i) (hs i) (hpos i) (hmeshi i) (hI0 i hi)⟩
    have hV : Tendsto (fun i => eulerFrozen f t0 (hs i) x0 (Ns i) s) atTop (𝓝 (g s)) := by
      have := hd.add (hlim s hsW)
      simpa using this
    have hgb : g s ∈ Metric.ball x0 Δ := by
      have := Metric.mem_closedBall.mp (hgball s hsW)
      rw [Metric.mem_ball]
      linarith
    have hcA : ContinuousAt (fun x => f (s, x)) (g s) :=
      (hs_c hsI).continuousAt (Metric.isOpen_ball.mem_nhds hgb)
    exact hcA.tendsto.comp hV
  have hDCT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := t0) (b := t) (l := atTop)
    (F := fun i s => f (s, eulerFrozen f t0 (hs i) x0 (Ns i) s))
    (f := fun s => f (s, g s)) (fun s => ‖m s‖)
    (Eventually.of_forall hmeas) (Eventually.of_forall hdom) hbI hlim_ae
  have hx : Tendsto (fun i => eulerInterp f t0 (hs i) x0 (Ns i) t) atTop
      (𝓝 (x0 + ∫ s in t0..t, f (s, g s))) :=
    tendsto_const_nhds.add hDCT
  exact tendsto_nhds_unique (hlim t ht) hx

/-- Theorem 6 (Peano Carathéodory Existence):
    If `f ∈ CAR(Ω)` and `(t0, x0) ∈ Ω`, then there exists a local AC solution `x`
    defined on `I = (t0 - δ, t0 + δ)` satisfying `x(t0) = x0`. -/
theorem peano_caratheodory_existence {n : ℕ} (f : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Ω : Set (ℝ × (Fin n → ℝ))) (hΩ : IsOpen Ω) (hCAR : CaratheodoryFun f Ω)
    (t0 : ℝ) (x0 : Fin n → ℝ) (h_in : (t0, x0) ∈ Ω) :
    ∃ δ > 0, ∃ (x : ℝ → (Fin n → ℝ)),
      IsCaratheodorySolution f Ω x (Ioo (t0 - δ) (t0 + δ)) ∧ x t0 = x0 := by
  classical
  obtain ⟨δ₀, hδ₀, Δ, hΔ, hcyl, m, hint, -, hcont, hbound⟩ := hCAR (t0, x0) h_in
  dsimp only at hcyl hint hcont hbound
  obtain ⟨δs, hδs, hδs_le, hInt⟩ := peano_cylinder_shrink t0 δ₀ Δ hδ₀ hΔ m hint
  have hsubW : Ioo (t0 - δs) (t0 + δs) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hint_s : IntegrableOn m (Ioo (t0 - δs) (t0 + δs)) := hint.mono_set hsubW
  have hbound_s := ae_restrict_of_ae_restrict_of_subset hsubW hbound
  have hcont_s := ae_restrict_of_ae_restrict_of_subset hsubW hcont
  obtain ⟨g, φ, hφ, hunif, hgball⟩ := eulerSeq_subseq f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs
    hδs_le m hbound_s hint_s hInt
  have hle : t0 - δs / 2 ≤ t0 + δs / 2 := by linarith
  let gf : ℝ → Fin n → ℝ := Set.IccExtend hle g
  have hgf_cont : Continuous gf := g.continuous.Icc_extend'
  have hgf_mem : ∀ t (ht : t ∈ Icc (t0 - δs / 2) (t0 + δs / 2)), gf t = g ⟨t, ht⟩ :=
    fun t ht => Set.IccExtend_of_mem hle g ht
  have hgf_ball : ∀ t, gf t ∈ Metric.closedBall x0 (Δ / 2) :=
    fun t => hgball (Set.projIcc _ _ hle t)
  have hpos : ∀ i, 0 < (δs / 2) / ((φ i : ℝ) + 1) := fun i =>
    eulerSeqMesh_pos δs hδs (φ i)
  have hmeshi : ∀ i, ((φ i + 1 : ℕ) : ℝ) * ((δs / 2) / ((φ i : ℝ) + 1)) = δs / 2 := fun i =>
    eulerSeqMesh_cal δs (φ i) (by
      have : (0 : ℝ) < (φ i : ℝ) + 1 := by positivity
      exact this.ne')
  have hto : Tendsto (fun i => (δs / 2) / ((φ i : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (φ i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    exact Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ 1 h1)
  have hlim : ∀ s ∈ Icc (t0 - δs / 2) (t0 + δs / 2),
      Tendsto (fun i => eulerInterp f t0 ((δs / 2) / ((φ i : ℝ) + 1)) x0 (φ i + 1) s)
        atTop (𝓝 (gf s)) := by
    intro s hs
    rw [hgf_mem s hs]
    exact hunif.tendsto_at ⟨s, hs⟩
  have heq : ∀ t ∈ Icc (t0 - δs / 2) (t0 + δs / 2),
      gf t = x0 + ∫ s in t0..t, f (s, gf s) := fun t ht =>
    peano_limit_core f Ω hCAR t0 x0 δ₀ Δ hΔ hcyl δs hδs hδs_le m hbound_s hint_s hInt
      hcont_s (fun i => φ i + 1) (fun i => (δs / 2) / ((φ i : ℝ) + 1)) hpos hmeshi hto gf
      hlim (fun s _ => hgf_ball s) t ht
  have hIW : Ioo (t0 - δs / 2) (t0 + δs / 2) ⊆ Icc (t0 - δs / 2) (t0 + δs / 2) :=
    Ioo_subset_Icc_self
  have hIO : Ioo (t0 - δs / 2) (t0 + δs / 2) ⊆ Ioo (t0 - δ₀) (t0 + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hgraph : ∀ t ∈ Ioo (t0 - δs / 2) (t0 + δs / 2), (t, gf t) ∈ Ω := by
    intro t ht
    apply hcyl
    refine Set.mk_mem_prod (hIO ht) ?_
    have := Metric.mem_closedBall.mp (hgf_ball t)
    rw [Metric.mem_ball]
    linarith
  have hconI : ContinuousOn gf (Ioo (t0 - δs / 2) (t0 + δs / 2)) := hgf_cont.continuousOn
  have ht0I : t0 ∈ Ioo (t0 - δs / 2) (t0 + δs / 2) := ⟨by linarith, by linarith⟩
  have hint_eq : ∀ t1 ∈ Ioo (t0 - δs / 2) (t0 + δs / 2),
      ∀ t2 ∈ Ioo (t0 - δs / 2) (t0 + δs / 2),
      gf t2 - gf t1 = ∫ s in t1..t2, f (s, gf s) := by
    intro t1 h1 t2 h2
    have hI1 : IntervalIntegrable (fun s => f (s, gf s)) volume t0 t1 :=
      (caratheodory_integrableOn_compact f Ω hCAR gf hconI hgraph isCompact_uIcc
        (Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) ht0I h1)).intervalIntegrable
    have hI2 : IntervalIntegrable (fun s => f (s, gf s)) volume t0 t2 :=
      (caratheodory_integrableOn_compact f Ω hCAR gf hconI hgraph isCompact_uIcc
        (Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) ht0I h2)).intervalIntegrable
    rw [heq t1 (hIW h1), heq t2 (hIW h2),
      ← intervalIntegral.integral_interval_sub_left hI2 hI1]
    abel
  refine ⟨δs / 2, by positivity, gf, ?_, ?_⟩
  · exact (caratheodory_integral_equivalence f Ω hCAR gf _ Set.ordConnected_Ioo hconI
      hgraph).mpr hint_eq
  · have := heq t0 ⟨by linarith, by linarith⟩
    simpa using this

end SteinGate
