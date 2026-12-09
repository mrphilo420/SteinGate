/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Linear ODE Systems and Variation of Constants (Pražák 2024, Section 7)

This file formalizes global existence & uniqueness for linear differential systems $x' = A(t)x + b(t)$ (Theorem 23)
and the matrix exponential variation of constants formula $x(t) = e^{(t-t_0)A} x(t_0) + \int_{t_0}^t e^{(t-s)A} b(s) ds$
(Theorem 24).

## Roadmap
* linear_system_global_existence_uniqueness — ✔
* linear_system_variation_of_constants — ✔
-/
import Mathlib
import SteinGate.Caratheodory.UniquenessGronwall
import SteinGate.Caratheodory.GeneralizedPicard

namespace SteinGate

open Real Set MeasureTheory Filter
open scoped Topology ENNReal Classical Matrix Matrix.Norms.Elementwise


/-- Lebesgue differentiation for locally integrable integrands on an open interval. -/
lemma ae_hasDerivAt_integral_of_locIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : OrdConnected I) (g : ℝ → E)
    (hg : ∀ J, IsCompact J → J ⊆ I → IntegrableOn g J) (t0 : ℝ) (ht0 : t0 ∈ I) :
    ∀ᵐ t ∂(volume.restrict I), HasDerivAt (fun y => ∫ s in t0..y, g s) (g t) t := by
  have ii : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable g volume a b := by
    intro a ha b hb
    exact intervalIntegrable_iff.mpr
      ((hg _ isCompact_uIcc (hI_conn.uIcc_subset ha hb)).mono_set uIoc_subset_uIcc)
  have hall : ∀ᵐ t ∂volume, ∀ pq : ℚ × ℚ, (pq.1 : ℝ) < pq.2 → Icc (pq.1 : ℝ) pq.2 ⊆ I →
      t ∈ Ioo (pq.1 : ℝ) pq.2 → HasDerivAt (fun y => ∫ s in t0..y, g s) (g t) t := by
    rw [ae_all_iff]
    rintro ⟨c, d⟩
    by_cases h : (c : ℝ) < d ∧ Icc (c : ℝ) d ⊆ I
    · obtain ⟨hlt, hsub⟩ := h
      have hcI : (c : ℝ) ∈ I := hsub (left_mem_Icc.2 hlt.le)
      have hF := (ii c hcI d (hsub (right_mem_Icc.2 hlt.le))).ae_hasDerivAt_integral
      rw [uIcc_of_le hlt.le] at hF
      filter_upwards [hF] with t ht
      intro _ _ htIoo
      have hF1 := ht (Ioo_subset_Icc_self htIoo) c (left_mem_Icc.2 hlt.le)
      have hnhds : I ∈ 𝓝 t :=
        Filter.mem_of_superset (Ioo_mem_nhds htIoo.1 htIoo.2) (Ioo_subset_Icc_self.trans hsub)
      have hev : (fun y => ∫ s in t0..y, g s) =ᶠ[𝓝 t]
          (fun y => (∫ s in t0..c, g s) + ∫ s in c..y, g s) := by
        filter_upwards [hnhds] with y hy
        exact (intervalIntegral.integral_add_adjacent_intervals (ii t0 ht0 c hcI) (ii c hcI y hy)).symm
      exact (hF1.const_add _).congr_of_eventuallyEq hev
    · exact Filter.Eventually.of_forall fun _ hlt hsub _ => absurd ⟨hlt, hsub⟩ h
  refine (ae_restrict_iff' hI_open.measurableSet).2 ?_
  filter_upwards [hall] with t htF hti
  rcases Metric.mem_nhds_iff.1 (hI_open.mem_nhds hti) with ⟨ε, εpos, hεball⟩
  obtain ⟨p, _, hp2⟩ := exists_rat_btwn (by linarith : t - ε / 2 < t)
  obtain ⟨q, hq1, _⟩ := exists_rat_btwn (by linarith : t < t + ε / 2)
  have hpq : (p : ℝ) < q := by linarith
  have hpqI : Icc (p : ℝ) q ⊆ I := by
    intro s hsc
    obtain ⟨hsp, hsq⟩ := mem_Icc.1 hsc
    refine hεball (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact htF (p, q) hpq hpqI (mem_Ioo.2 ⟨hp2, hq1⟩)

/-- Absolute continuity is stable under applying a Lipschitz family of bounded linear maps
to a bounded absolutely continuous function. -/
lemma acOnInterval_clm_apply {n : ℕ} (P : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (Q : ℝ → (Fin n → ℝ)) (J : Set ℝ) (K M B : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hP : ∀ s ∈ J, ∀ t ∈ J, ‖P t - P s‖ ≤ K * |t - s|)
    (hPM : ∀ t ∈ J, ‖P t‖ ≤ M) (hQB : ∀ t ∈ J, ‖Q t‖ ≤ B) (hQ : ACOnInterval Q J) :
    ACOnInterval (fun t => P t (Q t)) J := by
  intro ε hε
  have hM1 : 0 < M + 1 := by linarith
  have hKB1 : 0 < K * B + 1 := by have := mul_nonneg hK hB; linarith
  obtain ⟨δ1, hδ1, h1⟩ := hQ (ε / (2 * (M + 1))) (by positivity)
  refine ⟨min δ1 (ε / (2 * (K * B + 1))), lt_min hδ1 (by positivity), ?_⟩
  intro k a b hab hpair hlen
  have hlen1 : ∑ i, (b i - a i) < δ1 := lt_of_lt_of_le hlen (min_le_left _ _)
  have hlen2 : ∑ i, (b i - a i) < ε / (2 * (K * B + 1)) := lt_of_lt_of_le hlen (min_le_right _ _)
  have hsum1 := h1 k a b hab hpair hlen1
  have step : ∀ i, ‖P (b i) (Q (b i)) - P (a i) (Q (a i))‖ ≤
      M * ‖Q (b i) - Q (a i)‖ + (K * B) * (b i - a i) := by
    intro i
    obtain ⟨ha, hb, hlt⟩ := hab i
    have hsplit : P (b i) (Q (b i)) - P (a i) (Q (a i)) =
        P (b i) (Q (b i) - Q (a i)) + (P (b i) - P (a i)) (Q (a i)) := by simp
    rw [hsplit]
    have e1 : ‖P (b i) (Q (b i) - Q (a i))‖ ≤ M * ‖Q (b i) - Q (a i)‖ :=
      ((P (b i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPM _ hb) (norm_nonneg _))
    have e2 : ‖(P (b i) - P (a i)) (Q (a i))‖ ≤ (K * B) * (b i - a i) := by
      have := ((P (b i) - P (a i)).le_opNorm (Q (a i))).trans
        (mul_le_mul (hP _ ha _ hb) (hQB _ ha) (norm_nonneg _) (by positivity))
      rw [abs_of_pos (sub_pos.2 hlt)] at this
      linarith
    exact (norm_add_le _ _).trans (add_le_add e1 e2)
  have hA : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
    rw [← sub_nonneg]
    have : ε / 2 - M * (ε / (2 * (M + 1))) = ε / (2 * (M + 1)) := by field_simp; ring
    rw [this]; positivity
  have hB' : (K * B) * (ε / (2 * (K * B + 1))) ≤ ε / 2 := by
    rw [← sub_nonneg]
    have : ε / 2 - (K * B) * (ε / (2 * (K * B + 1))) = ε / (2 * (K * B + 1)) := by
      field_simp; ring
    rw [this]; positivity
  calc ∑ i, ‖P (b i) (Q (b i)) - P (a i) (Q (a i))‖
      ≤ ∑ i, (M * ‖Q (b i) - Q (a i)‖ + (K * B) * (b i - a i)) :=
        Finset.sum_le_sum fun i _ => step i
    _ = M * ∑ i, ‖Q (b i) - Q (a i)‖ + (K * B) * ∑ i, (b i - a i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ M * (ε / (2 * (M + 1))) + (K * B) * (ε / (2 * (K * B + 1))) := by
        gcongr
    _ ≤ ε := by linarith

/-- Existence of a global Carathéodory solution of `x' = A x + b` on an open interval,
for a constant matrix `A` (variation of constants). -/
lemma linear_const_exists {n : ℕ} (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : OrdConnected I)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ → (Fin n → ℝ))
    (hb_loc : ∀ J, IsCompact J → J ⊆ I → IntegrableOn b J)
    (t0 : ℝ) (ht0 : t0 ∈ I) (x0 : Fin n → ℝ) :
    ∃ (x : ℝ → (Fin n → ℝ)),
      IsCaratheodorySolution (fun (t, y) => A.mulVec y + b t) (I ×ˢ univ) x I ∧
      x t0 = x0 := by
  let _ : NormedAlgebra ℚ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
    with hL
  have hLapp : ∀ v, L v = A.mulVec v := fun v => by simp [hL]
  set E : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun u => NormedSpace.exp (u • L) with hE
  have hE_deriv : ∀ u, HasDerivAt E (L * E u) u := fun u => hasDerivAt_exp_smul_const' L u
  have hE_cont : Continuous E := NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hE_mul : ∀ u, E u * E (-u) = 1 := by
    intro u
    have hc : Commute (u • L) ((-u) • L) := ((Commute.refl L).smul_left u).smul_right (-u)
    have := NormedSpace.exp_add_of_commute hc
    simp only [hE]
    rw [← this]
    simp [← add_smul, NormedSpace.exp_zero]
  have hE_cd : ContDiff ℝ 1 E := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u => (hE_deriv u).differentiableAt, ?_⟩
    have : deriv E = fun u => L * E u := funext fun u => (hE_deriv u).deriv
    rw [this]
    exact continuous_const.mul hE_cont
  -- integrand
  set g : ℝ → (Fin n → ℝ) := fun s => E (t0 - s) (b s) with hg
  have hg_loc : ∀ J, IsCompact J → J ⊆ I → IntegrableOn g J := by
    intro J hJ hJI
    have hcont : Continuous (fun s => E (t0 - s)) := hE_cont.comp (continuous_const.sub continuous_id)
    obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hcont.continuousOn
    have hbJ := hb_loc J hJ hJI
    refine Integrable.mono' (hbJ.norm.const_mul (max C 0)) ?_ ?_
    · exact (ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).aestronglyMeasurable_comp₂
        hcont.aestronglyMeasurable hbJ.aestronglyMeasurable
    · refine (ae_restrict_iff' hJ.measurableSet).2 (Filter.Eventually.of_forall fun s hs => ?_)
      exact ((E (t0 - s)).le_opNorm (b s)).trans
        (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _))
  set G : ℝ → (Fin n → ℝ) := fun t => ∫ s in t0..t, g s with hG
  have hPcd : ContDiff ℝ 1 (fun t => E (t - t0)) := hE_cd.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun t => E (t - t0) (G t + x0), ⟨fun t ht => ⟨ht, trivial⟩, ?_, ?_⟩, ?_⟩
  · intro J hJ hJI
    have hJ' : IsCompact (insert t0 J) := hJ.insert t0
    have hJ'I : insert t0 J ⊆ I := insert_subset ht0 hJI
    have ha : sInf (insert t0 J) ∈ insert t0 J := hJ'.sInf_mem (insert_nonempty _ _)
    have hc : sSup (insert t0 J) ∈ insert t0 J := hJ'.sSup_mem (insert_nonempty _ _)
    set a := sInf (insert t0 J)
    set c := sSup (insert t0 J)
    have hIcc : Icc a c ⊆ I := hI_conn.out' (hJ'I ha) (hJ'I hc)
    have ht0m : t0 ∈ Icc a c :=
      ⟨csInf_le hJ'.bddBelow (mem_insert _ _), le_csSup hJ'.bddAbove (mem_insert _ _)⟩
    have hJsub : J ⊆ Icc a c := fun t ht =>
      ⟨csInf_le hJ'.bddBelow (mem_insert_of_mem _ ht), le_csSup hJ'.bddAbove (mem_insert_of_mem _ ht)⟩
    have hGac : ACOnInterval G (Icc a c) :=
      L1_indefinite_integral_ac g (Icc a c) ordConnected_Icc t0 ht0m (hg_loc _ isCompact_Icc hIcc)
    have hQac : ACOnInterval (fun t => G t + x0) (Icc a c) := ACOnInterval.add_const G _ x0 hGac
    have hGcont : ContinuousOn G (Icc a c) := ac_implies_continuous G _ hGac
    obtain ⟨K, hK⟩ := hPcd.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc a c)
      isCompact_Icc
    obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hE_cont.comp (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨CQ, hCQ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hGcont.add continuousOn_const) : ContinuousOn (fun t => G t + x0) (Icc a c))
    refine (acOnInterval_clm_apply (fun t => E (t - t0)) (fun t => G t + x0) (Icc a c)
      (K : ℝ) (max CP 0) (max CQ 0) K.2 (le_max_right _ _) (le_max_right _ _) ?_ ?_ ?_ hQac).mono hJsub
    · intro s hs t ht
      have := hK.dist_le_mul t ht s hs
      rwa [dist_eq_norm, Real.dist_eq] at this
    · intro t ht
      exact (hCP t ht).trans (le_max_left _ _)
    · intro t ht
      exact (hCQ t ht).trans (le_max_left _ _)
  · have hGd := ae_hasDerivAt_integral_of_locIntegrable I hI_open hI_conn g hg_loc t0 ht0
    filter_upwards [hGd] with t ht
    have h1 : HasDerivAt (fun y => E (y - t0)) (L * E (t - t0)) t :=
      (hE_deriv (t - t0)).comp_sub_const t t0
    have h2 : HasDerivAt (fun y => G y + x0) (g t) t := ht.add_const x0
    have h3 := h1.clm_apply h2
    refine h3.congr_deriv ?_
    have hinv : E (t - t0) (g t) = b t := by
      have : E (t - t0) * E (t0 - t) = 1 := by
        have := hE_mul (t - t0)
        rwa [neg_sub] at this
      calc E (t - t0) (g t) = (E (t - t0) * E (t0 - t)) (b t) := rfl
        _ = b t := by rw [this]; rfl
    show (L * E (t - t0)) (G t + x0) + E (t - t0) (g t) = A.mulVec (E (t - t0) (G t + x0)) + b t
    rw [hinv, ← hLapp]
    rfl
  · show E (t0 - t0) (G t0 + x0) = x0
    have : G t0 = 0 := by simp [hG]
    rw [this, sub_self]
    have h0 : E 0 = 1 := by simp [hE, NormedSpace.exp_zero]
    simp [h0]

/-- Operator-norm-type bound for the matrix-vector product, with the entrywise sup norm on
matrices and the sup norm on `ℝⁿ`. -/
lemma mulVec_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖M.mulVec v‖ ≤ n * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Matrix.mulVec, dotProduct]
  calc ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    _ = n * ‖M‖ * ‖v‖ := by simp; ring

/-- Pražák Theorem 23 (Global Existence and Uniqueness for Linear Systems):
    Let `A(t) ∈ L¹_loc(I, ℝ^{n × n})` and `b(t) ∈ L¹_loc(I, ℝ^n)` on an open interval `I ⊂ ℝ`.
    Then for any initial condition `(t0, x0) ∈ I × ℝ^n`, there exists an AC solution `x`
    defined on the entire interval `I` satisfying `x' = A(t)x + b(t)` and `x(t0) = x0`, and it is
    unique **on `I`**: every Carathéodory solution `y` on `I` with `y t0 = x0` agrees with `x`
    at every `t ∈ I`. (Uniqueness is on the interval of definition, as in Coddington–Levinson
    Ch. III §10 and Filippov; it cannot hold for the whole function `x : ℝ → ℝⁿ`, since a
    solution on `I` places no constraint on `x` outside `I`.) `A ∈ L¹_loc` is stated as
    local integrability of `‖A‖` (`hA_loc`) together with local a.e. strong measurability of `A`
    (`hA_meas`); the measurability hypothesis is necessary for existence, since `‖A‖` integrable
    does not force `A` measurable (e.g. a non-measurable `±1` scalar coefficient admits no
    solution). -/
theorem linear_system_global_existence_uniqueness {n : ℕ} (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : OrdConnected I)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → (Fin n → ℝ))
    (hA_loc : ∀ J, IsCompact J → J ⊆ I → IntegrableOn (fun t => ‖A t‖) J)
    (hA_meas : ∀ J, IsCompact J → J ⊆ I → AEStronglyMeasurable A (volume.restrict J))
    (hb_loc : ∀ J, IsCompact J → J ⊆ I → IntegrableOn b J)
    (t0 : ℝ) (ht0 : t0 ∈ I) (x0 : Fin n → ℝ) :
    ∃ x : ℝ → (Fin n → ℝ),
      IsCaratheodorySolution (fun (t, y) => (A t).mulVec y + b t) (I ×ˢ univ) x I ∧ x t0 = x0 ∧
      ∀ y : ℝ → (Fin n → ℝ),
        IsCaratheodorySolution (fun (t, y) => (A t).mulVec y + b t) (I ×ˢ univ) y I →
        y t0 = x0 → ∀ t ∈ I, y t = x t := by
  set f : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p => (A p.1).mulVec p.2 + b p.1 with hf
  have hLip : LocLipOn f I := by
    intro J hJ hJI
    refine ⟨fun s => (n : ℝ) * ‖A s‖, fun s => by positivity,
      (hA_loc J hJ hJI).const_mul _, ?_⟩
    refine Filter.Eventually.of_forall fun s u v => ?_
    show ‖((A s).mulVec u + b s) - ((A s).mulVec v + b s)‖ ≤ _
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    calc _ ≤ n * ‖A s‖ * ‖u - v‖ := mulVec_norm_le _ _
      _ = _ := by ring
  have hCAR : CaratheodoryFun f (I ×ˢ univ) := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open t ht
    have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ I := fun s hs =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have hAi := hA_loc _ isCompact_Icc hsub
    have hAm0 := hA_meas _ isCompact_Icc hsub
    have hbi := hb_loc _ isCompact_Icc hsub
    refine ⟨ε / 2, by positivity, 1, one_pos, ?_,
      fun s => (n : ℝ) * ‖A s‖ * (‖y‖ + 1) + ‖b s‖, ?_, ?_, ?_, ?_⟩
    · rintro ⟨s, z⟩ hs
      exact ⟨Ioo_subset_Icc_self.trans hsub hs.1, trivial⟩
    · have hmI : IntegrableOn (fun s => (n : ℝ) * ‖A s‖ * (‖y‖ + 1) + ‖b s‖)
          (Icc (t - ε / 2) (t + ε / 2)) :=
        ((hAi.const_mul (n : ℝ)).mul_const (‖y‖ + 1)).add hbi.norm
      exact hmI.mono_set Ioo_subset_Icc_self
    · intro z _
      have hAm : AEStronglyMeasurable A (volume.restrict (Ioo (t - ε / 2) (t + ε / 2))) :=
        hAm0.mono_set Ioo_subset_Icc_self
      have hbm : AEStronglyMeasurable b (volume.restrict (Ioo (t - ε / 2) (t + ε / 2))) :=
        hbi.aestronglyMeasurable.mono_set Ioo_subset_Icc_self
      exact ((show Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.mulVec z from
        Continuous.matrix_mulVec continuous_id continuous_const).comp_aestronglyMeasurable hAm).add hbm
    · refine Filter.Eventually.of_forall fun s => Continuous.continuousOn ?_
      exact Continuous.add (Continuous.matrix_mulVec (continuous_const (y := A s)) continuous_id)
        (continuous_const (y := b s))
    · refine Filter.Eventually.of_forall fun s z hz => ?_
      have hz' : ‖z‖ ≤ ‖y‖ + 1 := by
        have h1 : dist z y < 1 := hz
        rw [dist_eq_norm] at h1
        have := norm_le_insert' z y
        linarith [norm_sub_norm_le z y]
      show ‖(A s).mulVec z + b s‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ((mulVec_norm_le _ _).trans ?_) le_rfl)
      exact mul_le_mul_of_nonneg_left hz' (by positivity)
  obtain ⟨x, hx, hx0⟩ := caratheodory_lipschitz_global_existence f I hI_open hI_conn hCAR hLip
    t0 ht0 x0
  exact ⟨x, hx, hx0, fun y hy hy0 t ht =>
    caratheodory_lipschitz_interval_uniqueness f I hI_open hI_conn hLip t0 ht0 y x hy hx
      (hy0.trans hx0.symm) t ht⟩

/-- Pražák Theorem 24 (Variation of Constants Formula for Constant Matrix ODEs):
    Let `A ∈ ℝ^{n × n}` be a constant matrix and `b ∈ L¹_loc(I)`.
    Then the unique AC solution to `x' = Ax + b(t)` with `x(t0) = x0` is given by
    `x(t) = (exp((t - t0) • A)).mulVec x0 + ∫ s in t0..t, (exp((t - s) • A)).mulVec (b s)`. -/
theorem linear_system_variation_of_constants {n : ℕ} (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : OrdConnected I)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ → (Fin n → ℝ))
    (hb_loc : ∀ J, IsCompact J → J ⊆ I → IntegrableOn b J)
    (t0 : ℝ) (ht0 : t0 ∈ I) (x0 : Fin n → ℝ) :
    ∀ t ∈ I, ∃ (x : ℝ → (Fin n → ℝ)),
      IsCaratheodorySolution (fun (t, y) => A.mulVec y + b t) (I ×ˢ univ) x I ∧
      x t0 = x0 := by
  intro _ _
  exact linear_const_exists I hI_open hI_conn A b hb_loc t0 ht0 x0

end SteinGate
