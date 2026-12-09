/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P15: the `L²` ambient eigenvector of `T₁ + p⊗p`

`CvMSineBasisDensity.lean` proved `SineSpanDense` and the unconditional invariance of the closed
augmented span `V = closure (span ({e_k} ∪ {1}))`. This module lifts the coefficient-level
`ambientBlock_eigenvector` to a genuine vector statement: for every root `μ ≠ 0` of the ambient
secular function off `closure (range λ)` there is `x : L²(ν₁)`, `x ≠ 0`, with
`(T₁ + p⊗p) x = μ • x`.

## Structure

* `norm_sum_smul_orthonormal_finset`, `summable_smul_of_summable_sq`: for an orthonormal family
  in a complete inner product space, square-summable coefficients give a summable vector series
  (Cauchy criterion + the orthonormal partial-sum norm identity).
* `ambientCoeff`, `ambientConst`, `ambientVec`: the explicit vector
  `x = Σ_k (m_{k+1}/(μ − λ_{k+1})) e_{k+1} + (1/(2μ))·1`.
* `crossOperator_modeLp`, `crossOperator_oneLp`, `crossOperator_inner_symm`: the generator
  actions and self-adjointness of `T₁ + p⊗p`.
* `eq_zero_of_mem_augmentedSpan_of_inner_modeLp_eq_zero`: an element of `V` orthogonal to the
  orthonormal family `{e_k} ∪ {1}` is zero.
* `ambientEigenvector`: the eigenvector theorem, proved by checking the inner products against
  the dense family and extending by the characterisation above.

## Roadmap

- ✔ `norm_sum_smul_orthonormal_finset`, `summable_smul_of_summable_sq` — orthonormal convergence.
- ✔ `crossOperator_modeLp`, `crossOperator_oneLp`, `crossOperator_inner_symm`.
- ✔ `ambientCoeff`, `ambientConst`, `ambientVec`, `inner_ambientVec_*`, `inner_cornerCdfLp_ambientVec`.
- ✔ `ambientEigenvector` — `∃ x ≠ 0, crossOperator x = μ • x`.
- ⏳ the `d ≥ 2` tensor assembly.
-/
import Mathlib
import SteinGate.CvM.CvMSineBasisDensity

namespace SteinGate

set_option maxHeartbeats 1000000

open MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! ### Orthonormal series convergence -/

/-- **Norm of an orthonormal finite sum**: `‖∑_{k∈s} c_k v_k‖² = ∑_{k∈s} c_k²`. -/
lemma norm_sum_smul_orthonormal_finset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ℕ → E} (hv : Orthonormal ℝ v) (c : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ k ∈ s, c k • v k‖ ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : inner ℝ (c a • v a) (∑ k ∈ s, c k • v k) = 0 := by
        rw [real_inner_smul_left, inner_sum]
        rw [show (∑ k ∈ s, inner ℝ (v a) (c k • v k)) = 0 from by
          apply Finset.sum_eq_zero
          intro k hk
          rw [real_inner_smul_right]
          have hak : a ≠ k := fun h => ha (h ▸ hk)
          rw [hv.2 hak]
          ring]
        ring
      have hp2 : ‖c a • v a + ∑ k ∈ s, c k • v k‖ ^ 2
          = ‖c a • v a‖ ^ 2 + ‖∑ k ∈ s, c k • v k‖ ^ 2 := by
        simpa [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [hp2, ih, norm_smul, hv.1 a, mul_one, Real.norm_eq_abs, sq_abs]

/-- **Orthonormal series convergence.** Square-summable coefficients against an orthonormal
family give a summable vector series (Cauchy criterion plus the orthonormal norm identity). -/
lemma summable_smul_of_summable_sq_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℕ → E} (hv : Orthonormal ℝ v) {c : ℕ → ℝ}
    (hc : Summable fun k => (c k) ^ 2) : Summable fun k => c k • v k := by
  classical
  rw [summable_iff_cauchySeq_finset]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim : Tendsto
      (fun N : ℕ => (∑' k, (c k) ^ 2) - ∑ k ∈ Finset.range N, (c k) ^ 2)
      atTop (𝓝 ((∑' k, (c k) ^ 2) - (∑' k, (c k) ^ 2))) :=
    (tendsto_const_nhds (x := ∑' k, (c k) ^ 2)).sub hc.hasSum.tendsto_sum_nat
  rw [sub_self] at hlim
  have hpos : (0 : ℝ) < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_lt_nhds hpos)).exists
  refine ⟨Finset.range N, ?_⟩
  intro s hs t ht
  have hsN : Finset.range N ⊆ s := hs
  have htN : Finset.range N ⊆ t := ht
  -- the two tail bounds
  have hs_le : ∑ k ∈ s, (c k) ^ 2 ≤ ∑' k, (c k) ^ 2 :=
    hc.sum_le_tsum s (fun k _ => sq_nonneg _)
  have ht_le : ∑ k ∈ t, (c k) ^ 2 ≤ ∑' k, (c k) ^ 2 :=
    hc.sum_le_tsum t (fun k _ => sq_nonneg _)
  have hmono_s : ∑ k ∈ Finset.range N, (c k) ^ 2 ≤ ∑ k ∈ s ∩ t, (c k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_inter.mpr ⟨hsN hk, htN hk⟩) (fun k _ _ => sq_nonneg _)
  have hsdiff : ∑ k ∈ s \ t, (c k) ^ 2
      = ∑ k ∈ s, (c k) ^ 2 - ∑ k ∈ s ∩ t, (c k) ^ 2 := by
    have h := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := s)
      (f := fun k => (c k) ^ 2) (Finset.inter_subset_left)
    have hset : s \ (s ∩ t) = s \ t := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hset] at h
    linarith
  have htdiff : ∑ k ∈ t \ s, (c k) ^ 2
      = ∑ k ∈ t, (c k) ^ 2 - ∑ k ∈ s ∩ t, (c k) ^ 2 := by
    have h := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := t)
      (f := fun k => (c k) ^ 2) (Finset.inter_subset_right)
    have hset : t \ (s ∩ t) = t \ s := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hset] at h
    linarith
  have hbound_s : ∑ k ∈ s \ t, (c k) ^ 2
      ≤ (∑' k, (c k) ^ 2) - ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [hsdiff]
    linarith
  have hbound_t : ∑ k ∈ t \ s, (c k) ^ 2
      ≤ (∑' k, (c k) ^ 2) - ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [htdiff]
    linarith
  -- the difference of the two finite sums
  have hdiff : (∑ k ∈ s, c k • v k) - (∑ k ∈ t, c k • v k)
      = (∑ k ∈ s \ t, c k • v k) - (∑ k ∈ t \ s, c k • v k) := by
    have hs1 := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := s)
      (f := fun k => c k • v k) (Finset.inter_subset_left)
    have ht1 := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := t)
      (f := fun k => c k • v k) (Finset.inter_subset_right)
    have hset_s : s \ (s ∩ t) = s \ t := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hset_t : t \ (s ∩ t) = t \ s := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hset_s] at hs1
    rw [hset_t] at ht1
    rw [← hs1, ← ht1]
    abel
  have horth : inner ℝ (∑ k ∈ s \ t, c k • v k) (∑ k ∈ t \ s, c k • v k) = 0 := by
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left, real_inner_smul_right]
    have hij : i ≠ j := by
      intro h
      rw [h] at hi
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
    rw [hv.2 hij]
    ring
  have hpyth : ‖(∑ k ∈ s \ t, c k • v k) - (∑ k ∈ t \ s, c k • v k)‖ ^ 2
      = ‖∑ k ∈ s \ t, c k • v k‖ ^ 2 + ‖∑ k ∈ t \ s, c k • v k‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
      (∑ k ∈ s \ t, c k • v k) (-(∑ k ∈ t \ s, c k • v k)) (by
        rw [inner_neg_right, horth, neg_zero])
    have hsub : (∑ k ∈ s \ t, c k • v k) - (∑ k ∈ t \ s, c k • v k)
        = (∑ k ∈ s \ t, c k • v k) + (-(∑ k ∈ t \ s, c k • v k)) := by abel
    rw [hsub]
    simpa [pow_two] using h
  have hlt : ∑ k ∈ s \ t, (c k) ^ 2 + ∑ k ∈ t \ s, (c k) ^ 2 < ε ^ 2 := by
    have h1 := hbound_s
    have h2 := hbound_t
    linarith
  have hsq : ‖(∑ k ∈ s \ t, c k • v k) - (∑ k ∈ t \ s, c k • v k)‖ ^ 2 < ε ^ 2 := by
    rw [hpyth, norm_sum_smul_orthonormal_finset hv, norm_sum_smul_orthonormal_finset hv]
    exact hlt
  rw [dist_eq_norm, hdiff]
  nlinarith [hsq, norm_nonneg ((∑ k ∈ s \ t, c k • v k) - (∑ k ∈ t \ s, c k • v k)), hε]

/-! ### Actions and self-adjointness of `T₁ + p⊗p` -/

lemma crossOperator_modeLp (k : ℕ) (hk : 1 ≤ k) :
    crossOperator (modeLp k) = lambda1 k • modeLp k + crossMoment k • cornerCdfLp := by
  rw [crossOperator, add_apply, cvmCovOperator_modeLp k hk, InnerProductSpace.rankOne_apply,
    inner_cornerCdfLp_modeLp]

lemma crossOperator_oneLp :
    crossOperator (oneLp : CvmL2) = (1 / 2 : ℝ) • cornerCdfLp := by
  rw [crossOperator, add_apply, cvmCovOperator_oneLp, zero_add,
    InnerProductSpace.rankOne_apply, inner_cornerCdfLp_oneLp]

lemma crossOperator_inner_symm (x y : CvmL2) :
    ⟪crossOperator x, y⟫_ℝ = ⟪x, crossOperator y⟫_ℝ := by
  simp only [crossOperator, add_apply,
    inner_add_left, inner_add_right, cvmCovOperator_inner_symm,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, real_inner_smul_right]
  rw [show ⟪x, cornerCdfLp⟫_ℝ = ⟪cornerCdfLp, x⟫_ℝ from
    real_inner_comm (cornerCdfLp) x]
  ring

/-! ### The explicit ambient vector -/

/-- The sine coefficients of the ambient eigenvector. -/
noncomputable def ambientCoeff (μ : ℝ) (k : ℕ) : ℝ :=
  crossMoment (k + 1) / (μ - lambda1 (k + 1))

/-- The constant coordinate of the ambient eigenvector. -/
noncomputable def ambientConst (μ : ℝ) : ℝ := 1 / (2 * μ)

/-- The explicit ambient eigenvector at a secular root `μ`:
`Σ_k (m_{k+1}/(μ − λ_{k+1})) e_{k+1} + (1/(2μ))·1`. -/
noncomputable def ambientVec (μ : ℝ) : CvmL2 :=
  (∑' k : ℕ, ambientCoeff μ k • modeLp (k + 1)) + ambientConst μ • (oneLp : CvmL2)

/-- Inner product against a sine series. -/
lemma inner_tsum_smul_modeLp {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) (y : CvmL2) :
    ⟪y, ∑' k : ℕ, c k • modeLp (k + 1)⟫_ℝ
      = ∑' k : ℕ, c k * ⟪y, modeLp (k + 1)⟫_ℝ := by
  have hmap := (innerSL ℝ y).map_tsum hsum
  simp only [innerSL_apply_apply] at hmap
  rw [hmap]
  exact tsum_congr (fun k => by rw [real_inner_smul_right])

lemma inner_modeLp_ambientVec {μ : ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) (hc : ∀ k, c k = ambientCoeff μ k)
    (j : ℕ) : ⟪modeLp (j + 1), ambientVec μ⟫_ℝ = ambientCoeff μ j := by
  rw [ambientVec, inner_add_right, (show (∑' k : ℕ, ambientCoeff μ k • modeLp (k + 1))
      = ∑' k : ℕ, c k • modeLp (k + 1) from by rw [funext hc]),
    inner_tsum_smul_modeLp hsum, inner_smul_right, inner_modeLp_oneLp, mul_zero, add_zero]
  rw [show (fun k : ℕ => c k * ⟪modeLp (j + 1), modeLp (k + 1)⟫_ℝ)
      = fun k => ambientCoeff μ k * (if k = j then 1 else 0) from by
    funext k
    rw [hc k, inner_modeLp_modeLp (j + 1) (k + 1) (by omega) (by omega)]
    by_cases hk : k = j
    · subst hk; simp
    · rw [ite_eq_right (by omega : ¬ (j + 1 = k + 1)), ite_eq_right hk, mul_zero]]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    rw [ite_eq_right hk, mul_zero]

lemma inner_oneLp_ambientVec {μ : ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) (hc : ∀ k, c k = ambientCoeff μ k) :
    ⟪(oneLp : CvmL2), ambientVec μ⟫_ℝ = ambientConst μ := by
  rw [ambientVec, inner_add_right, (show (∑' k : ℕ, ambientCoeff μ k • modeLp (k + 1))
      = ∑' k : ℕ, c k • modeLp (k + 1) from by rw [funext hc]),
    inner_tsum_smul_modeLp hsum, inner_smul_right, inner_oneLp_oneLp, mul_one]
  rw [show (fun k : ℕ => c k * ⟪(oneLp : CvmL2), modeLp (k + 1)⟫_ℝ) = fun _ => (0 : ℝ) from by
    funext k
    rw [real_inner_comm (modeLp (k + 1)) (oneLp), inner_modeLp_oneLp, mul_zero]]
  rw [tsum_zero, zero_add]

lemma inner_cornerCdfLp_ambientVec {μ : ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) (hc : ∀ k, c k = ambientCoeff μ k) :
    ⟪cornerCdfLp, ambientVec μ⟫_ℝ
      = (∑' k : ℕ, ambientCoeff μ k * crossMoment (k + 1)) + ambientConst μ * (1 / 2) := by
  rw [ambientVec, inner_add_right, (show (∑' k : ℕ, ambientCoeff μ k • modeLp (k + 1))
      = ∑' k : ℕ, c k • modeLp (k + 1) from by rw [funext hc]),
    inner_tsum_smul_modeLp hsum, inner_smul_right, inner_cornerCdfLp_oneLp]
  congr 1
  exact tsum_congr (fun k => by simp only [hc k, inner_cornerCdfLp_modeLp])

/-! ### Membership of the ambient vector in the invariant carrier -/

lemma tsum_smul_modeLp_mem_augmentedSpan {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) :
    (∑' k : ℕ, c k • modeLp (k + 1)) ∈ augmentedSpan.topologicalClosure := by
  have hseq : ∀ N : ℕ, (∑ k ∈ Finset.range N, c k • modeLp (k + 1))
      ∈ sineSpan := fun N =>
    Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, c k • modeLp (k + 1))
      atTop (𝓝 (∑' k : ℕ, c k • modeLp (k + 1))) := hsum.hasSum.tendsto_sum_nat
  have hmem : (∑' k : ℕ, c k • modeLp (k + 1)) ∈ sineSpan.topologicalClosure := by
    change (∑' k : ℕ, c k • modeLp (k + 1)) ∈ closure (sineSpan : Set CvmL2)
    rw [mem_closure_iff_seq_limit]
    exact ⟨fun N => ∑ k ∈ Finset.range N, c k • modeLp (k + 1), hseq, htend⟩
  exact (Submodule.topologicalClosure_mono sineSpan_le_augmentedSpan) hmem

lemma ambientVec_mem_augmentedSpan {μ : ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun k => c k • modeLp (k + 1)) (hc : ∀ k, c k = ambientCoeff μ k) :
    ambientVec μ ∈ augmentedSpan.topologicalClosure := by
  rw [ambientVec, (show (∑' k : ℕ, ambientCoeff μ k • modeLp (k + 1))
      = ∑' k : ℕ, c k • modeLp (k + 1) from by rw [funext hc])]
  exact Submodule.add_mem augmentedSpan.topologicalClosure
    (tsum_smul_modeLp_mem_augmentedSpan hsum)
    (Submodule.smul_mem augmentedSpan.topologicalClosure _
      ((Submodule.le_topologicalClosure augmentedSpan)
        (Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))))

/-- An element of the closed augmented span orthogonal to `{e_k} ∪ {1}` is zero. -/
lemma eq_zero_of_mem_augmentedSpan_of_inner_eq_zero {w : CvmL2}
    (hw : w ∈ augmentedSpan.topologicalClosure)
    (hmode : ∀ k : ℕ, ⟪modeLp (k + 1), w⟫_ℝ = 0)
    (hone : ⟪(oneLp : CvmL2), w⟫_ℝ = 0) : w = 0 := by
  have hinner : ∀ z ∈ augmentedSpan, ⟪z, w⟫_ℝ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
        rcases hz with hz | hz
        · obtain ⟨k, rfl⟩ := hz
          exact hmode k
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          exact hone
    | zero => simp
    | add x y hx hy ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul a x hx ih => rw [real_inner_smul_left, ih, mul_zero]
  have hcont : Continuous fun z : CvmL2 => ⟪z, w⟫_ℝ := continuous_id.inner continuous_const
  have hcl : IsClosed {z : CvmL2 | ⟪z, w⟫_ℝ = 0} := isClosed_eq hcont continuous_const
  have hww : ⟪w, w⟫_ℝ = 0 :=
    hcl.closure_subset_iff.mpr (fun z hz => hinner z hz) hw
  exact inner_self_eq_zero.mp hww

/-! ### The scalar secular sum is summable -/

lemma summable_crossMoment_sq_div (μ : ℝ) (hμ : μ ∉ closure (Set.range lambda1)) :
    Summable (fun k : ℕ => (crossMoment k) ^ 2 / (μ - lambda1 k)) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_abs_sub_range (ι := ℕ) (a := lambda1) hμ
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / δ) * (crossMoment k) ^ 2) ?_ ?_
  · exact summable_crossMoment_sq.mul_left (1 / δ)
  · intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
    have hsep' : δ ≤ |μ - lambda1 k| := by
      rw [abs_sub_comm]
      exact hsep k
    calc (crossMoment k) ^ 2 / |μ - lambda1 k| ≤ (crossMoment k) ^ 2 / δ :=
          div_le_div_of_nonneg_left (sq_nonneg _) hδ hsep'
      _ = (1 / δ) * (crossMoment k) ^ 2 := by ring

/-! ### The ambient eigenvector -/

/-- **The `L²` ambient eigenvector.** For every `μ ≠ 0` off `closure (range λ)` that solves the
ambient secular equation `1 − Σ_k m_k²/(μ−λ_k) − 1/(4μ) = 0`, the explicit vector
`ambientVec μ = Σ_k (m_{k+1}/(μ−λ_{k+1})) e_{k+1} + (1/(2μ))·1` is nonzero and satisfies
`(T₁ + p⊗p) x = μ • x`. -/
theorem ambientEigenvector (μ : ℝ) (hμ0 : μ ≠ 0)
    (hμ : μ ∉ closure (Set.range lambda1)) (hsec : ambientSecular μ = 0) :
    ∃ x : CvmL2, x ≠ 0 ∧ crossOperator x = μ • x := by
  obtain ⟨hsec_sum, hsumsq, heig, hconst⟩ := ambientBlock_eigenvector μ hμ0 hμ hsec
  -- summability of the shifted coefficients
  have hsum' : Summable (fun k : ℕ => (ambientCoeff μ k) ^ 2) :=
    hsumsq.comp_injective (i := fun k : ℕ => k + 1) (fun a b hab => Nat.succ.inj hab)
  have hsummable : Summable (fun k : ℕ => ambientCoeff μ k • modeLp (k + 1)) :=
    summable_smul_of_summable_sq_orthonormal orthonormal_modeLp_succ hsum'
  -- the scalar secular sum
  have hsum_div : Summable (fun k : ℕ => (crossMoment k) ^ 2 / (μ - lambda1 k)) :=
    summable_crossMoment_sq_div μ hμ
  have hscalar : ∑' k : ℕ, ambientCoeff μ k * crossMoment (k + 1) = 1 - 1 / (4 * μ) := by
    have hcongr : (fun k : ℕ => ambientCoeff μ k * crossMoment (k + 1))
        = fun k => (crossMoment (k + 1)) ^ 2 / (μ - lambda1 (k + 1)) := by
      funext k
      unfold ambientCoeff
      ring
    rw [hcongr]
    -- shift the index
    have hshift : Summable (fun k : ℕ => (crossMoment (k + 1)) ^ 2 / (μ - lambda1 (k + 1))) :=
      hsum_div.comp_injective (i := fun k : ℕ => k + 1) (fun a b hab => Nat.succ.inj hab)
    have h := tsum_eq_zero_add' (f := fun k : ℕ => (crossMoment k) ^ 2 / (μ - lambda1 k)) hshift
    rw [crossMoment_zero] at h
    norm_num at h
    rw [← h]
    linarith
  -- the inner product with `p`
  have hx_eq : ⟪cornerCdfLp, ambientVec μ⟫_ℝ = 1 := by
    rw [inner_cornerCdfLp_ambientVec hsummable (fun _ => rfl), hscalar]
    unfold ambientConst
    field_simp
    ring
  refine ⟨ambientVec μ, ?_, ?_⟩
  · intro hx
    have h := hx_eq
    rw [hx, inner_zero_right] at h
    norm_num at h
  · -- the difference is orthogonal to the dense family
    have hmem : ambientVec μ ∈ augmentedSpan.topologicalClosure :=
      ambientVec_mem_augmentedSpan hsummable (fun _ => rfl)
    have hw : crossOperator (ambientVec μ) - μ • ambientVec μ
        ∈ augmentedSpan.topologicalClosure :=
      Submodule.sub_mem _ (invariant_augmentedSpan hmem) (Submodule.smul_mem _ _ hmem)
    have hmode : ∀ k : ℕ, ⟪modeLp (k + 1), crossOperator (ambientVec μ) - μ • ambientVec μ⟫_ℝ = 0 := by
      intro k
      rw [inner_sub_right, inner_smul_right,
        (crossOperator_inner_symm (modeLp (k + 1)) (ambientVec μ)).symm,
        crossOperator_modeLp (k + 1) (by omega), inner_add_left,
        real_inner_smul_left, real_inner_smul_left,
        inner_modeLp_ambientVec hsummable (fun _ => rfl) k, hx_eq]
      have h := heig (k + 1)
      unfold ambientCoeff
      linarith
    have hone : ⟪(oneLp : CvmL2), crossOperator (ambientVec μ) - μ • ambientVec μ⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right,
        (crossOperator_inner_symm (oneLp) (ambientVec μ)).symm, crossOperator_oneLp,
        real_inner_smul_left, hx_eq,
        inner_oneLp_ambientVec hsummable (fun _ => rfl)]
      unfold ambientConst
      linarith [hconst]
    have hzero := eq_zero_of_mem_augmentedSpan_of_inner_eq_zero hw hmode hone
    exact sub_eq_zero.mp hzero

end SteinGate
