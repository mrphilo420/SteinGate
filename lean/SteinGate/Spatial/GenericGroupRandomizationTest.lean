/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Generic tie-robust finite-group randomization test

**Purpose.** `Spatial/BlockPermutationTieRobust.lean` proves exact size control for the
raw-block permutation test without a no-ties hypothesis, but its measure-theoretic rank
uniformity is hardcoded to `Equiv.Perm (Fin q)`. Every CvM test family (two-sample,
`k`-sample, change-point, stationarity, conditional independence, surface cover) needs the
same theorem for a different finite group and action. This file extracts the argument,
generic over an arbitrary finite group `G`.

The pure order combinatorics already live in `Spatial/GenericGroupRankUniformity.lean`
(`rankOfElt2`, `rankOfFn2`, `rankOfElt2_eq_rankOfElt2_translate`,
`exists_unique_rankOfFn2_eq`). What is added here:

1. `measurableSet_rankOfFn2_lex_eq_generic` — the lex-rank level set in the standard product
   measurable structure (no `MeasurableSpace (ℝ ×ₗ ℝ)` instance is ever needed).
2. `rank_uniform2_lex_generic` — exact rank uniformity of the lexicographic tie-broken orbit,
   generic over `G`.
3. `groupPermPValue_size_control_unconditional` — **the headline**: the ordinary
   `groupPermPValue` of a possibly-tied statistic family controls Type I error exactly,
   with no distinctness assumption on the statistic, given an auxiliary tie-breaker `U`
   that is independent of the data, law-invariant under reindexing, and a.s. distinct.

## Why the tie-breaker is not a modelling assumption

`U` is an auxiliary randomization supplied by the analyst (e.g. iid `Uniform(0,1)` draws
indexed by `G`), not part of the data. Its existence is constructive: take any iid
continuous family independent of the data. The theorem therefore certifies the raw
p-value of the statistic, not a modified one.

## Roadmap

- ✔ `measurableSet_rankOfFn2_lex_eq_generic`
- ✔ `rank_uniform2_lex_generic`
- ✔ `groupPermPValue_size_control_unconditional`
- ⏳ concrete instantiations live in the per-family modules
-/

import Mathlib
import SteinGate.Spatial.BlockPermutationRankUniformity
import SteinGate.Spatial.GenericGroupRankUniformity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The lex-rank level set `{t : G → ℝ × ℝ | rankOfFn2 (fun σ => toLex (t σ)) 1 = k+1}`
is measurable for the standard product measurable structure. The lex comparison is
unfolded into Boolean combinations of ordinary `ℝ`-comparisons via
`Prod.Lex.toLex_le_toLex`, so no Lex-specific measurability instance is required. -/
theorem measurableSet_rankOfFn2_lex_eq_generic (k : ℕ) :
    MeasurableSet {t : G → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
  have hset_eq : {t : G → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} =
      ⋃ (s : Finset G) (_ : s.card = k + 1),
        {t : G → ℝ × ℝ |
          Finset.filter (fun σ => (t 1).1 < (t σ).1 ∨
            (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ = s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rankOfFn2, ge_iff_le,
      Prod.Lex.toLex_le_toLex]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, ht⟩; rw [ht]; exact hs
  rw [hset_eq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have hpiece_eq : {t : G → ℝ × ℝ |
      Finset.filter (fun σ => (t 1).1 < (t σ).1 ∨
        (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ = s} =
      (⋂ σ ∈ s, {t : G → ℝ × ℝ |
        (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2}) ∩
      (⋂ σ ∈ sᶜ, {t : G → ℝ × ℝ |
        ¬ ((t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2)}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro heq
      refine ⟨fun σ hσ => ?_, fun σ hσ hcontra => ?_⟩
      · have : σ ∈ Finset.filter
            (fun σ => (t 1).1 < (t σ).1 ∨
              (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ :=
          heq ▸ hσ
        simpa using this
      · have : σ ∈ Finset.filter
            (fun σ => (t 1).1 < (t σ).1 ∨
              (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ := by
          simpa using hcontra
        rw [heq] at this
        exact hσ this
    · rintro ⟨h1, h2⟩
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hσ => by_contra fun hσs => h2 σ hσs hσ, fun hσs => h1 σ hσs⟩
  have hsingle : ∀ σ : G, MeasurableSet {t : G → ℝ × ℝ |
      (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2} := by
    intro σ
    have hlt : MeasurableSet {t : G → ℝ × ℝ | (t 1).1 < (t σ).1} :=
      measurableSet_lt
        (measurable_pi_apply 1 : Measurable (fun t : G → ℝ × ℝ => t 1)).fst
        (measurable_pi_apply σ : Measurable (fun t : G → ℝ × ℝ => t σ)).fst
    have heqle : MeasurableSet {t : G → ℝ × ℝ |
        (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2} := by
      convert MeasurableSet.inter
        (measurableSet_eq_fun
          (measurable_pi_apply 1 : Measurable (fun t : G → ℝ × ℝ => t 1)).fst
          (measurable_pi_apply σ : Measurable (fun t : G → ℝ × ℝ => t σ)).fst)
        (measurableSet_le
          (measurable_pi_apply 1 : Measurable (fun t : G → ℝ × ℝ => t 1)).snd
          (measurable_pi_apply σ : Measurable (fun t : G → ℝ × ℝ => t σ)).snd)
        using 1
      ext t; simp
    convert hlt.union heqle using 1
    ext t; simp
  rw [hpiece_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter s.countable_toSet (fun σ _ => hsingle σ)
  · refine MeasurableSet.biInter sᶜ.countable_toSet (fun σ _ => ?_)
    convert (hsingle σ).compl using 1

/-- The event `{ω | rankOfElt2 (fun σ => toLex (Ψ σ ω, U σ ω)) 1 ω = k+1}` is measurable
when the two components are measurable families. -/
theorem measurableSet_rankOfElt2_lex_eq_generic (Ψ U : G → Ω → ℝ)
    (hΨmeas : ∀ σ, Measurable (Ψ σ)) (hUmeas : ∀ σ, Measurable (U σ))
    (π : G) (k : ℕ) :
    MeasurableSet {ω : Ω |
      rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', U σ ω')) π ω = k + 1} := by
  set Φ'' : G → Ω → ℝ ×ₗ ℝ := fun σ ω' => toLex (Ψ σ ω', U σ ω') with hΦ''def
  have hS_meas : MeasurableSet {t : G → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} :=
    measurableSet_rankOfFn2_lex_eq_generic k
  have heq : {ω : Ω | rankOfElt2 Φ'' π ω = k + 1} =
      (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) ⁻¹'
        {t : G → ℝ × ℝ | rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt2_eq_rankOfElt2_translate Φ'' π ω, rankOfElt2_eq_rankOfFn2]
  rw [heq]
  exact (Measurable.of_eval (fun σ => (hΨmeas (π * σ)).prodMk (hUmeas (π * σ)))) hS_meas

/-- **Rank uniformity for the lex-tie-broken statistic, generic group.** Mirrors
`rank_uniform_of_group_exchangeable`, but on the lexicographic pair `(Ψ σ, U σ)` and
requiring distinctness only of the auxiliary `U` family. -/
theorem rank_uniform2_lex_generic {P : Measure Ω} [IsProbabilityMeasure P]
    (Ψ U : G → Ω → ℝ)
    (hΨmeas : ∀ σ, Measurable (Ψ σ)) (hUmeas : ∀ σ, Measurable (U σ))
    (h_exch : ∀ τ : G,
      P.map (fun ω σ => (Ψ σ ω, U σ ω)) = P.map (fun ω σ => (Ψ (τ * σ) ω, U (τ * σ) ω)))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (k : ℕ) (hk : k < Fintype.card G) :
    P {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', U σ ω')) 1 ω = k + 1}
      = ENNReal.ofReal (1 / (Fintype.card G : ℝ)) := by
  set Φ'' : G → Ω → ℝ ×ₗ ℝ := fun σ ω' => toLex (Ψ σ ω', U σ ω') with hΦ''def
  set A : G → Set Ω := fun π => {ω | rankOfElt2 Φ'' π ω = k + 1} with hAdef
  have hS_meas : MeasurableSet {t : G → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := measurableSet_rankOfFn2_lex_eq_generic k
  have hAπ_eq : ∀ π : G, A π =
      (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) ⁻¹'
        {t : G → ℝ × ℝ | rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
    intro π
    ext ω
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt2_eq_rankOfElt2_translate Φ'' π ω, rankOfElt2_eq_rankOfFn2]
  have hπσ_meas : ∀ π : G,
      Measurable (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) := fun π =>
    Measurable.of_eval (fun σ => (hΨmeas (π * σ)).prodMk (hUmeas (π * σ)))
  have hAπ_meas : ∀ π : G, MeasurableSet (A π) := by
    intro π
    rw [hAπ_eq π]
    exact (hπσ_meas π) hS_meas
  have hAπ_eq_measure : ∀ π : G, P (A π) = P (A 1) := by
    intro π
    rw [hAπ_eq π, hAπ_eq 1]
    rw [← Measure.map_apply_of_aemeasurable (hπσ_meas π).aemeasurable hS_meas,
      ← Measure.map_apply_of_aemeasurable (hπσ_meas 1).aemeasurable hS_meas, ← h_exch π]
    simp only [one_mul]
  set N : Set Ω := {ω | ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω} with hNdef
  have hN_meas : MeasurableSet N := by
    have hset_eq : N = ⋂ (σ₁ : G) (σ₂ : G) (_ : σ₁ ≠ σ₂),
        {ω | U σ₁ ω ≠ U σ₂ ω} := by
      ext ω; simp [hNdef]
    rw [hset_eq]
    refine MeasurableSet.iInter fun σ₁ => MeasurableSet.iInter fun σ₂ =>
      MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (hUmeas σ₁) (hUmeas σ₂)).compl
  have hN_full : P N = 1 := by
    have : N =ᵐ[P] (Set.univ : Set Ω) := by
      filter_upwards [hU_no_ties] with ω hω
      exact ⟨fun _ => trivial, fun _ => hω⟩
    rw [← measure_univ (μ := P), measure_congr this]
  have hNc_null : P Nᶜ = 0 := by
    have h1 : P Nᶜ = P (Set.univ : Set Ω) - P N :=
      measure_compl hN_meas (measure_ne_top P N)
    rw [hN_full, measure_univ] at h1
    simpa using h1
  set A' : G → Set Ω := fun π => A π ∩ N with hA'def
  have hAπ'_meas : ∀ π, MeasurableSet (A' π) := fun π => (hAπ_meas π).inter hN_meas
  have hAπ'_eq_measure : ∀ π, P (A' π) = P (A π) := by
    intro π
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hsub : A π ⊆ A' π ∪ Nᶜ := by
      intro ω hω
      by_cases hNω : ω ∈ N
      · exact Or.inl ⟨hω, hNω⟩
      · exact Or.inr hNω
    calc P (A π) ≤ P (A' π ∪ Nᶜ) := measure_mono hsub
      _ ≤ P (A' π) + P Nᶜ := measure_union_le _ _
      _ = P (A' π) := by rw [hNc_null, add_zero]
  have hdisj' : Pairwise (Function.onFun Disjoint A') := by
    intro π τ hπτ
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hωAπ, hωN⟩ ⟨hωAτ, -⟩
    have hinj : Function.Injective (fun σ => U σ ω) := by
      intro σ₁ σ₂ hσ
      by_contra hne
      exact hωN σ₁ σ₂ hne hσ
    have hUinj : Function.Injective
        (fun σ => toLex (Ψ σ ω, U σ ω)) := by
      intro σ₁ σ₂ hσ
      have h2 : U σ₁ ω = U σ₂ ω := by
        have := congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).2) hσ
        simpa using this
      exact hinj h2
    obtain ⟨π0, -, hπ0_uniq⟩ := exists_unique_rankOfFn2_eq hUinj k hk
    have hπ_eq : π = π0 := hπ0_uniq π hωAπ
    have hτ_eq : τ = π0 := hπ0_uniq τ hωAτ
    exact hπτ (hπ_eq.trans hτ_eq.symm)
  have hcover' : (⋃ π : G, A' π) = N := by
    ext ω
    simp only [Set.mem_iUnion, hA'def, Set.mem_inter_iff]
    constructor
    · rintro ⟨π, -, hωN⟩; exact hωN
    · intro hωN
      have hinj : Function.Injective (fun σ => U σ ω) := by
        intro σ₁ σ₂ hσ
        by_contra hne
        exact hωN σ₁ σ₂ hne hσ
      have hUinj : Function.Injective
          (fun σ => toLex (Ψ σ ω, U σ ω)) := by
        intro σ₁ σ₂ hσ
        have h2 : U σ₁ ω = U σ₂ ω := by
          have := congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).2) hσ
          simpa using this
        exact hinj h2
      obtain ⟨π0, hπ0, -⟩ := exists_unique_rankOfFn2_eq hUinj k hk
      exact ⟨π0, hπ0, hωN⟩
  have hsum : ∑ π : G, P (A π) = 1 := by
    have hsum' : ∑ π : G, P (A' π) = P N := by
      rw [← hcover', measure_iUnion hdisj' hAπ'_meas, tsum_fintype]
    calc ∑ π : G, P (A π) = ∑ π : G, P (A' π) :=
          Finset.sum_congr rfl (fun π _ => (hAπ'_eq_measure π).symm)
      _ = P N := hsum'
      _ = 1 := hN_full
  have hconst_sum : ∑ π : G, P (A 1) = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl (fun π _ => (hAπ_eq_measure π).symm)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hconst_sum
  have hG_ne_zero : ((Fintype.card G : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG_ne_top : ((Fintype.card G : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hPA1 : P (A 1) = ((Fintype.card G : ℕ) : ENNReal)⁻¹ := by
    have h2 := congrArg (fun y => ((Fintype.card G : ℕ) : ENNReal)⁻¹ * y) hconst_sum
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hG_ne_zero hG_ne_top, one_mul, mul_one] at h2
  have hfinal : ENNReal.ofReal (1 / (Fintype.card G : ℝ)) =
      ((Fintype.card G : ℕ) : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
  show P (A 1) = ENNReal.ofReal (1 / (Fintype.card G : ℝ))
  rw [hPA1, ← hfinal]

/-- **The tie-breaking domination inequality, generic group.** The lex-order rank is at
most the plain `≥`-count rank. -/
theorem rankOfFn2_lex_le_rankOfElt_generic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} (Ψ U : G → Ω → ℝ) (ω : Ω) :
    rankOfFn2 (fun σ => toLex (Ψ σ ω, U σ ω)) 1 ≤ rankOfElt Ψ 1 ω := by
  unfold rankOfFn2 rankOfElt
  apply Finset.card_le_card
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ge_iff_le,
    Prod.Lex.toLex_le_toLex] at hσ ⊢
  rcases hσ with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- **Generic tie-robust group randomisation test.** Given a statistic family
`Φ : G → Ω → ℝ` whose joint law with an auxiliary tie-breaker `U` is invariant under left
translation of the `G`-index, and an a.s. distinct `U`, the raw orbit p-value
`groupPermPValue Φ` controls Type I error at level `α` exactly:
`P {p ≤ α} ≤ α`. No distinctness hypothesis on `Φ` itself. -/
theorem groupPermPValue_size_control_unconditional {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ U : G → Ω → ℝ)
    (hΦmeas : ∀ σ, Measurable (Φ σ)) (hUmeas : ∀ σ, Measurable (U σ))
    (h_exch_inv : ∀ τ : G,
      P.map (fun ω σ => (Φ σ⁻¹ ω, U σ⁻¹ ω))
        = P.map (fun ω σ => (Φ (τ * σ)⁻¹ ω, U (τ * σ)⁻¹ ω)))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue Φ ω ≤ α} ≤ ENNReal.ofReal α := by
  set Ψ : G → Ω → ℝ := fun σ => Φ σ⁻¹ with hΨdef
  set ΨU : G → Ω → ℝ := fun σ => U σ⁻¹ with hΨUdef
  have hΨmeas : ∀ σ, Measurable (Ψ σ) := fun σ => hΦmeas σ⁻¹
  have hΨUmeas : ∀ σ, Measurable (ΨU σ) := fun σ => hUmeas σ⁻¹
  have h_exch_Ψ : ∀ τ : G,
      P.map (fun ω σ => (Ψ σ ω, ΨU σ ω))
        = P.map (fun ω σ => (Ψ (τ * σ) ω, ΨU (τ * σ) ω)) := by
    intro τ
    simpa [hΨdef, hΨUdef] using h_exch_inv τ
  have hU_no_ties_inv : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → ΨU σ₁ ω ≠ ΨU σ₂ ω := by
    filter_upwards [hU_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have hrank_uniform_lex : ∀ k, k < Fintype.card G →
      P {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = k + 1}
        = ENNReal.ofReal (1 / (Fintype.card G : ℝ)) :=
    rank_uniform2_lex_generic Ψ ΨU hΨmeas hΨUmeas h_exch_Ψ hU_no_ties_inv
  have hrank_mem_Icc : ∀ ω, rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω ∈
      Finset.Icc 1 (Fintype.card G) := by
    intro ω
    rw [rankOfElt2_eq_rankOfFn2]
    exact rankOfFn2_mem_Icc _ _
  set m := ⌊α * (Fintype.card G : ℝ)⌋₊ with hm
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hcard_pos' : (0:ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hcard_pos
  have hlt : α * (Fintype.card G : ℝ) < (Fintype.card G : ℝ) := by
    calc α * (Fintype.card G : ℝ) < 1 * (Fintype.card G : ℝ) :=
          mul_lt_mul_of_pos_right hαlt1 hcard_pos'
      _ = (Fintype.card G : ℝ) := one_mul _
  have hm_lt_card : m < Fintype.card G := by
    rw [hm, Nat.floor_lt (by positivity)]; exact_mod_cast hlt
  have hset_eq_lex : {ω : Ω |
      (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
        / (Fintype.card G : ℝ) ≤ α} =
      ⋃ j ∈ Finset.Icc 1 m,
        {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro hle
      refine ⟨rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω, ⟨?_, ?_⟩, rfl⟩
      · exact (Finset.mem_Icc.mp (hrank_mem_Icc ω)).1
      · rw [hm, Nat.le_floor_iff (by positivity)]
        have hthis := (div_le_iff₀ hcard_pos').mp hle
        linarith [hthis, mul_comm (Fintype.card G : ℝ) α]
    · rintro ⟨j, ⟨hj1, hjm⟩, hj⟩
      rw [hj, div_le_iff₀ hcard_pos']
      have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hmle : (m:ℝ) ≤ α * (Fintype.card G : ℝ) := by
        rw [hm]; exact Nat.floor_le (by positivity)
      exact hjle.trans hmle
  have hpairwise : Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ)
      (fun j => {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j}) := by
    intro j _ j' _ hjj'
    exact Set.disjoint_left.mpr (fun ω h h' => hjj' (h.symm.trans h'))
  have hmeas_lex : ∀ j ∈ Finset.Icc 1 m,
      MeasurableSet {ω : Ω |
        rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j} := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]
    exact measurableSet_rankOfElt2_lex_eq_generic Ψ ΨU hΨmeas hΨUmeas 1 j'
  have hprob_lex : ∀ j ∈ Finset.Icc 1 m,
      P {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j}
        = ENNReal.ofReal (1 / (Fintype.card G : ℝ)) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]; exact hrank_uniform_lex j' (by omega)
  have hlex_size_control :
      P {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card G : ℝ) ≤ α} ≤ ENNReal.ofReal α := by
    rw [hset_eq_lex, measure_biUnion_finset hpairwise hmeas_lex,
      Finset.sum_congr rfl hprob_lex, Finset.sum_const, Nat.card_Icc]
    have hmsub : m + 1 - 1 = m := by omega
    rw [hmsub, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, div_le_iff₀ hcard_pos']
    calc (m:ℝ) ≤ α * (Fintype.card G : ℝ) := by
          rw [hm]; exact Nat.floor_le (by positivity)
      _ = α * (Fintype.card G : ℝ) := rfl
  have hdomination : ∀ ω, rankOfFn2 (fun σ => toLex (Ψ σ ω, ΨU σ ω)) 1 ≤ rankOfElt Ψ 1 ω :=
    fun ω => rankOfFn2_lex_le_rankOfElt_generic Ψ ΨU ω
  have hΦ_eq_Ψ_rank : ∀ ω, rankOfElt Φ 1 ω = rankOfElt Ψ 1 ω :=
    fun ω => (rankOfElt_inv_reindex Φ ω).symm
  have hsub : {ω : Ω | groupPermPValue Φ ω ≤ α} ⊆
      {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card G : ℝ) ≤ α} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [rankOfElt2_eq_rankOfFn2]
    calc (rankOfFn2 (fun σ => toLex (Ψ σ ω, ΨU σ ω)) 1 : ℝ)
          / (Fintype.card G : ℝ)
        ≤ (rankOfElt Ψ 1 ω : ℝ) / (Fintype.card G : ℝ) := by
          gcongr
          exact_mod_cast hdomination ω
      _ = (rankOfElt Φ 1 ω : ℝ) / (Fintype.card G : ℝ) := by
          rw [hΦ_eq_Ψ_rank]
      _ = groupPermPValue Φ ω := rfl
      _ ≤ α := hω
  calc P {ω : Ω | groupPermPValue Φ ω ≤ α}
      ≤ P {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card G : ℝ) ≤ α} := measure_mono hsub
    _ ≤ ENNReal.ofReal α := hlex_size_control

end SteinGate
