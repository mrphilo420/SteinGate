/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem 4.1, unconditional: exact size control without assuming no-ties

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** `BlockPermutationSizeControl.lean` proves Theorem 4.1's exact size control
`P(pval ≤ a) ≤ a`, but under an `h_no_ties` hypothesis (a.s. distinctness of the
`|G| = q!` orbit values of `blockPermStat`) inherited from `rank_uniform_of_group_
exchangeable`'s exact-rank-uniformity argument, which genuinely needs no-ties for the
rank map to be a bijection onto `{1,…,|G|}`. Theorem 4.1 as stated in the technical note
does not assume this. This file removes the hypothesis via the CLASSICAL randomized
tie-breaking device: introduce an auxiliary iid-like Uniform-flavored family
`U : Equiv.Perm (Fin q) → Ω → ℝ`, independent of `(X,Y)`, and break ties by comparing
`(blockPermStat ⋯ σ, U σ)` LEXICOGRAPHICALLY. The tie-broken statistic is a.s.
tie-free (since `U`'s own pairwise distinctness suffices, regardless of whether the
ORIGINAL statistic ties), so the existing EXACT rank-uniformity machinery applies to it
unconditionally; a one-sided domination inequality then transfers the exact bound to the
original, possibly-tied statistic.

**Why the joint law-invariance derivation needs its own machinery (not just
`blockPermStat_inv_tuple_law_invariant` again).** The tie-broken pair
`(blockPermStat ⋯ σ, U σ)` needs BOTH marginals to be simultaneously translation-
invariant: `Y`'s law under `blockAction` (already available) AND `U`'s own tuple law
under arbitrary reindexing of its index (the natural symmetry for an iid auxiliary
randomization). `prod_law_invariant_of_indep` is the generic glue: if `A ⊥ B` and `T1`
preserves `A`'s law while `T2` preserves `B`'s law, the joint pushforward under
`(T1, T2)` preserves the ORIGINAL joint law of `(A, B)` — combined with the SAME
inverse-reindexing orientation fix used for Theorem 4.1's core case, since the
composition-order mismatch (`blockAction_comp`) affects the `Y`-marginal exactly as
before, regardless of `U`.

**Why the lex measurability stays elementary.** `Equiv.Perm (Fin q) → ℝ ×ₗ ℝ` has no
`MeasurableSpace` instance in mathlib (`Prod.Lex` is a bare type synonym, and mathlib
does not equip it with order-topology/measurability structure). Rather than build one,
every measure-theoretic step here works with PLAIN `Equiv.Perm (Fin q) → ℝ × ℝ`
pushforwards (ordinary product measurable space); `toLex` is applied only INSIDE the
purely-combinatorial `rankOfFn2`/`rankOfElt2` calls from `GenericGroupRankUniformity
.lean`, never as an argument to `Measurable`/`Measure.map`. The lex comparison itself is
unfolded into an ordinary Boolean combination of `ℝ`-comparisons via
`Prod.Lex.toLex_le_toLex` before any measurability argument is made.

**Content.**
1. `prod_law_invariant_of_indep` — the generic "independent parts, independently
   preserved, jointly preserved" gluing lemma.
2. `blockPermStatU_inv_tuple_law_invariant` — joint full-tuple law-invariance of the
   inverse-reindexed pair `(blockPermStat ⋯ σ⁻¹, U σ⁻¹)`.
3. `measurableSet_rankOfFn2_lex_eq`, `measurableSet_rankOfElt2_lex_eq` — concrete
   (non-abstract) measurability of lex-rank level sets.
4. `rankOfFn2_lex_le_rankOfElt` — **the tie-breaking domination inequality**: the exact
   lex-tie-broken rank is always `≤` the plain (possibly-tied) `≥`-count rank.
5. `rank_uniform2_lex` — exact rank uniformity for the lex-tie-broken family, generic in
   the underlying statistic (not hardcoded to `blockPermStat`).
6. `blockPermPValue_size_control_unconditional` — **Theorem 4.1, unconditional**: exact
   size control `P(pval ≤ a) ≤ a` for the RAW `blockPermStat` p-value, with no
   distinctness assumption on `blockPermStat` itself — only natural properties of the
   auxiliary tie-breaker `U`.
-/
import Mathlib
import SteinGate.Spatial.BlockPermutationInvariance
import SteinGate.Spatial.BlockPermutationRankUniformity
import SteinGate.Spatial.GenericGroupRankUniformity

open MeasureTheory ProbabilityTheory SteinGate

namespace SteinGate

/-- **Generic independence-gluing lemma.** If `F ⊥ Gg` and `T1` preserves `F`'s law
while `T2` preserves `Gg`'s law, the joint pushforward under `(T1, T2)` preserves the
ORIGINAL joint law of `(F, Gg)`. The key fact letting two SEPARATELY-invariant
transformations of independent random elements be combined into one JOINTLY-invariant
transformation. -/
theorem prod_law_invariant_of_indep {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P] (F : Ω → A) (Gg : Ω → B)
    (hFmeas : Measurable F) (hGmeas : Measurable Gg) (hindep : IndepFun F Gg P)
    (T1 : A → A) (T2 : B → B) (hT1meas : Measurable T1) (hT2meas : Measurable T2)
    (hT1inv : P.map (T1 ∘ F) = P.map F) (hT2inv : P.map (T2 ∘ Gg) = P.map Gg) :
    P.map (fun ω => (T1 (F ω), T2 (Gg ω))) = P.map (fun ω => (F ω, Gg ω)) := by
  have hindep' : IndepFun (T1 ∘ F) (T2 ∘ Gg) P := hindep.comp hT1meas hT2meas
  show P.map (fun ω => ((T1 ∘ F) ω, (T2 ∘ Gg) ω)) = P.map (fun ω => (F ω, Gg ω))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hT1meas.comp hFmeas).aemeasurable
    (hT2meas.comp hGmeas).aemeasurable).mp hindep', hT1inv, hT2inv,
    ((indepFun_iff_map_prod_eq_prod_map_map hFmeas.aemeasurable hGmeas.aemeasurable).mp hindep).symm]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {q : ℕ}

/-- **Joint (statistic, tie-breaker) full-tuple law invariance.** The inverse-reindexed
pair `(blockPermStat Rbase X Y σ⁻¹, U σ⁻¹)` satisfies LEFT-translation invariance, given
`X ⊥ Y`, `(X,Y) ⊥ U`, `Y`'s law invariant under `blockAction`, and `U`'s tuple law
invariant under ARBITRARY reindexing of its `Equiv.Perm (Fin q)` index (the natural
symmetry for an iid auxiliary randomization). Combines the orientation fix
(`blockPermStat_inv_tuple_law_invariant`'s technique, `BlockPermutationSizeControl
.lean`) with `prod_law_invariant_of_indep` to push BOTH marginal invariances through
simultaneously. -/
theorem blockPermStatU_inv_tuple_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β) (U : Equiv.Perm (Fin q) → Ω → ℝ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω σ => U σ ω) P)
    (hYinv : ∀ π : Equiv.Perm (Fin q), P.map (fun ω => blockAction (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin q)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : Equiv.Perm (Fin q)) :
    P.map (fun ω σ => (blockPermStat Rbase (X ω) (Y ω) σ⁻¹, U σ⁻¹ ω))
      = P.map (fun ω σ => (blockPermStat Rbase (X ω) (Y ω) (τ * σ)⁻¹, U (τ * σ)⁻¹ ω)) := by
  set Utuple : Ω → (Equiv.Perm (Fin q) → ℝ) := fun ω σ => U σ ω with hUtupledef
  have hUtuple_meas : Measurable Utuple := Measurable.of_eval hUmeas
  set Ξ : ((Fin q → α) × (Fin q → β)) × (Equiv.Perm (Fin q) → ℝ) →
      (Equiv.Perm (Fin q) → ℝ × ℝ) :=
    fun z σ => (Rbase z.1.1 (blockAction z.1.2 σ⁻¹), z.2 σ⁻¹) with hΞdef
  have hΞmeas : Measurable Ξ := by
    apply measurable_pi_lambda
    intro σ
    refine Measurable.prodMk ?_ ?_
    · have hrw : (fun z : ((Fin q → α) × (Fin q → β)) × (Equiv.Perm (Fin q) → ℝ) =>
          Rbase z.1.1 (blockAction z.1.2 σ⁻¹))
          = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
            (fun z : ((Fin q → α) × (Fin q → β)) × (Equiv.Perm (Fin q) → ℝ) =>
              (z.1.1, blockAction z.1.2 σ⁻¹)) := rfl
      rw [hrw]
      refine hRbase_meas.comp ((measurable_fst.comp measurable_fst).prodMk ?_)
      exact (Measurable.of_eval (fun j => measurable_pi_apply ((σ⁻¹).symm j))).comp
        (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply (σ⁻¹)).comp measurable_snd
  set T1 : (Fin q → α) × (Fin q → β) → (Fin q → α) × (Fin q → β) :=
    fun p => (p.1, blockAction p.2 τ⁻¹) with hT1def
  set T2 : (Equiv.Perm (Fin q) → ℝ) → (Equiv.Perm (Fin q) → ℝ) :=
    fun u => fun σ => u (σ * τ⁻¹) with hT2def
  have hT1meas : Measurable T1 :=
    measurable_fst.prodMk ((Measurable.of_eval
      (fun j => measurable_pi_apply ((τ⁻¹).symm j))).comp measurable_snd)
  have hT2meas : Measurable T2 :=
    Measurable.of_eval (fun σ => measurable_pi_apply (σ * τ⁻¹))
  have hT1inv : P.map (T1 ∘ (fun ω => (X ω, Y ω))) = P.map (fun ω => (X ω, Y ω)) :=
    blockAction_law_invariant X Y hXmeas hYmeas hindepXY hYinv τ⁻¹
  have hT2inv : P.map (T2 ∘ Utuple) = P.map Utuple := (hUinv (Equiv.mulRight τ⁻¹)).symm
  have hprod := prod_law_invariant_of_indep (fun ω => (X ω, Y ω)) Utuple
    (hXmeas.prodMk hYmeas) hUtuple_meas hindepU T1 T2 hT1meas hT2meas hT1inv hT2inv
  have hpair_meas : Measurable (fun ω => (T1 (X ω, Y ω), T2 (Utuple ω))) :=
    (hT1meas.comp (hXmeas.prodMk hYmeas)).prodMk (hT2meas.comp hUtuple_meas)
  have horig_meas : Measurable (fun ω => ((X ω, Y ω), Utuple ω)) :=
    (hXmeas.prodMk hYmeas).prodMk hUtuple_meas
  have heq1 : Measure.map Ξ (Measure.map (fun ω => (T1 (X ω, Y ω), T2 (Utuple ω))) P)
      = P.map (fun ω σ => (blockPermStat Rbase (X ω) (Y ω) (τ * σ)⁻¹, U (τ * σ)⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas hpair_meas]
    congr 1
  have heq2 : Measure.map Ξ (Measure.map (fun ω => ((X ω, Y ω), Utuple ω)) P)
      = P.map (fun ω σ => (blockPermStat Rbase (X ω) (Y ω) σ⁻¹, U σ⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas horig_meas]
    congr 1
  have hstep := congrArg (Measure.map Ξ) hprod
  rw [heq1, heq2] at hstep
  exact hstep.symm

/-- The event `{t : G → ℝ×ℝ | rankOfFn2 t 1 = k+1}` (lex order) is measurable w.r.t. the
STANDARD product `MeasurableSpace (Equiv.Perm (Fin q) → ℝ × ℝ)` — no Lex-specific
topology/order-measurability instances needed, since the lex comparison unfolds into a
Boolean combination of ordinary `ℝ`-comparisons via `Prod.Lex.toLex_le_toLex`. -/
theorem measurableSet_rankOfFn2_lex_eq (k : ℕ) :
    MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
  have hset_eq : {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} =
      ⋃ (s : Finset (Equiv.Perm (Fin q))) (_ : s.card = k + 1),
        {t : Equiv.Perm (Fin q) → ℝ × ℝ |
          Finset.filter (fun σ => (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2)
            Finset.univ = s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rankOfFn2, ge_iff_le, Prod.Lex.toLex_le_toLex]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, ht⟩; rw [ht]; exact hs
  rw [hset_eq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have hpiece_eq : {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      Finset.filter (fun σ => (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2)
        Finset.univ = s} =
      (⋂ σ ∈ s, {t : Equiv.Perm (Fin q) → ℝ × ℝ |
        (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2}) ∩
      (⋂ σ ∈ sᶜ, {t : Equiv.Perm (Fin q) → ℝ × ℝ |
        ¬ ((t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2)}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro heq
      refine ⟨fun σ hσ => ?_, fun σ hσ hcontra => ?_⟩
      · have : σ ∈ Finset.filter
            (fun σ => (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ :=
          heq ▸ hσ
        simpa using this
      · have : σ ∈ Finset.filter
            (fun σ => (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2) Finset.univ := by
          simpa using hcontra
        rw [heq] at this
        exact hσ this
    · rintro ⟨h1, h2⟩
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hσ => by_contra fun hσs => h2 σ hσs hσ, fun hσs => h1 σ hσs⟩
  have hsingle : ∀ σ : Equiv.Perm (Fin q), MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      (t 1).1 < (t σ).1 ∨ (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2} := by
    intro σ
    have hlt : MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ | (t 1).1 < (t σ).1} :=
      measurableSet_lt
        (measurable_pi_apply 1 : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t 1)).fst
        (measurable_pi_apply σ : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t σ)).fst
    have heqle : MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ |
        (t 1).1 = (t σ).1 ∧ (t 1).2 ≤ (t σ).2} := by
      convert MeasurableSet.inter
        (measurableSet_eq_fun
          (measurable_pi_apply 1 : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t 1)).fst
          (measurable_pi_apply σ : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t σ)).fst)
        (measurableSet_le
          (measurable_pi_apply 1 : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t 1)).snd
          (measurable_pi_apply σ : Measurable (fun t : Equiv.Perm (Fin q) → ℝ × ℝ => t σ)).snd)
        using 1
      ext t; simp
    convert hlt.union heqle using 1
    ext t; simp
  rw [hpiece_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter s.countable_toSet (fun σ _ => hsingle σ)
  · refine MeasurableSet.biInter sᶜ.countable_toSet (fun σ _ => ?_)
    convert (hsingle σ).compl using 1

/-- **The tie-breaking domination inequality.** The lex-order rank (which counts a σ as
"beating" 1 only if it strictly dominates, or ties exactly and wins the tie-break) is
always `≤` the plain `≥`-count rank (which counts every tie in favor of σ). This is the
key pointwise inequality that lets the EXACT lex-rank uniformity conclude a ONE-SIDED
bound for the original, possibly-tied statistic. -/
theorem rankOfFn2_lex_le_rankOfElt {Ω : Type*} (Ψ U : Equiv.Perm (Fin q) → Ω → ℝ) (ω : Ω) :
    rankOfFn2 (fun σ => toLex (Ψ σ ω, U σ ω)) 1 ≤ rankOfElt Ψ 1 ω := by
  unfold rankOfFn2 rankOfElt
  apply Finset.card_le_card
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ge_iff_le,
    Prod.Lex.toLex_le_toLex] at hσ ⊢
  rcases hσ with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- The event `{ω | rankOfElt2 Φ'' π ω = k+1}` is measurable, for the lex-pair family
`Φ'' σ ω := toLex (Ψ σ ω, U σ ω)` built from measurable `Ψ`, `U : Equiv.Perm (Fin q) →
Ω → ℝ`. Mirrors `measurableSet_rankOfElt_eq` (`BlockPermutationRankUniformity.lean`),
specialized to this concrete application (avoiding any abstract Lex-topology
machinery). Generic in `Ψ` (not hardcoded to `blockPermStat`) so it applies uniformly to
both the forward and inverse-reindexed families. -/
theorem measurableSet_rankOfElt2_lex_eq
    {Ω : Type*} [MeasurableSpace Ω] (Ψ U : Equiv.Perm (Fin q) → Ω → ℝ)
    (hΨmeas : ∀ σ, Measurable (Ψ σ)) (hUmeas : ∀ σ, Measurable (U σ))
    (π : Equiv.Perm (Fin q)) (k : ℕ) :
    MeasurableSet {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', U σ ω')) π ω = k + 1} := by
  set Φ'' : Equiv.Perm (Fin q) → Ω → ℝ ×ₗ ℝ := fun σ ω' => toLex (Ψ σ ω', U σ ω') with hΦ''def
  have hS_meas : MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := measurableSet_rankOfFn2_lex_eq k
  have heq : {ω : Ω | rankOfElt2 Φ'' π ω = k + 1} =
      (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) ⁻¹'
        {t : Equiv.Perm (Fin q) → ℝ × ℝ | rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt2_eq_rankOfElt2_translate Φ'' π ω, rankOfElt2_eq_rankOfFn2]
  rw [heq]
  exact (Measurable.of_eval (fun σ => (hΨmeas (π * σ)).prodMk (hUmeas (π * σ)))) hS_meas

/-- **Rank uniformity for the lex-tie-broken statistic.** Mirrors `rank_uniform_of_group_
exchangeable` (`BlockPermutationRankUniformity.lean`) exactly, specialized to
`Φ'' σ ω := (Ψ σ ω, U σ ω)` compared via LEX order. All measure-theoretic steps stay at
the level of PLAIN `ℝ × ℝ` pushforwards (never touching a `MeasurableSpace (ℝ ×ₗ ℝ)`
instance, which mathlib does not provide unconditionally for `Prod.Lex`); `toLex` is
only ever applied inside `rankOfFn2`/`rankOfElt2`'s pure-combinatorics arguments.
Generic in `Ψ` (not hardcoded to `blockPermStat`) so this applies uniformly to both the
forward and inverse-reindexed families. -/
theorem rank_uniform2_lex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ψ U : Equiv.Perm (Fin q) → Ω → ℝ)
    (hΨmeas : ∀ σ, Measurable (Ψ σ)) (hUmeas : ∀ σ, Measurable (U σ))
    (h_exch : ∀ τ : Equiv.Perm (Fin q),
      P.map (fun ω σ => (Ψ σ ω, U σ ω)) = P.map (fun ω σ => (Ψ (τ * σ) ω, U (τ * σ) ω)))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin q))) :
    P {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', U σ ω')) 1 ω = k + 1}
      = ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) := by
  set Φ'' : Equiv.Perm (Fin q) → Ω → ℝ ×ₗ ℝ := fun σ ω' => toLex (Ψ σ ω', U σ ω') with hΦ''def
  set A : Equiv.Perm (Fin q) → Set Ω := fun π => {ω | rankOfElt2 Φ'' π ω = k + 1} with hAdef
  have hS_meas : MeasurableSet {t : Equiv.Perm (Fin q) → ℝ × ℝ |
      rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := measurableSet_rankOfFn2_lex_eq k
  have hAπ_eq : ∀ π : Equiv.Perm (Fin q), A π =
      (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) ⁻¹'
        {t : Equiv.Perm (Fin q) → ℝ × ℝ | rankOfFn2 (fun σ => toLex (t σ)) 1 = k + 1} := by
    intro π
    ext ω
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt2_eq_rankOfElt2_translate Φ'' π ω, rankOfElt2_eq_rankOfFn2]
  have hπσ_meas : ∀ π : Equiv.Perm (Fin q),
      Measurable (fun ω' σ => (Ψ (π * σ) ω', U (π * σ) ω')) := fun π =>
    Measurable.of_eval (fun σ => (hΨmeas (π * σ)).prodMk (hUmeas (π * σ)))
  have hAπ_meas : ∀ π : Equiv.Perm (Fin q), MeasurableSet (A π) := by
    intro π; rw [hAπ_eq π]; exact hπσ_meas π hS_meas
  have hAπ_eq_measure : ∀ π : Equiv.Perm (Fin q), P (A π) = P (A 1) := by
    intro π
    rw [hAπ_eq π, hAπ_eq 1]
    rw [← Measure.map_apply_of_aemeasurable (hπσ_meas π).aemeasurable hS_meas,
      ← Measure.map_apply_of_aemeasurable (hπσ_meas 1).aemeasurable hS_meas, ← h_exch π]
    simp only [one_mul]
  set N : Set Ω := {ω | ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω} with hNdef
  have hN_meas : MeasurableSet N := by
    have hset_eq : N = ⋂ (σ₁ : Equiv.Perm (Fin q)) (σ₂ : Equiv.Perm (Fin q)) (_ : σ₁ ≠ σ₂),
        {ω | U σ₁ ω ≠ U σ₂ ω} := by ext ω; simp [hNdef]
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
    have h1 : P Nᶜ = P (Set.univ : Set Ω) - P N := measure_compl hN_meas (measure_ne_top P N)
    rw [hN_full, measure_univ] at h1
    simpa using h1
  set A' : Equiv.Perm (Fin q) → Set Ω := fun π => A π ∩ N with hA'def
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
  have hΦ''inj_of_N : ∀ ω ∈ N, Function.Injective (fun σ => Φ'' σ ω) := by
    intro ω hωN σ₁ σ₂ hσ
    by_contra hne
    apply hωN σ₁ σ₂ hne
    have := congrArg ofLex hσ
    simp only [hΦ''def, ofLex_toLex] at this
    exact (Prod.ext_iff.mp this).2
  have hdisj' : Pairwise (Function.onFun Disjoint A') := by
    intro π τ hπτ
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hωAπ, hωN⟩ ⟨hωAτ, -⟩
    obtain ⟨π0, -, hπ0_uniq⟩ := exists_unique_rankOfFn2_eq (hΦ''inj_of_N ω hωN) k hk
    have hπ_eq : π = π0 := hπ0_uniq π hωAπ
    have hτ_eq : τ = π0 := hπ0_uniq τ hωAτ
    exact hπτ (hπ_eq.trans hτ_eq.symm)
  have hcover' : (⋃ π : Equiv.Perm (Fin q), A' π) = N := by
    ext ω
    simp only [Set.mem_iUnion, hA'def, Set.mem_inter_iff]
    constructor
    · rintro ⟨π, -, hωN⟩; exact hωN
    · intro hωN
      obtain ⟨π0, hπ0, -⟩ := exists_unique_rankOfFn2_eq (hΦ''inj_of_N ω hωN) k hk
      exact ⟨π0, hπ0, hωN⟩
  have hsum : ∑ π : Equiv.Perm (Fin q), P (A π) = 1 := by
    have hsum' : ∑ π : Equiv.Perm (Fin q), P (A' π) = P N := by
      rw [← hcover', measure_iUnion hdisj' hAπ'_meas, tsum_fintype]
    calc ∑ π : Equiv.Perm (Fin q), P (A π) = ∑ π : Equiv.Perm (Fin q), P (A' π) :=
          Finset.sum_congr rfl (fun π _ => (hAπ'_eq_measure π).symm)
      _ = P N := hsum'
      _ = 1 := hN_full
  have hconst_sum : ∑ π : Equiv.Perm (Fin q), P (A 1) = 1 := by
    rw [← hsum]; exact Finset.sum_congr rfl (fun π _ => (hAπ_eq_measure π).symm)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hconst_sum
  have hGcard_ne_zero : ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hGcard_ne_top : ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ENNReal) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hPA1 : P (A 1) = ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ENNReal)⁻¹ := by
    have h2 := congrArg
      (fun y => ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ENNReal)⁻¹ * y) hconst_sum
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hGcard_ne_zero hGcard_ne_top, one_mul, mul_one] at h2
  have hfinal : ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ))
      = ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
  show P (A 1) = ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ))
  rw [hPA1, ← hfinal]

/-- **Theorem 4.1, unconditional: exact size control WITHOUT assuming no-ties.**
Given a randomized tie-breaker `U` (independent of `(X,Y)`, exchangeable in law under
arbitrary reindexing of its `Equiv.Perm (Fin q)` index, and a.s. pairwise distinct — the
natural properties of an iid auxiliary Uniform(0,1) family), the raw p-value
`groupPermPValue (blockPermStat Rbase X Y)` controls Type I error EXACTLY as in
Theorem 4.1's statement, with NO assumption that `blockPermStat`'s own values are a.s.
distinct. Proved by applying `rank_uniform2_lex`'s exact uniformity to the lex-order
tie-broken statistic, then transferring via `rankOfFn2_lex_le_rankOfElt`'s pointwise
domination (the possibly-tied `≥`-count is always at least the tie-broken lex-count, so
its p-value is at least as large, and the exact tie-broken bound still controls it). -/
theorem blockPermPValue_size_control_unconditional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β) (U : Equiv.Perm (Fin q) → Ω → ℝ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω σ => U σ ω) P)
    (hYinv : ∀ π : Equiv.Perm (Fin q), P.map (fun ω => blockAction (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin q)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (a : ℝ) (hapos : 0 < a) (halt1 : a < 1) :
    P {ω | groupPermPValue (fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ) ω ≤ a}
      ≤ ENNReal.ofReal a := by
  set Φ : Equiv.Perm (Fin q) → Ω → ℝ := fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ with hΦdef
  set Ψ : Equiv.Perm (Fin q) → Ω → ℝ := fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ⁻¹ with hΨdef
  set ΨU : Equiv.Perm (Fin q) → Ω → ℝ := fun σ ω => U σ⁻¹ ω with hΨUdef
  -- Step 1: exact rank uniformity for the inverse-reindexed lex family.
  have hΨmeas : ∀ σ, Measurable (Ψ σ) := by
    intro σ
    have hrewrite : Ψ σ = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (blockAction p.2 σ⁻¹))
        ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hrewrite]
    refine Measurable.comp ?_ (hXmeas.prodMk hYmeas)
    have hrw2 : (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (blockAction p.2 σ⁻¹))
        = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
          (fun p : (Fin q → α) × (Fin q → β) => (p.1, blockAction p.2 σ⁻¹)) := rfl
    rw [hrw2]
    refine hRbase_meas.comp (Measurable.prodMk measurable_fst ?_)
    exact (Measurable.of_eval (fun j => measurable_pi_apply ((σ⁻¹).symm j))).comp measurable_snd
  have hΨUmeas : ∀ σ, Measurable (ΨU σ) := fun σ => hUmeas σ⁻¹
  have h_exch_Ψ : ∀ τ : Equiv.Perm (Fin q),
      P.map (fun ω σ => (Ψ σ ω, ΨU σ ω)) = P.map (fun ω σ => (Ψ (τ * σ) ω, ΨU (τ * σ) ω)) := by
    intro τ
    have := blockPermStatU_inv_tuple_law_invariant Rbase hRbase_meas X Y U hXmeas hYmeas hUmeas
      hindepXY hindepU hYinv hUinv τ
    simpa [hΨdef, hΨUdef, blockPermStat] using this
  have hU_no_ties_inv : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ → ΨU σ₁ ω ≠ ΨU σ₂ ω := by
    filter_upwards [hU_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have hrank_uniform_lex : ∀ k, k < Fintype.card (Equiv.Perm (Fin q)) →
      P {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = k + 1}
        = ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) :=
    rank_uniform2_lex Ψ ΨU hΨmeas hΨUmeas h_exch_Ψ hU_no_ties_inv
  -- Step 2: assemble the exact lex-p-value size control from Step 1.
  have hrank_mem_Icc : ∀ ω, rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω ∈
      Finset.Icc 1 (Fintype.card (Equiv.Perm (Fin q))) := by
    intro ω
    rw [rankOfElt2_eq_rankOfFn2]
    exact rankOfFn2_mem_Icc _ _
  set m := ⌊a * (Fintype.card (Equiv.Perm (Fin q)) : ℝ)⌋₊ with hm
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin q)) := Fintype.card_pos
  have hcard_pos' : (0:ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by exact_mod_cast hcard_pos
  have hlt : a * (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
      < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
    calc a * (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
        < 1 * (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := mul_lt_mul_of_pos_right halt1 hcard_pos'
      _ = (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := one_mul _
  have hm_lt_card : m < Fintype.card (Equiv.Perm (Fin q)) := by
    rw [hm, Nat.floor_lt (by positivity)]; exact_mod_cast hlt
  have hset_eq_lex : {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
        / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≤ a} =
      ⋃ j ∈ Finset.Icc 1 m, {ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro hle
      refine ⟨rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω, ⟨?_, ?_⟩, rfl⟩
      · exact (Finset.mem_Icc.mp (hrank_mem_Icc ω)).1
      · rw [hm, Nat.le_floor_iff (by positivity)]
        have hthis := (div_le_iff₀ hcard_pos').mp hle
        linarith [hthis, mul_comm (Fintype.card (Equiv.Perm (Fin q)) : ℝ) a]
    · rintro ⟨j, ⟨hj1, hjm⟩, hj⟩
      rw [hj, div_le_iff₀ hcard_pos']
      have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hmle : (m:ℝ) ≤ a * (Fintype.card (Equiv.Perm (Fin q)):ℝ) := by
        rw [hm]; exact Nat.floor_le (by positivity)
      exact hjle.trans hmle
  have hpairwise : Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ)
      (fun j => {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j}) := by
    intro j _ j' _ hjj'
    exact Set.disjoint_left.mpr (fun ω h h' => hjj' (h.symm.trans h'))
  have hmeas_lex : ∀ j ∈ Finset.Icc 1 m,
      MeasurableSet {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j} := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]
    exact measurableSet_rankOfElt2_lex_eq Ψ ΨU hΨmeas hΨUmeas 1 j'
  have hprob_lex : ∀ j ∈ Finset.Icc 1 m,
      P {ω : Ω | rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω = j}
        = ENNReal.ofReal (1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]; exact hrank_uniform_lex j' (by omega)
  have hlex_size_control :
      P {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≤ a} ≤ ENNReal.ofReal a := by
    rw [hset_eq_lex, measure_biUnion_finset hpairwise hmeas_lex,
      Finset.sum_congr rfl hprob_lex, Finset.sum_const, Nat.card_Icc]
    have hmsub : m + 1 - 1 = m := by omega
    rw [hmsub, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, div_le_iff₀ hcard_pos']
    calc (m:ℝ) ≤ a * (Fintype.card (Equiv.Perm (Fin q)):ℝ) := by
          rw [hm]; exact Nat.floor_le (by positivity)
      _ = a * (Fintype.card (Equiv.Perm (Fin q)):ℝ) := rfl
  -- Step 3: transfer to the natural (forward, non-tie-broken) statistic via domination.
  have hdomination : ∀ ω, rankOfFn2 (fun σ => toLex (Ψ σ ω, ΨU σ ω)) 1 ≤ rankOfElt Ψ 1 ω :=
    fun ω => rankOfFn2_lex_le_rankOfElt Ψ ΨU ω
  have hΦ_eq_Ψ_rank : ∀ ω, rankOfElt Φ 1 ω = rankOfElt Ψ 1 ω :=
    fun ω => (rankOfElt_inv_reindex Φ ω).symm
  have hsub : {ω : Ω | groupPermPValue Φ ω ≤ a} ⊆
      {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≤ a} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [rankOfElt2_eq_rankOfFn2]
    calc (rankOfFn2 (fun σ => toLex (Ψ σ ω, ΨU σ ω)) 1 : ℝ)
          / (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
        ≤ (rankOfElt Ψ 1 ω : ℝ) / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
          gcongr
          exact_mod_cast hdomination ω
      _ = (rankOfElt Φ 1 ω : ℝ) / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
          rw [hΦ_eq_Ψ_rank]
      _ = groupPermPValue Φ ω := rfl
      _ ≤ a := hω
  calc P {ω : Ω | groupPermPValue Φ ω ≤ a}
      ≤ P {ω : Ω | (rankOfElt2 (fun σ ω' => toLex (Ψ σ ω', ΨU σ ω')) 1 ω : ℝ)
          / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≤ a} := measure_mono hsub
    _ ≤ ENNReal.ofReal a := hlex_size_control

end SteinGate
