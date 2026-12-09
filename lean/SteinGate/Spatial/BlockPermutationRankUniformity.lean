/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Group-indexed rank uniformity (day-block calibration, Thm 4.1's second half)

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Completes the abstract combinatorial core of Theorem 4.1 (exact full-block
permutation randomization) begun in `BlockPermutationInvariance.lean`. That file supplies
`blockAction_law_invariant`: translation-invariance of the joint law of `(X, g_τ Y)` under
any `τ : Equiv.Perm (Fin q)`. This file supplies the companion combinatorial fact needed
to turn that law-invariance into an exact p-value: **the rank of the identity element's
statistic value among the full `|G|`-element orbit is uniform on `{1, …, |G|}`**.

**Why not reuse `ToroidalShiftBootstrap.rank_uniform_of_exchangeable_continuous`
directly?** That theorem is built around `Fin (B+1)`-indexed tuples and needs invariance
under the *transposition* `Equiv.swap 0 i` for each `i`. Here the natural symmetry is
LEFT-TRANSLATION of the block-permutation group `G := Equiv.Perm (Fin q)` by an
arbitrary `τ : G` — a different symmetry once `|G| = q! > 2`, since left-translation by a
fixed nontrivial element decomposes (via Cayley's theorem) into cycles of length equal to
the element's order, not a single transposition. So the rank-uniformity argument is
rebuilt here directly indexed by the abstract group `G`, mirroring
`ToroidalShiftBootstrap.lean`'s `rankAtIdx` / `rank_uniform_of_exchangeable_continuous`
proof architecture step-for-step (injectivity ⟹ bijective rank map ⟹ a.e.-partition ⟹
sum over the group), with the transposition-indexed reindexing lemma
(`rankAtIdx_eq_rankAtIdx_zero_comp_swap`) replaced by the group-translation identity
`rankOfElt_eq_rankOfElt_translate` proved directly from `Finset.card_bij` on the
bijection `σ ↦ π⁻¹ * σ`.

**Content.**
1. `rankOfElt Φ π ω` / `rankOfFn f π` — the rank of position `π`'s value among the whole
   `G`-orbit, for a statistic family `Φ : G → Ω → ℝ` resp. a bare tuple `f : G → ℝ`.
2. `rankOfElt_eq_rankOfElt_translate` — the key bijective identity: the rank of `π` in the
   original tuple equals the rank of `1` in the `π`-left-translated tuple.
3. `rankOfFn_lt_of_lt`, `rankOfFn_injective_of_injective`, `rankOfFn_mem_Icc`,
   `exists_unique_rankOfFn_eq` — order-statistics scaffolding ported from
   `ToroidalShiftBootstrap`'s `rankAtIdx_lt_of_lt` / `rankAtIdx_injective_of_injective` /
   `rankAtIdx_mem_Icc` / `exists_unique_rankAtIdx_eq`, reindexed by the abstract group `G`.
4. `rank_uniform_of_group_exchangeable` — the main theorem: given translation-invariance
   of `Φ`'s joint law (`h_exch`) and a.s. no ties (`h_no_ties`), the rank of `Φ 1` is
   uniform on `{1, …, |G|}`.
5. `rankOfElt_inv_reindex` — the combinatorial half of the orientation fix used to
   actually DISCHARGE `h_exch` for `blockPermStat` on the non-abelian
   `G := Equiv.Perm (Fin q)` (see `BlockPermutationSizeControl.lean`): reindexing the
   orbit `{Φ σ}_{σ:G}` by group inversion, `σ ↦ σ⁻¹`, doesn't change the rank of the
   identity element, since `σ ↦ σ⁻¹` is a bijection of `G` and `1⁻¹ = 1`. This lets the
   translation-invariance of the INVERSE-reindexed family `Ψ σ := Φ σ⁻¹` (which holds by
   the pure group identity `(τσ)⁻¹ = σ⁻¹τ⁻¹`, no commutativity needed) stand in for
   `Φ`'s own rank statistic without changing the p-value.
-/
import Mathlib
import SteinGate.Spatial.ToroidalShiftBootstrap

open MeasureTheory SteinGate

namespace SteinGate

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rank of `Φ π ω` among the whole orbit `{Φ σ ω}_{σ:G}` (number of `σ` whose value
is `≥`, including `π` itself). -/
noncomputable def rankOfElt (Φ : G → Ω → ℝ) (π : G) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun σ : G => Φ σ ω ≥ Φ π ω)).card

omit [DecidableEq G] [MeasurableSpace Ω] in
/-- **The key combinatorial identity.** The rank of position `π` in the original tuple
equals the rank of position `1` (identity) in the `π`-left-translated tuple. This is the
bridge that lets group-translation invariance (rather than a transposition-based
hypothesis) drive the rank-uniformity argument. -/
theorem rankOfElt_eq_rankOfElt_translate (Φ : G → Ω → ℝ) (π : G) (ω : Ω) :
    rankOfElt Φ π ω = rankOfElt (fun σ => Φ (π * σ)) 1 ω := by
  unfold rankOfElt
  simp only [mul_one]
  apply Finset.card_bij (fun σ _ => π⁻¹ * σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [mul_inv_cancel_left]
  · intro σ1 h1 σ2 h2 heq
    have := congrArg (π * ·) heq
    simpa using this
  · intro τ hτ
    exact ⟨π * τ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa using hτ, by simp⟩

omit [DecidableEq G] [MeasurableSpace Ω] in
/-- Reindexing the orbit by group inversion doesn't change the rank of the identity
element: `{Φ σ}_{σ:G} = {Φ σ⁻¹}_{σ:G}` as multisets, since `σ ↦ σ⁻¹` is a bijection
of `G`, and `1⁻¹ = 1`. See `BlockPermutationSizeControl.lean` for why this is needed. -/
theorem rankOfElt_inv_reindex (Φ : G → Ω → ℝ) (ω : Ω) :
    rankOfElt (fun σ => Φ σ⁻¹) 1 ω = rankOfElt Φ 1 ω := by
  unfold rankOfElt
  simp only [inv_one]
  apply Finset.card_bij (fun σ _ => σ⁻¹)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ
  · intro σ1 h1 σ2 h2 heq
    simpa using congrArg (·⁻¹) heq
  · intro τ hτ
    exact ⟨τ⁻¹, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; simpa using hτ,
      by simp⟩

/-- Generic rank of a real-valued function `f : G → ℝ` at index `π`, matching
`ToroidalShiftBootstrap.rankAtIdx`'s pattern but indexed by the abstract group `G`
instead of `Fin (B+1)`. `rankOfElt Φ π ω = rankOfFn (fun σ => Φ σ ω) π` definitionally. -/
noncomputable def rankOfFn (f : G → ℝ) (π : G) : ℕ :=
  (Finset.univ.filter (fun σ : G => f σ ≥ f π)).card

omit [Group G] [DecidableEq G] [MeasurableSpace Ω] in
lemma rankOfElt_eq_rankOfFn (Φ : G → Ω → ℝ) (π : G) (ω : Ω) :
    rankOfElt Φ π ω = rankOfFn (fun σ => Φ σ ω) π := rfl

omit [Group G] [DecidableEq G] in
lemma rankOfFn_lt_of_lt {f : G → ℝ} {π τ : G} (h : f π < f τ) :
    rankOfFn f τ < rankOfFn f π := by
  have hsub : Finset.filter (fun σ => f σ ≥ f τ) (Finset.univ : Finset G)
      ⊆ Finset.filter (fun σ => f σ ≥ f π) (Finset.univ : Finset G) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact le_of_lt (lt_of_lt_of_le h hσ)
  have hπ_in : π ∈ Finset.filter (fun σ => f σ ≥ f π) (Finset.univ : Finset G) := by simp
  have hπ_notin : π ∉ Finset.filter (fun σ => f σ ≥ f τ) (Finset.univ : Finset G) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact h
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨π, hπ_in, hπ_notin⟩)

omit [Group G] in
lemma rankOfFn_injective_of_injective {f : G → ℝ} (hf : Function.Injective f) :
    Function.Injective (fun π => rankOfFn f π) := by
  intro π τ hπτ
  by_contra hne
  have hfπτ : f π ≠ f τ := fun h => hne (hf h)
  rcases lt_or_gt_of_ne hfπτ with hlt | hgt
  · exact absurd hπτ.symm (ne_of_lt (rankOfFn_lt_of_lt hlt))
  · exact absurd hπτ (ne_of_lt (rankOfFn_lt_of_lt hgt))

omit [Group G] [DecidableEq G] in
lemma rankOfFn_mem_Icc (f : G → ℝ) (π : G) :
    rankOfFn f π ∈ Finset.Icc 1 (Fintype.card G) := by
  simp only [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hπ_in : π ∈ Finset.filter (fun σ => f σ ≥ f π) (Finset.univ : Finset G) := by simp
    exact Finset.card_pos.mpr ⟨π, hπ_in⟩
  · calc rankOfFn f π ≤ (Finset.univ : Finset G).card := Finset.card_filter_le _ _
      _ = Fintype.card G := by simp

omit [Group G] in
/-- For an injective tuple `f`, every value in `{1, …, |G|}` is attained by exactly one
group element under `rankOfFn`. -/
theorem exists_unique_rankOfFn_eq {f : G → ℝ} (hf : Function.Injective f)
    (k : ℕ) (hk : k < Fintype.card G) :
    ∃! π : G, rankOfFn f π = k + 1 := by
  have hinj : Function.Injective (fun π => rankOfFn f π) := rankOfFn_injective_of_injective hf
  have himg : (Finset.univ.image (fun π => rankOfFn f π)) = Finset.Icc 1 (Fintype.card G) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨π, -, rfl⟩ := hv
      exact rankOfFn_mem_Icc f π
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp
  have hmem : (k+1) ∈ Finset.univ.image (fun π => rankOfFn f π) := by
    rw [himg]; simp; omega
  rw [Finset.mem_image] at hmem
  obtain ⟨π, -, hπ⟩ := hmem
  exact ⟨π, hπ, fun τ hτ => hinj (hτ.trans hπ.symm)⟩

/-- The event `{rankOfFn f 1 = k+1}` is measurable, as a set of `G`-tuples. -/
theorem measurableSet_rankOfFn_eq (k : ℕ) :
    MeasurableSet {t : G → ℝ | rankOfFn t 1 = k + 1} := by
  have hset_eq : {t : G → ℝ | rankOfFn t 1 = k + 1} =
      ⋃ (s : Finset G) (_ : s.card = k + 1),
        {t : G → ℝ | Finset.filter (fun σ => t σ ≥ t 1) Finset.univ = s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rankOfFn]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, ht⟩; rw [ht]; exact hs
  rw [hset_eq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have hpiece_eq : {t : G → ℝ | Finset.filter (fun σ => t σ ≥ t 1) Finset.univ = s} =
      (⋂ σ ∈ s, {t : G → ℝ | t 1 ≤ t σ}) ∩
      (⋂ σ ∈ sᶜ, {t : G → ℝ | ¬ t 1 ≤ t σ}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro heq
      refine ⟨fun σ hσ => ?_, fun σ hσ hcontra => ?_⟩
      · have : σ ∈ Finset.filter (fun σ => t σ ≥ t 1) Finset.univ := heq ▸ hσ
        simpa using this
      · have : σ ∈ Finset.filter (fun σ => t σ ≥ t 1) Finset.univ := by simpa using hcontra
        rw [heq] at this
        exact hσ this
    · rintro ⟨h1, h2⟩
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hσ => by_contra fun hσs => h2 σ hσs hσ, fun hσs => h1 σ hσs⟩
  rw [hpiece_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter s.countable_toSet
      (fun σ _ => measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply σ))
  · exact MeasurableSet.biInter sᶜ.countable_toSet
      (fun σ _ => (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply σ)).compl)

/-- The event `{ω | rankOfElt Φ π ω = k+1}` is measurable, for any `π : G` and `Φ` with
each coordinate measurable. Extracted as a standalone fact so downstream p-value
constructions (`groupPermPValue`) can reuse it without re-deriving the internals of
`rank_uniform_of_group_exchangeable`. -/
theorem measurableSet_rankOfElt_eq {Φ : G → Ω → ℝ} (hΦmeas : ∀ σ, Measurable (Φ σ))
    (π : G) (k : ℕ) : MeasurableSet {ω : Ω | rankOfElt Φ π ω = k + 1} := by
  have hS1_meas : MeasurableSet {t : G → ℝ | rankOfFn t 1 = k + 1} := measurableSet_rankOfFn_eq k
  have heq : {ω : Ω | rankOfElt Φ π ω = k + 1} =
      (fun ω σ => Φ (π * σ) ω) ⁻¹' {t : G → ℝ | rankOfFn t 1 = k + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt_eq_rankOfElt_translate Φ π ω, rankOfElt_eq_rankOfFn]
  rw [heq]
  exact (Measurable.of_eval (fun σ => hΦmeas (π * σ))) hS1_meas

/-- **Rank uniformity under regular group-action exchangeability.** If the joint law of
the statistic family `Φ : G → Ω → ℝ` is invariant under LEFT-translating the index by any
`τ : G` (`h_exch`), and there are a.s. no ties, then the rank of the identity element's
statistic `Φ 1` among the full orbit `{Φ σ}_{σ:G}` is uniform on `{1, …, |G|}`. This is
the direct formalization of Theorem 4.1's swap-reparametrization argument. -/
theorem rank_uniform_of_group_exchangeable {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : G → Ω → ℝ) (hΦmeas : ∀ σ, Measurable (Φ σ))
    (h_exch : ∀ τ : G, P.map (fun ω σ => Φ σ ω) = P.map (fun ω σ => Φ (τ * σ) ω))
    (h_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → Φ σ₁ ω ≠ Φ σ₂ ω)
    (k : ℕ) (hk : k < Fintype.card G) :
    P {ω | rankOfElt Φ 1 ω = k + 1} = ENNReal.ofReal (1 / (Fintype.card G : ℝ)) := by
  set A : G → Set Ω := fun π => {ω | rankOfElt Φ π ω = k + 1} with hAdef
  have hΦtuple_meas : Measurable (fun ω σ => Φ σ ω) := Measurable.of_eval hΦmeas
  have hS1_meas : MeasurableSet {t : G → ℝ | rankOfFn t 1 = k + 1} := measurableSet_rankOfFn_eq k
  have hAπ_eq : ∀ π : G, A π = (fun ω σ => Φ (π * σ) ω) ⁻¹' {t : G → ℝ | rankOfFn t 1 = k + 1} := by
    intro π
    ext ω
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankOfElt_eq_rankOfElt_translate Φ π ω, rankOfElt_eq_rankOfFn]
  have hAπ_meas : ∀ π : G, MeasurableSet (A π) := by
    intro π
    rw [hAπ_eq π]
    exact (Measurable.of_eval (fun σ => hΦmeas (π * σ))) hS1_meas
  have hAπ_eq_measure : ∀ π : G, P (A π) = P (A 1) := by
    intro π
    rw [hAπ_eq π, hAπ_eq 1]
    have hστ_meas : Measurable (fun ω σ => Φ (π * σ) ω) :=
      Measurable.of_eval (fun σ => hΦmeas (π * σ))
    have hσ1_meas : Measurable (fun ω σ => Φ (1 * σ) ω) :=
      Measurable.of_eval (fun σ => hΦmeas (1 * σ))
    rw [← Measure.map_apply_of_aemeasurable hστ_meas.aemeasurable hS1_meas,
      ← Measure.map_apply_of_aemeasurable hσ1_meas.aemeasurable hS1_meas, ← h_exch π]
    simp only [one_mul]
  -- The "good" (no-ties) set: genuine, not merely a.e., injectivity.
  set N : Set Ω := {ω | ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → Φ σ₁ ω ≠ Φ σ₂ ω} with hNdef
  have hN_meas : MeasurableSet N := by
    have hset_eq : N = ⋂ (σ₁ : G) (σ₂ : G) (_ : σ₁ ≠ σ₂), {ω | Φ σ₁ ω ≠ Φ σ₂ ω} := by
      ext ω; simp [hNdef]
    rw [hset_eq]
    refine MeasurableSet.iInter fun σ₁ => MeasurableSet.iInter fun σ₂ =>
      MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (hΦmeas σ₁) (hΦmeas σ₂)).compl
  have hN_full : P N = 1 := by
    have : N =ᵐ[P] (Set.univ : Set Ω) := by
      filter_upwards [h_no_ties] with ω hω
      exact ⟨fun _ => trivial, fun _ => hω⟩
    rw [← measure_univ (μ := P), measure_congr this]
  have hNc_null : P Nᶜ = 0 := by
    have h1 : P Nᶜ = P (Set.univ : Set Ω) - P N := measure_compl hN_meas (measure_ne_top P N)
    rw [hN_full, measure_univ] at h1
    simpa using h1
  -- Restricting to N, the A π genuinely (not just a.e.) partition N.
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
    have hinj : Function.Injective (fun σ => Φ σ ω) := by
      intro σ₁ σ₂ hσ
      by_contra hne
      exact hωN σ₁ σ₂ hne hσ
    obtain ⟨π0, -, hπ0_uniq⟩ := exists_unique_rankOfFn_eq hinj k hk
    have hπ_eq : π = π0 := hπ0_uniq π hωAπ
    have hτ_eq : τ = π0 := hπ0_uniq τ hωAτ
    exact hπτ (hπ_eq.trans hτ_eq.symm)
  have hcover' : (⋃ π : G, A' π) = N := by
    ext ω
    simp only [Set.mem_iUnion, hA'def, Set.mem_inter_iff]
    constructor
    · rintro ⟨π, -, hωN⟩; exact hωN
    · intro hωN
      have hinj : Function.Injective (fun σ => Φ σ ω) := by
        intro σ₁ σ₂ hσ
        by_contra hne
        exact hωN σ₁ σ₂ hne hσ
      obtain ⟨π0, hπ0, -⟩ := exists_unique_rankOfFn_eq hinj k hk
      exact ⟨π0, hπ0, hωN⟩
  have hsum : ∑ π : G, P (A π) = 1 := by
    have hsum' : ∑ π : G, P (A' π) = P N := by
      rw [← hcover', measure_iUnion hdisj' hAπ'_meas, tsum_fintype]
    calc ∑ π : G, P (A π) = ∑ π : G, P (A' π) :=
          Finset.sum_congr rfl (fun π _ => (hAπ'_eq_measure π).symm)
      _ = P N := hsum'
      _ = 1 := hN_full
  -- Combine: |G| * P(A 1) = 1, hence P(A 1) = 1/|G|.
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
  have hfinal : ENNReal.ofReal (1 / (Fintype.card G : ℝ)) = ((Fintype.card G : ℕ) : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
  show P (A 1) = ENNReal.ofReal (1 / (Fintype.card G : ℝ))
  rw [hPA1, ← hfinal]

omit [Group G] [DecidableEq G] [MeasurableSpace Ω] in
theorem rankOfElt_mem_Icc (Φ : G → Ω → ℝ) (π : G) (ω : Ω) :
    rankOfElt Φ π ω ∈ Finset.Icc 1 (Fintype.card G) := by
  rw [rankOfElt_eq_rankOfFn]
  exact rankOfFn_mem_Icc _ _

/-- **Theorem 4.1's exact permutation p-value.** The fraction of the orbit `{Φ σ}_{σ:G}`
whose value is `≥ Φ 1`. Specializes to Theorem 4.1's raw-block permutation p-value with
`G := Equiv.Perm (Fin q)` acting via `blockAction` (`BlockPermutationInvariance.lean`),
and to Theorem 5.1's cyclic-block calibration p-value with `G` restricted to the cyclic
subgroup of `Equiv.Perm (Fin q)` generated by a single `q`-cycle — no new proof is
needed for the cyclic case, since `groupPermPValue_size_control` below is already
generic over any finite group `G`. -/
noncomputable def groupPermPValue (Φ : G → Ω → ℝ) (ω : Ω) : ℝ :=
  (rankOfElt Φ 1 ω : ℝ) / (Fintype.card G : ℝ)

/-- **Theorem 4.1 (and, via specialization, Theorem 5.1), fully assembled: exact size
control for the group-permutation test.** Given translation-invariance of `Φ`'s joint
law (`h_exch`, discharged for the raw-block case by `blockAction_law_invariant`) and
a.s.-no-ties (`h_no_ties`), the permutation p-value controls Type I error at the exact
finite-`|G|` level: `P(pval ≤ α) = ⌊α·|G|⌋ / |G| ≤ α`. -/
theorem groupPermPValue_size_control {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : G → Ω → ℝ) (hΦmeas : ∀ σ, Measurable (Φ σ))
    (h_exch : ∀ τ : G, P.map (fun ω σ => Φ σ ω) = P.map (fun ω σ => Φ (τ * σ) ω))
    (h_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : G, σ₁ ≠ σ₂ → Φ σ₁ ω ≠ Φ σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue Φ ω ≤ α} ≤ ENNReal.ofReal α := by
  set m := ⌊α * (Fintype.card G : ℝ)⌋₊ with hm
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hcard_pos' : (0:ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hcard_pos
  have hlt : α * (Fintype.card G : ℝ) < (Fintype.card G : ℝ) := by
    calc α * (Fintype.card G : ℝ) < 1 * (Fintype.card G : ℝ) :=
          mul_lt_mul_of_pos_right hαlt1 hcard_pos'
      _ = (Fintype.card G : ℝ) := one_mul _
  have hm_lt_card : m < Fintype.card G := by
    rw [hm, Nat.floor_lt (by positivity)]
    exact_mod_cast hlt
  have hset_eq : {ω : Ω | groupPermPValue Φ ω ≤ α} =
      ⋃ j ∈ Finset.Icc 1 m, {ω | rankOfElt Φ 1 ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro hle
      refine ⟨rankOfElt Φ 1 ω, ⟨?_, ?_⟩, rfl⟩
      · exact (Finset.mem_Icc.mp (rankOfElt_mem_Icc Φ 1 ω)).1
      · rw [hm, Nat.le_floor_iff (by positivity)]
        have hthis := (div_le_iff₀ hcard_pos').mp hle
        linarith [hthis, mul_comm (Fintype.card G : ℝ) α]
    · rintro ⟨j, ⟨hj1, hjm⟩, hj⟩
      rw [groupPermPValue, hj, div_le_iff₀ hcard_pos']
      have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hmle : (m:ℝ) ≤ α * (Fintype.card G:ℝ) := by
        rw [hm]; exact Nat.floor_le (by positivity)
      exact hjle.trans hmle
  rw [hset_eq]
  have hpairwise : Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ)
      (fun j => {ω : Ω | rankOfElt Φ 1 ω = j}) := by
    intro j _ j' _ hjj'
    exact Set.disjoint_left.mpr (fun ω h h' => hjj' (h.symm.trans h'))
  have hmeas : ∀ j ∈ Finset.Icc 1 m, MeasurableSet {ω : Ω | rankOfElt Φ 1 ω = j} := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]
    exact measurableSet_rankOfElt_eq hΦmeas 1 j'
  have hprob : ∀ j ∈ Finset.Icc 1 m, P {ω : Ω | rankOfElt Φ 1 ω = j}
      = ENNReal.ofReal (1 / (Fintype.card G : ℝ)) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
    have heq1 : (1 + j' : ℕ) = j' + 1 := by omega
    rw [heq1]
    exact rank_uniform_of_group_exchangeable Φ hΦmeas h_exch h_no_ties j' (by omega)
  rw [measure_biUnion_finset hpairwise hmeas, Finset.sum_congr rfl hprob, Finset.sum_const,
    Nat.card_Icc]
  have hmsub : m + 1 - 1 = m := by omega
  rw [hmsub]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div, div_le_iff₀ hcard_pos']
  calc (m:ℝ) ≤ α * (Fintype.card G:ℝ) := by rw [hm]; exact Nat.floor_le (by positivity)
    _ = α * (Fintype.card G:ℝ) := rfl

end SteinGate
