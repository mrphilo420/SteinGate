/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Generic group-indexed rank combinatorics, for an arbitrary `LinearOrder` codomain

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** `BlockPermutationRankUniformity.lean` builds the rank-uniformity machinery
(`rankOfElt`, `rankOfFn`, `rank_uniform_of_group_exchangeable`, …) hardcoded for a
`ℝ`-valued statistic family `Φ : G → Ω → ℝ`. Removing Theorem 4.1's `h_no_ties`
hypothesis (`BlockPermutationTieRobust.lean`) requires the SAME combinatorics for a
`ℝ ×ₗ ℝ`-valued (lexicographically-ordered pair) statistic — the classical
randomized-tie-breaking device. Rather than duplicate the `ℝ`-specific file, this file
extracts the PURELY ORDER-THEORETIC content (no measure theory) into a version generic
over any `[LinearOrder V]`, which both the `ℝ` file's application and the tie-breaking
application can specialize.

**Why this can be fully generic with zero extra typeclasses.** Every lemma here is pure
`Finset`/order combinatorics (`Finset.card_bij`, `Finset.card_lt_card`,
`lt_or_gt_of_ne`, …) — none of it touches measure theory or topology, so `[LinearOrder
V]` alone suffices. This is what lets `BlockPermutationTieRobust.lean` instantiate
`V := ℝ ×ₗ ℝ` (via `Prod.Lex.instLinearOrder`, unconditional in mathlib) WITHOUT needing
any `MeasurableSpace (ℝ ×ₗ ℝ)` instance (which mathlib does not provide) — the
measure-theoretic steps there stay at the level of plain `ℝ × ℝ` pushforwards, and
`toLex` is only ever applied inside the pure-combinatorics calls made to this file.

**Content**, each a direct generalization of its `ℝ`-specific `BlockPermutationRank
Uniformity.lean` counterpart (`rankOfElt` ↦ `rankOfElt2`, etc.):
1. `rankOfElt2 Φ π ω` / `rankOfFn2 f π` — the rank of position `π`'s value among the
   whole `G`-orbit, for `Φ : G → Ω → V` resp. `f : G → V`.
2. `rankOfElt2_eq_rankOfElt2_translate` — the key bijective identity.
3. `rankOfFn2_lt_of_lt`, `rankOfFn2_injective_of_injective`, `rankOfFn2_mem_Icc`,
   `exists_unique_rankOfFn2_eq` — order-statistics scaffolding.
-/
import Mathlib

open MeasureTheory

namespace SteinGate

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {Ω : Type*}
variable {V : Type*} [LinearOrder V]

/-- The rank of `Φ π ω` among the whole orbit `{Φ σ ω}_{σ:G}`, for a `[LinearOrder V]`-
valued statistic family. Generalizes `rankOfElt` (`BlockPermutationRankUniformity.lean`)
from `V := ℝ` to an arbitrary linear order. -/
noncomputable def rankOfElt2 (Φ : G → Ω → V) (π : G) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun σ : G => Φ σ ω ≥ Φ π ω)).card

omit [DecidableEq G] in
/-- Generalizes `rankOfElt_eq_rankOfElt_translate`. -/
theorem rankOfElt2_eq_rankOfElt2_translate (Φ : G → Ω → V) (π : G) (ω : Ω) :
    rankOfElt2 Φ π ω = rankOfElt2 (fun σ => Φ (π * σ)) 1 ω := by
  unfold rankOfElt2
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

/-- Generic rank of `f : G → V` at index `π`. Generalizes `rankOfFn`. -/
noncomputable def rankOfFn2 (f : G → V) (π : G) : ℕ :=
  (Finset.univ.filter (fun σ : G => f σ ≥ f π)).card

omit [Group G] [DecidableEq G] in
lemma rankOfElt2_eq_rankOfFn2 (Φ : G → Ω → V) (π : G) (ω : Ω) :
    rankOfElt2 Φ π ω = rankOfFn2 (fun σ => Φ σ ω) π := rfl

omit [Group G] [DecidableEq G] in
lemma rankOfFn2_lt_of_lt {f : G → V} {π τ : G} (h : f π < f τ) :
    rankOfFn2 f τ < rankOfFn2 f π := by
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
lemma rankOfFn2_injective_of_injective {f : G → V} (hf : Function.Injective f) :
    Function.Injective (fun π => rankOfFn2 f π) := by
  intro π τ hπτ
  by_contra hne
  have hfπτ : f π ≠ f τ := fun h => hne (hf h)
  rcases lt_or_gt_of_ne hfπτ with hlt | hgt
  · exact absurd hπτ.symm (ne_of_lt (rankOfFn2_lt_of_lt hlt))
  · exact absurd hπτ (ne_of_lt (rankOfFn2_lt_of_lt hgt))

omit [Group G] [DecidableEq G] in
lemma rankOfFn2_mem_Icc (f : G → V) (π : G) :
    rankOfFn2 f π ∈ Finset.Icc 1 (Fintype.card G) := by
  simp only [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hπ_in : π ∈ Finset.filter (fun σ => f σ ≥ f π) (Finset.univ : Finset G) := by simp
    exact Finset.card_pos.mpr ⟨π, hπ_in⟩
  · calc rankOfFn2 f π ≤ (Finset.univ : Finset G).card := Finset.card_filter_le _ _
      _ = Fintype.card G := by simp

omit [Group G] in
/-- For an injective tuple `f`, every value in `{1, …, |G|}` is attained by exactly one
group element under `rankOfFn2`. -/
theorem exists_unique_rankOfFn2_eq {f : G → V} (hf : Function.Injective f)
    (k : ℕ) (hk : k < Fintype.card G) :
    ∃! π : G, rankOfFn2 f π = k + 1 := by
  have hinj : Function.Injective (fun π => rankOfFn2 f π) := rankOfFn2_injective_of_injective hf
  have himg : (Finset.univ.image (fun π => rankOfFn2 f π)) = Finset.Icc 1 (Fintype.card G) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨π, -, rfl⟩ := hv
      exact rankOfFn2_mem_Icc f π
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp
  have hmem : (k+1) ∈ Finset.univ.image (fun π => rankOfFn2 f π) := by
    rw [himg]; simp; omega
  rw [Finset.mem_image] at hmem
  obtain ⟨π, -, hπ⟩ := hmem
  exact ⟨π, hπ, fun τ hτ => hinj (hτ.trans hπ.symm)⟩

end SteinGate
