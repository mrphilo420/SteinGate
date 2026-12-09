/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem 4.1, fully assembled: exact size control for raw-block permutation calibration

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Completes Theorem 4.1 (exact full-block permutation randomization) for the
FULL, non-abelian group `G := Equiv.Perm (Fin q)`. Earlier work in this strand
(`BlockPermutationInvariance.lean`, `BlockPermutationRankUniformity.lean`) supplied:
`blockAction_law_invariant` (pairwise law-invariance of `(X, g_τ Y)`) and
`groupPermPValue_size_control` (generic size control given the FULL-TUPLE invariance
hypothesis `h_exch`) — but never actually DERIVED `h_exch` for `blockPermStat` on the
full permutation group; the connection was only asserted in a docstring. That gap is
closed here.

**The orientation issue and its fix.** The naive attempt to derive `h_exch τ` for
`Φ σ := blockPermStat Rbase X Y σ` directly runs into an orientation mismatch:
`blockAction_comp` composes as `blockAction (blockAction Z π) τ = blockAction Z (τ * π)`,
so expressing `blockAction Y (τ * σ)` as a SINGLE `τ`-translate of a `σ`-dependent
object requires `blockAction Y (τ * σ) = blockAction (blockAction Y σ) τ` — but
`blockAction_law_invariant`'s conclusion is naturally about `blockAction Y τ` (a FIXED
translate), not `blockAction Y σ` (which varies with the universally-quantified index).
For the cyclic case (`BlockPermutationCyclicCalibration.lean`) this was patched with
`mul_comm`, since `Multiplicative (Fin q)` is abelian — but `Equiv.Perm (Fin q)` is NOT,
so that patch does not generalize.

The fix is INVERSE REINDEXING: define `Ψ σ := Φ σ⁻¹`. Then
`blockAction Y (τ * σ)⁻¹ = blockAction Y (σ⁻¹ * τ⁻¹) = blockAction (blockAction Y τ⁻¹)
σ⁻¹` (via `blockAction_comp` and the pure group identity `(τσ)⁻¹ = σ⁻¹τ⁻¹`, i.e.
`mul_inv_rev` — needing NO commutativity), which IS a `σ⁻¹`-translate of the FIXED
object `blockAction Y τ⁻¹`, matching `blockAction_law_invariant`'s shape exactly. This
gives full-tuple law-invariance for `Ψ`, not `Φ` directly. Since `σ ↦ σ⁻¹` is a bijection
of `G` fixing `1`, the orbit `{Φ σ}_{σ:G}` and `{Ψ σ}_{σ:G}` are the SAME multiset, so
`rankOfElt Φ 1 = rankOfElt Ψ 1` pointwise (`rankOfElt_inv_reindex`,
`BlockPermutationRankUniformity.lean`) — the p-value is unaffected by the reindexing,
only the PROOF route through `groupPermPValue_size_control` is.

**Content.**
1. `blockPermStat_inv_tuple_law_invariant` — the orientation-corrected full-tuple
   law-invariance for the reindexed family `Ψ σ := blockPermStat Rbase X Y σ⁻¹`.
2. `blockPermPValue_size_control` — **Theorem 4.1, fully assembled**: exact size control
   `P(pval ≤ a) ≤ a` for `groupPermPValue` applied to the NATURAL (non-reindexed)
   statistic family `blockPermStat Rbase X Y`.

**What is NOT yet closed.** `blockPermPValue_size_control` still carries the `h_no_ties`
hypothesis inherited from `groupPermPValue_size_control` / `rank_uniform_of_group_
exchangeable`: a.s. no ties among `{blockPermStat Rbase X Y σ}_{σ:G}`. Theorem 4.1 as
stated in the technical note does not assume this (or handles ties via a conservative
counting convention). Formalizing that requires a SEPARATE tie-robust counting theorem
— replacing `rank_uniform_of_group_exchangeable`'s exact rank-uniformity argument (which
genuinely needs no-ties for the rank map to be a bijection onto `{1,…,|G|}`) with a
weaker inequality-style bound that holds unconditionally. This is flagged as open, not
attempted here.
-/
import Mathlib
import SteinGate.Spatial.BlockPermutationInvariance
import SteinGate.Spatial.BlockPermutationRankUniformity

open MeasureTheory SteinGate ProbabilityTheory

namespace SteinGate

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {q : ℕ}

/-- **The orientation-corrected full-tuple law invariance — Theorem 4.1's actual
missing piece.** Reindexing `Φ σ := blockPermStat Rbase X Y σ` by group inversion,
`Ψ σ := Φ σ⁻¹`, repairs the mismatch between `blockAction_comp`'s composition order and
the LEFT-translation shape `rank_uniform_of_group_exchangeable` needs, via the pure
group identity `(τσ)⁻¹ = σ⁻¹τ⁻¹` — with NO commutativity assumption, unlike the earlier
`mul_comm`-based cyclic-case shortcut. -/
theorem blockPermStat_inv_tuple_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ π : Equiv.Perm (Fin q), P.map (fun ω => blockAction (Y ω) π) = P.map Y)
    (τ : Equiv.Perm (Fin q)) :
    P.map (fun ω σ => blockPermStat Rbase (X ω) (Y ω) σ⁻¹)
      = P.map (fun ω σ => blockPermStat Rbase (X ω) (Y ω) (τ * σ)⁻¹) := by
  set Ψ : (Fin q → α) × (Fin q → β) → (Equiv.Perm (Fin q) → ℝ) :=
    fun p σ => Rbase p.1 (blockAction p.2 σ⁻¹) with hΨdef
  have hΨmeas : Measurable Ψ := by
    apply measurable_pi_lambda
    intro σ
    have hrewrite : (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (blockAction p.2 σ⁻¹))
        = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
          (fun p : (Fin q → α) × (Fin q → β) => (p.1, blockAction p.2 σ⁻¹)) := rfl
    rw [hrewrite]
    refine hRbase_meas.comp (Measurable.prodMk measurable_fst ?_)
    exact (Measurable.of_eval (fun j => measurable_pi_apply ((σ⁻¹).symm j))).comp measurable_snd
  have hτ_meas : Measurable (fun y : Fin q → β => blockAction y τ⁻¹) :=
    Measurable.of_eval (fun j => measurable_pi_apply ((τ⁻¹).symm j))
  have hpair_meas : Measurable (fun ω => (X ω, blockAction (Y ω) τ⁻¹)) :=
    hXmeas.prodMk (hτ_meas.comp hYmeas)
  have heq1 : Measure.map Ψ (Measure.map (fun ω => (X ω, blockAction (Y ω) τ⁻¹)) P)
      = P.map (fun ω σ => blockPermStat Rbase (X ω) (Y ω) (τ * σ)⁻¹) := by
    rw [Measure.map_map hΨmeas hpair_meas]
    congr 1
  have heq2 : Measure.map Ψ (Measure.map (fun ω => (X ω, Y ω)) P)
      = P.map (fun ω σ => blockPermStat Rbase (X ω) (Y ω) σ⁻¹) :=
    Measure.map_map hΨmeas (hXmeas.prodMk hYmeas)
  have hstep := congrArg (Measure.map Ψ)
    (blockAction_law_invariant X Y hXmeas hYmeas hindep hYinv τ⁻¹)
  rw [heq1, heq2] at hstep
  exact hstep.symm

/-- **Theorem 4.1, fully assembled: exact size control for raw-block permutation
calibration.** Given independence of `X` and `Y` (`hindep`), full-block-permutation
invariance of `Y`'s law (`hYinv`), and a.s.-no-ties among the orbit statistics
(`h_no_ties` — see the module docstring for what remains open here), the permutation
p-value controls Type I error at the exact finite-`q!` level:
`P(pval ≤ a) = ⌊a·q!⌋/q! ≤ a`. Obtained by applying `groupPermPValue_size_control` to
the inverse-reindexed family `Ψ`, then transferring the conclusion to the natural
statistic family `Φ` via `rankOfElt_inv_reindex` (the two have IDENTICAL p-values, so
the transfer is an equality of sets, not merely an inequality). -/
theorem blockPermPValue_size_control
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ π : Equiv.Perm (Fin q), P.map (fun ω => blockAction (Y ω) π) = P.map Y)
    (h_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ →
      blockPermStat Rbase (X ω) (Y ω) σ₁ ≠ blockPermStat Rbase (X ω) (Y ω) σ₂)
    (a : ℝ) (hapos : 0 < a) (halt1 : a < 1) :
    P {ω | groupPermPValue (fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ) ω ≤ a}
      ≤ ENNReal.ofReal a := by
  set Φ : Equiv.Perm (Fin q) → Ω → ℝ := fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ with hΦdef
  set Ψ : Equiv.Perm (Fin q) → Ω → ℝ := fun σ ω => blockPermStat Rbase (X ω) (Y ω) σ⁻¹ with hΨdef
  have hΦmeas : ∀ σ, Measurable (Φ σ) := by
    intro σ
    have hrewrite : Φ σ = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (blockAction p.2 σ))
        ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hrewrite]
    refine Measurable.comp ?_ (hXmeas.prodMk hYmeas)
    have hrw2 : (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (blockAction p.2 σ))
        = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
          (fun p : (Fin q → α) × (Fin q → β) => (p.1, blockAction p.2 σ)) := rfl
    rw [hrw2]
    refine hRbase_meas.comp (Measurable.prodMk measurable_fst ?_)
    exact (Measurable.of_eval (fun j => measurable_pi_apply (σ.symm j))).comp measurable_snd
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
  have h_exch_Ψ : ∀ τ : Equiv.Perm (Fin q),
      P.map (fun ω σ => Ψ σ ω) = P.map (fun ω σ => Ψ (τ * σ) ω) :=
    blockPermStat_inv_tuple_law_invariant Rbase hRbase_meas X Y hXmeas hYmeas hindep hYinv
  have h_no_ties_Ψ : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin q), σ₁ ≠ σ₂ → Ψ σ₁ ω ≠ Ψ σ₂ ω := by
    filter_upwards [h_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have hrank_eq : ∀ ω, rankOfElt Φ 1 ω = rankOfElt Ψ 1 ω := by
    intro ω
    have := rankOfElt_inv_reindex Φ ω
    simpa [hΨdef, hΦdef] using this.symm
  have hset_eq : {ω : Ω | groupPermPValue Φ ω ≤ a} = {ω : Ω | groupPermPValue Ψ ω ≤ a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, groupPermPValue, hrank_eq ω]
  rw [hset_eq]
  exact groupPermPValue_size_control Ψ hΨmeas h_exch_Ψ h_no_ties_Ψ a hapos halt1

end SteinGate
