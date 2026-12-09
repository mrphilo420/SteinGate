/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Block-permutation group invariance (day-block calibration, Thm 4.1's core)

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** First step toward formalizing the "Day-Block Calibration" technical note's
Theorem 4.1 (exact full-block randomization) and Theorem 5.1 (exact cyclic-block
calibration): the raw-block permutation test for temporal dependence between two
paired processes `X`, `Y`. This mirrors `ToroidalShiftBootstrap.lean`'s architecture —
a finite group acting on the data, a swap-reparametrization law-invariance lemma, then
`rank_uniform_of_exchangeable_continuous` — but with `Equiv.Perm (Fin q)` (raw-block
permutations) in place of the toroidal shift group.

**Content.**
1. `blockAction`: the raw-block group action `(g_π Y)_j = Y_{π⁻¹(j)}` (paper's
   `eq:block-action`), together with `blockAction_one`/`blockAction_comp` confirming it's
   a genuine (right, via `τ * π`) `Equiv.Perm (Fin q)`-action.
2. `blockPermStat`: the permutation-block statistic family `R_ℓ(π) = Rbase X (g_π Y)`,
   for an abstract base statistic `Rbase`.
3. `blockAction_law_invariant` — **the core new mathematical content, i.e. Theorem 4.1's
   swap-reparametrization argument.** If `X ⊥ Y` and `Y`'s law is invariant under the raw
   block action of `Equiv.Perm (Fin q)`, then for ANY `τ`, the joint law of
   `(X, g_τ Y)` equals the joint law of `(X, Y)`. Proved via
   `ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map`: both sides equal
   `(P.map X).prod (P.map Y)`, using `X ⊥ (g_τ ∘ Y)` (independence is preserved under
   post-composition with a measurable function) and the block-action-invariance
   hypothesis on `Y`'s own law.

**What this file does NOT establish.** The full wiring into `rank_uniform_of_exchangeable_
continuous` (which needs the `B+1`-tuple's *joint* law invariant under coordinate swaps,
not just this single-`τ`-marginal statement — requiring an index normalization
`Equiv.Perm (Fin q) ≃ Fin (Fintype.card (Equiv.Perm (Fin q)))` sending the identity
permutation to index `0`, plus a conjugation-based argument relating coordinate-swaps in
the tuple to right-translation in the group), the analogous cyclic-subgroup version
(Theorem 5.1), and a final size-control theorem mirroring
`toroidalShiftBootstrap_size_control` — all still open, scoped as explicit follow-up. -/
import Mathlib
import SteinGate.Spatial.ToroidalShiftBootstrap

open MeasureTheory SteinGate ProbabilityTheory

namespace SteinGate

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {q : ℕ}

/-- The raw-block group action of `Equiv.Perm (Fin q)` on `Y`: `(g_π Y)_j = Y_{π⁻¹(j)}`,
matching the paper's `eq:block-action`. -/
noncomputable def blockAction (Y : Fin q → β) (π : Equiv.Perm (Fin q)) : Fin q → β :=
  Y ∘ π.symm

omit [MeasurableSpace β] in
theorem blockAction_one (Y : Fin q → β) : blockAction Y (1 : Equiv.Perm (Fin q)) = Y := by
  funext j
  show Y ((1 : Equiv.Perm (Fin q)).symm j) = Y j
  rw [show (1 : Equiv.Perm (Fin q)).symm = 1 from rfl]
  rfl

omit [MeasurableSpace β] in
/-- The action composes on the right: `g_τ (g_π Y) = g_{τπ} Y`. -/
theorem blockAction_comp (Y : Fin q → β) (π τ : Equiv.Perm (Fin q)) :
    blockAction (blockAction Y π) τ = blockAction Y (τ * π) := by
  funext j
  show Y (π.symm (τ.symm j)) = Y ((τ * π).symm j)
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- The permutation-block statistic family: `R_ℓ(π) = Rbase X (g_π Y)`. -/
noncomputable def blockPermStat (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (X : Fin q → α) (Y : Fin q → β) (π : Equiv.Perm (Fin q)) : ℝ :=
  Rbase X (blockAction Y π)

/-- **The core new mathematical content — Theorem 4.1's swap-reparametrization
argument.** If `X` is independent of `Y`, and `Y`'s law is invariant under the raw
block action of `Equiv.Perm (Fin q)`, then for ANY `τ`, the joint law of `(X, g_τ Y)`
equals the joint law of `(X, Y)`. -/
theorem blockAction_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ π : Equiv.Perm (Fin q), P.map (fun ω => blockAction (Y ω) π) = P.map Y)
    (τ : Equiv.Perm (Fin q)) :
    P.map (fun ω => (X ω, blockAction (Y ω) τ)) = P.map (fun ω => (X ω, Y ω)) := by
  have hτ_meas : Measurable (fun y : Fin q → β => blockAction y τ) :=
    Measurable.of_eval (fun j => measurable_pi_apply (τ.symm j))
  have hindep' : IndepFun X (fun ω => blockAction (Y ω) τ) P :=
    hindep.comp measurable_id hτ_meas
  have heq1 : Measure.map (fun ω => (X ω, blockAction (Y ω) τ)) P
      = (Measure.map X P).prod (Measure.map (fun ω => blockAction (Y ω) τ) P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable
      (hτ_meas.comp hYmeas).aemeasurable).mp hindep'
  have heq2 : Measure.map (fun ω => (X ω, Y ω)) P = (Measure.map X P).prod (Measure.map Y P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable hYmeas.aemeasurable).mp hindep
  rw [heq1, heq2, hYinv τ]

end SteinGate
