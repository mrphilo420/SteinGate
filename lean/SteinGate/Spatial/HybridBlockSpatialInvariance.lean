/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact joint-law invariance under the hybrid block-spatial action

Plan-id: SB-SAC-HYBRID-3 (hybrid block-spatial randomization plan, Phase III)

**Purpose.** Prove the direct analogue of `blockAction_law_invariant`
(`BlockPermutationInvariance.lean`) for the hybrid wreath-product action, and
decompose the hybrid invariance hypothesis into the two simpler symmetries
the plan identifies: block permutation invariance and coordinatewise spatial
shift invariance of `Y`'s own law.

**Roadmap**
* `hybridAction_law_invariant` — the abstract theorem: if `X ⊥ Y` and `Y`'s
  law is `hybridAction`-invariant, the joint law of `(X, hybridAction Y h)`
  equals the joint law of `(X, Y)`. Direct copy of `blockAction_law_invariant`'s
  proof, using `hybridAction_measurable` in place of the block-permutation
  measurability lemma.
* `permuteBlocks`, `shiftBlocks` — implemented as the special `HybridElt`
  instances `⟨0, π⟩` and `⟨v, 1⟩` respectively, so their measurability and
  composition behaviour come for free from `hybridAction_measurable` and
  `hybridAction_comp` rather than needing separate proofs.
* `hybridAction_eq_shiftBlocks_permuteBlocks` — the decomposition identity
  `hybridAction Y (v,π) = shiftBlocks (permuteBlocks Y π) v`.
* `hybridAction_law_invariant_of_perm_shift_invariant` — the practical
  corollary: hybrid invariance follows from separate invariance of `Y`'s law
  under `permuteBlocks (· ) π` and `shiftBlocks (·) v`.

**Deferred (per the plan's own guidance, not blocking).** The third
sub-theorem envisioned by the plan — deriving `hPermInv`/`hShiftInv` (hence
`hYinv`) from an i.i.d.-stationary-blocks hypothesis
(`P.map Y = Measure.pi (fun _ => muBlock)` plus single-block spatial
stationarity of `muBlock`) — is explicitly flagged by the plan as "useful but
should not block the calibration theorem." It requires a finite-product
reindexing-by-permutation lemma for `Measure.pi` that is a genuine standalone
development; it is intentionally **not attempted here** so as not to block
Phases IV–V, which only need
`hybridAction_law_invariant_of_perm_shift_invariant` (an already-adequate,
weaker set of hypotheses than the full i.i.d. packaging). This is an
honest omission, not a `sorry`: no theorem statement for the i.i.d.
constructor appears in this file.
-/
import Mathlib
import SteinGate.Spatial.HybridBlockSpatialAction

open MeasureTheory ProbabilityTheory

namespace SteinGate

variable {M q ell : ℕ} {γ : Type*} [MeasurableSpace γ]

/-! ### The abstract invariant-law theorem -/

/-- **Exact hybrid joint-law invariance.** Direct analogue of
`blockAction_law_invariant`: if `X` is independent of `Y` and `Y`'s law is
invariant under the hybrid action of every `h : HybridElt M q`, then for any
fixed `h` the joint law of `(X, hybridAction Y h)` equals the joint law of
`(X, Y)`. -/
theorem hybridAction_law_invariant
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → BlockField M q ell γ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ h : HybridElt M q, P.map (fun ω => hybridAction (Y ω) h) = P.map Y)
    (h : HybridElt M q) :
    P.map (fun ω => (X ω, hybridAction (Y ω) h)) = P.map (fun ω => (X ω, Y ω)) := by
  have hh_meas : Measurable (fun y : BlockField M q ell γ => hybridAction y h) :=
    hybridAction_measurable h
  have hindep' : IndepFun X (fun ω => hybridAction (Y ω) h) P :=
    hindep.comp measurable_id hh_meas
  have heq1 : Measure.map (fun ω => (X ω, hybridAction (Y ω) h)) P
      = (Measure.map X P).prod (Measure.map (fun ω => hybridAction (Y ω) h) P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable
      (hh_meas.comp hYmeas).aemeasurable).mp hindep'
  have heq2 : Measure.map (fun ω => (X ω, Y ω)) P = (Measure.map X P).prod (Measure.map Y P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable hYmeas.aemeasurable).mp hindep
  rw [heq1, heq2, hYinv h]

/-! ### Decomposition into block permutation and spatial shift -/

/-- The pure block-permutation action, as the hybrid action of `⟨0, π⟩`. -/
noncomputable def permuteBlocks (Y : BlockField M q ell γ) (π : Equiv.Perm (Fin q)) :
    BlockField M q ell γ :=
  hybridAction Y ⟨0, π⟩

/-- The pure spatial-shift action, as the hybrid action of `⟨v, 1⟩`. -/
noncomputable def shiftBlocks (Y : BlockField M q ell γ) (v : Fin q → SpatialShift M) :
    BlockField M q ell γ :=
  hybridAction Y ⟨v, 1⟩

theorem permuteBlocks_measurable (π : Equiv.Perm (Fin q)) :
    Measurable (fun Y : BlockField M q ell γ => permuteBlocks Y π) :=
  hybridAction_measurable (M := M) (q := q) (ell := ell) (γ := γ) ⟨0, π⟩

theorem shiftBlocks_measurable (v : Fin q → SpatialShift M) :
    Measurable (fun Y : BlockField M q ell γ => shiftBlocks Y v) :=
  hybridAction_measurable (M := M) (q := q) (ell := ell) (γ := γ) ⟨v, 1⟩

omit [MeasurableSpace γ] in
/-- **Decomposition of the hybrid action.**
`hybridAction Y (v,π) = shiftBlocks (permuteBlocks Y π) v`. -/
theorem hybridAction_eq_shiftBlocks_permuteBlocks (Y : BlockField M q ell γ) (h : HybridElt M q) :
    hybridAction Y h = shiftBlocks (permuteBlocks Y h.perm) h.shift := by
  show hybridAction Y h = hybridAction (hybridAction Y ⟨0, h.perm⟩) ⟨h.shift, 1⟩
  rw [hybridAction_comp]
  congr 1
  refine HybridElt.ext ?_ ?_
  · funext j; simp
  · simp

/-- **Practical invariance theorem.** If `Y`'s law is invariant under every
pure block permutation and every pure spatial shift (each hypothesis stated
at the level of the pushforward measure `P.map Y`, so it composes), then
`Y`'s law is invariant under the full hybrid action, and
`hybridAction_law_invariant` applies. -/
theorem hybridAction_law_invariant_of_perm_shift_invariant
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → BlockField M q ell γ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hPermInv : ∀ π : Equiv.Perm (Fin q),
      Measure.map (fun y => permuteBlocks y π) (P.map Y) = P.map Y)
    (hShiftInv : ∀ v : Fin q → SpatialShift M,
      Measure.map (fun y => shiftBlocks y v) (P.map Y) = P.map Y)
    (h : HybridElt M q) :
    P.map (fun ω => (X ω, hybridAction (Y ω) h)) = P.map (fun ω => (X ω, Y ω)) := by
  apply hybridAction_law_invariant X Y hXmeas hYmeas hindep
  intro h'
  set f : BlockField M q ell γ → BlockField M q ell γ := fun y => permuteBlocks y h'.perm with hf_def
  set g : BlockField M q ell γ → BlockField M q ell γ := fun y => shiftBlocks y h'.shift with hg_def
  have hfun_eq : (fun ω => hybridAction (Y ω) h') = g ∘ f ∘ Y := by
    funext ω
    exact hybridAction_eq_shiftBlocks_permuteBlocks (Y ω) h'
  have hf_meas : Measurable f := permuteBlocks_measurable h'.perm
  have hg_meas : Measurable g := shiftBlocks_measurable h'.shift
  calc
    P.map (fun ω => hybridAction (Y ω) h') = P.map (g ∘ f ∘ Y) := by rw [hfun_eq]
    _ = Measure.map g (Measure.map (f ∘ Y) P) :=
      (Measure.map_map hg_meas (hf_meas.comp hYmeas)).symm
    _ = Measure.map g (Measure.map f (Measure.map Y P)) := by
      rw [Measure.map_map hf_meas hYmeas]
    _ = Measure.map g (Measure.map Y P) := by rw [hPermInv h'.perm]
    _ = Measure.map Y P := hShiftInv h'.shift

end SteinGate
