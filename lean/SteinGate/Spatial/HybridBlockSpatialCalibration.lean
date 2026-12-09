/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact hybrid block-spatial randomization calibration

Plan-id: SB-SAC-HYBRID-5 (hybrid block-spatial randomization plan, Phase V)

**Purpose.** Assemble the headline theorem: the formal counterpart of the
paper's hybrid block-spatial randomization conjecture (now a theorem, for
the exact/invariant-law case). Composes:
1. `hybridAction_law_invariant` (`HybridBlockSpatialInvariance.lean`) —
   `hYinv` gives joint-law invariance of `(X, hybridAction Y h)`.
2. `groupAllStats_exch_swap` (`FiniteGroupMonteCarlo.lean`) — swap
   exchangeability of the Monte Carlo statistic vector.
3. `tuplePValue_size_control_of_swap_invariant` (`ExchangeableTupleTieRobust.lean`)
   — the tie-robust size-control conclusion.

**Phase 0.5 math re-derivation.** With `act h (x,y) := (x, hybridAction y h)`
(the joint action fixing `X`) and `stat (x,y) := Ψ x y`:
* `act` satisfies the two action axioms needed by `groupAllStats_exch_swap`:
  `act 1 p = p` (from `hybridAction_one`) and
  `act g (act h p) = act (g*h) p` (from `hybridAction_comp`, no inversion
  needed — the orientation matches directly).
* The invariance hypothesis `hActInv h : Measure.map (act h) muZ = muZ` for
  `muZ := P.map (fun ω => (X ω, Y ω))` is *exactly* the conclusion of
  `hybridAction_law_invariant` at `h`, after rewriting
  `fun ω => (X ω, hybridAction (Y ω) h) = act h ∘ (fun ω => (X ω, Y ω))` and
  pushing through `Measure.map_map`.
So the exact hybrid theorem is a genuinely short composition once the three
generic lemmas exist — no new analytic content, matching the plan's claim.

## Roadmap
* `HybridElt.instMeasurableSpace`, `.instMeasurableSingletonClass` — discrete
  measurable-space structure needed to instantiate `finiteHaar (HybridElt M q)` — ✔
* `hybridMCAct`, `hybridMCStat` — the joint action/statistic pair for `groupAllStats` — ✔
* `hybridMCPValue_rand` — the Monte Carlo p-value, as `tuplePValue` of `groupAllStats` — ✔
* `hybridBlockSpatial_calibration` — **the headline theorem** (abstract `hYinv` version) — ✔
* `hybridBlockSpatial_calibration_of_perm_shift_invariant` — the paper-assumption corollary — ✔
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.Spatial.ExchangeableTupleTieRobust
import SteinGate.Spatial.HybridBlockSpatialAction
import SteinGate.Spatial.HybridBlockSpatialInvariance
import SteinGate.Spatial.FiniteGroupMonteCarlo

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

variable {M q ell : ℕ} {γ : Type*} [MeasurableSpace γ]

/-! ### Discrete measurable-space structure on `HybridElt M q` -/

instance HybridElt.instMeasurableSpace : MeasurableSpace (HybridElt M q) := ⊤

instance HybridElt.instMeasurableSingletonClass :
    MeasurableSingletonClass (HybridElt M q) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance HybridElt.instNonempty : Nonempty (HybridElt M q) := ⟨1⟩

/-! ### The joint action and statistic -/

variable {XData : Type*} [MeasurableSpace XData]

/-- The hybrid action lifted to the joint `(X, Y)` space, fixing `X`. -/
noncomputable def hybridMCAct (h : HybridElt M q) (p : XData × BlockField M q ell γ) :
    XData × BlockField M q ell γ :=
  (p.1, hybridAction p.2 h)

/-- The statistic `Ψ` viewed as a function of the joint `(X, Y)` pair. -/
noncomputable def hybridMCStat (Psi : XData → BlockField M q ell γ → ℝ)
    (p : XData × BlockField M q ell γ) : ℝ :=
  Psi p.1 p.2

omit [MeasurableSpace γ] [MeasurableSpace XData] in
theorem hybridMCAct_one (p : XData × BlockField M q ell γ) :
    hybridMCAct (M := M) (q := q) (ell := ell) (γ := γ) 1 p = p := by
  unfold hybridMCAct
  rw [hybridAction_one]

omit [MeasurableSpace γ] [MeasurableSpace XData] in
theorem hybridMCAct_comp (g h : HybridElt M q) (p : XData × BlockField M q ell γ) :
    hybridMCAct g (hybridMCAct h p) = hybridMCAct (g * h) p := by
  unfold hybridMCAct
  rw [hybridAction_comp]

theorem hybridMCAct_measurable [Fact (0 < M)] (h : HybridElt M q) :
    Measurable (hybridMCAct (XData := XData) (M := M) (q := q) (ell := ell) (γ := γ) h) :=
  measurable_fst.prodMk ((hybridAction_measurable (M := M) (q := q) (ell := ell) (γ := γ) h).comp
    measurable_snd)

/-- The finite-group Monte Carlo p-value for the hybrid action, lifted to a
probability space: at each `ω`, adjoin the observed statistic
`Ψ(X(ω), Y(ω))` to the `B` Monte Carlo replicates `Ψ(X(ω), hybridAction Y(ω) (Hs b ω))`
and take the raw exceedance-count p-value of coordinate `0`. -/
noncomputable def hybridMCPValue_rand {Ω : Type*} {B : ℕ}
    (Psi : XData → BlockField M q ell γ → ℝ)
    (X : Ω → XData) (Y : Ω → BlockField M q ell γ) (Hs : Fin B → Ω → HybridElt M q) (ω : Ω) : ℝ :=
  tuplePValue (fun j ω' => groupAllStats hybridMCAct (hybridMCStat Psi)
    (X ω', Y ω') (fun b => Hs b ω') j) 0 ω

/-! ### The headline theorem -/

/-- **Exact hybrid block-spatial randomization calibration (abstract
invariant-law version).** If `X ⊥ Y`, `Y`'s law is `hybridAction`-invariant
under every `h : HybridElt M q`, and the sampled group elements `Hs` are
jointly independent of `(X,Y)` and each uniform on `HybridElt M q`, then the
raw exceedance-count Monte Carlo p-value satisfies `P(p ≤ a) ≤ a` for any
measurable statistic `Ψ` — no no-ties hypothesis. -/
theorem hybridBlockSpatial_calibration [Fact (0 < M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Psi : XData → BlockField M q ell γ → ℝ)
    (hPsi_meas : Measurable (fun p : XData × BlockField M q ell γ => Psi p.1 p.2))
    (X : Ω → XData) (Y : Ω → BlockField M q ell γ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ h : HybridElt M q, P.map (fun ω => hybridAction (Y ω) h) = P.map Y)
    {B : ℕ} (hBpos : 0 < B) (Hs : Fin B → Ω → HybridElt M q)
    (hJoint : MeasurePreserving (fun ω => ((X ω, Y ω), fun b => Hs b ω)) P
      ((P.map (fun ω => (X ω, Y ω))).prod
        (Measure.pi fun _ : Fin B => finiteHaar (HybridElt M q))))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a} ≤ ENNReal.ofReal a := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, (Nat.succ_pred_eq_of_pos hBpos).symm⟩
  set muZ : Measure (XData × BlockField M q ell γ) := P.map (fun ω => (X ω, Y ω)) with hmuZ_def
  have hZ0meas : Measurable (fun ω => (X ω, Y ω)) := hXmeas.prodMk hYmeas
  have : IsProbabilityMeasure muZ := by
    rw [hmuZ_def]
    exact Measure.isProbabilityMeasure_map hZ0meas.aemeasurable
  -- `hActInv`: from `hybridAction_law_invariant`.
  have hActInv : ∀ h : HybridElt M q, Measure.map (hybridMCAct h) muZ = muZ := by
    intro h
    have hlaw := hybridAction_law_invariant X Y hXmeas hYmeas hindep hYinv h
    have hfun_eq : (fun ω => (X ω, hybridAction (Y ω) h)) =
        hybridMCAct h ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hfun_eq, ← Measure.map_map (hybridMCAct_measurable h) hZ0meas] at hlaw
    exact hlaw
  -- Instantiate `groupAllStats_exch_swap`.
  have hExch := groupAllStats_exch_swap hybridMCAct (hybridMCStat Psi)
    hybridMCAct_measurable hybridMCAct_one hybridMCAct_comp
    (hstat_meas := hPsi_meas) hActInv hBpos (fun ω => (X ω, Y ω)) Hs hJoint
  -- Measurability of the tuple.
  set T : Fin (m + 2) → Ω → ℝ :=
    fun j ω => groupAllStats hybridMCAct (hybridMCStat Psi) (X ω, Y ω) (fun b => Hs b ω) j
  have hTmeas : ∀ j, Measurable (T j) := by
    intro j
    have hmeas1 : Measurable (groupAllStatsFromData hybridMCAct (hybridMCStat Psi) (m := m)) :=
      measurable_groupAllStatsFromData hybridMCAct (hybridMCStat Psi) hPsi_meas hybridMCAct_measurable
    have hT_eq : T = fun j ω => groupAllStatsFromData hybridMCAct (hybridMCStat Psi) (m := m)
        ((X ω, Y ω), fun b : Fin (m + 1) => Hs b ω) j := by
      funext j ω
      rfl
    rw [hT_eq]
    exact (measurable_pi_apply j).comp (hmeas1.comp hJoint.measurable)
  have hSwap : ∀ i : Fin (m + 2),
      P.map (fun ω j => T j ω) = P.map (fun ω j => T (Equiv.swap 0 i j) ω) :=
    hExch
  exact tuplePValue_size_control_of_swap_invariant T hTmeas hSwap a ha0 ha1

/-- **Exact hybrid block-spatial randomization calibration (paper-assumption
version).** The same conclusion with the abstract `hYinv` hypothesis replaced
by the two primitive symmetries of `Y`'s law: invariance under every pure
block permutation and under every coordinatewise spatial shift. -/
theorem hybridBlockSpatial_calibration_of_perm_shift_invariant [Fact (0 < M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Psi : XData → BlockField M q ell γ → ℝ)
    (hPsi_meas : Measurable (fun p : XData × BlockField M q ell γ => Psi p.1 p.2))
    (X : Ω → XData) (Y : Ω → BlockField M q ell γ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hPermInv : ∀ π : Equiv.Perm (Fin q),
      Measure.map (fun y => permuteBlocks y π) (P.map Y) = P.map Y)
    (hShiftInv : ∀ v : Fin q → SpatialShift M,
      Measure.map (fun y => shiftBlocks y v) (P.map Y) = P.map Y)
    {B : ℕ} (hBpos : 0 < B) (Hs : Fin B → Ω → HybridElt M q)
    (hJoint : MeasurePreserving (fun ω => ((X ω, Y ω), fun b => Hs b ω)) P
      ((P.map (fun ω => (X ω, Y ω))).prod
        (Measure.pi fun _ : Fin B => finiteHaar (HybridElt M q))))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a} ≤ ENNReal.ofReal a := by
  apply hybridBlockSpatial_calibration Psi hPsi_meas X Y hXmeas hYmeas hindep
  · intro h'
    have hlaw := hybridAction_law_invariant_of_perm_shift_invariant X Y hXmeas hYmeas hindep
      hPermInv hShiftInv h'
    have hZ0meas : Measurable (fun ω => (X ω, Y ω)) := hXmeas.prodMk hYmeas
    have hZ0meas' : Measurable (fun ω => (X ω, hybridAction (Y ω) h')) :=
      hXmeas.prodMk ((hybridAction_measurable (M := M) (q := q) (ell := ell) (γ := γ) h').comp
        hYmeas)
    have hproj := congrArg (Measure.map (fun p : XData × BlockField M q ell γ => p.2)) hlaw
    rw [Measure.map_map measurable_snd hZ0meas', Measure.map_map measurable_snd hZ0meas] at hproj
    exact hproj
  · exact hBpos
  · exact hJoint
  · exact ha0
  · exact ha1

end SteinGate
