/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Coupling transfer for hybrid block-spatial randomization size control

Plan-id: SB-SAC-HYBRID-8 (hybrid block-spatial randomization plan, Phase VIII)

**Purpose.** Lift the *exact* calibration theorem
(`hybridBlockSpatial_calibration`, Phase V) to an *approximate* calibration
bound `P(p ≤ a) ≤ a + eps` for a field `Y` that is only close — up to a
coupling failure event of probability at most `eps` — to a coupled field
`Ytilde` whose law is exactly `hybridAction`-invariant. This is the generic
coupling-transfer step of the paper's hybrid block-spatial randomization route:
the transfer itself carries **no** analytic content (no mixing coefficients,
no `κ_time`); the approximation quality lives entirely in the failure
probability `eps` supplied by the user.

**Phase 0.5 math re-derivation.** Let `p(ω) := hybridMCPValue_rand Psi X Y Hs ω`
and `p̃(ω) := hybridMCPValue_rand Psi X Ytilde Hs ω`. Both are deterministic
functions of the data tuple `(X ω, Y ω, (Hs b ω)_b)` / `(X ω, Ytilde ω, ...)`
— `hybridMCPValue_rand_congr_of_eq` makes this precise: `Y ω = Ytilde ω` forces
`p ω = p̃ ω`. Hence on the success event `{Y = Ytilde}` the p-values coincide
and `{p ≤ a} ⊆ {p̃ ≤ a} ∪ {Y ≠ Ytilde}`. Applying monotonicity of the measure,
`measure_union_le`, the exact bound on `p̃`, and the coupling failure bound
gives `P(p ≤ a) ≤ a + eps`. The full theorem is a composition of Phase V with
this transfer (`hybridBlockSpatial_approximate_calibration`).

## Roadmap
* `BlockCouplingWitness` — the coupling witness: invariant law of `Ytilde`
  (`coupledLawInvariant`), measurable failure event (`failureMeasurable`)
  with probability at most `eps` (`failureBound`) — ✔
* `hybridMCPValue_rand_congr_of_eq` — the p-value at `ω` depends on the field
  only through its value at `ω` — ✔
* `hybrid_size_control_of_coupling` — **the transfer theorem**:
  exact bound for `Ytilde` + witness ⟹ `P(p ≤ a) ≤ a + eps` for `Y` — ✔
* `hybridBlockSpatial_approximate_calibration` — Phase V + transfer corollary,
  the paper-facing approximate calibration statement — ✔
-/
import Mathlib
import SteinGate.Spatial.HybridBlockSpatialCalibration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

variable {M q ell : ℕ} {γ : Type*} [MeasurableSpace γ]
variable {XData : Type*} [MeasurableSpace XData]

/-- **Block coupling witness.** Bundles the data needed to transfer exact size
control from a coupled field `Ytilde` to the observed field `Y`:
`coupledLawInvariant` — the law of the coupled field is invariant under every
hybrid action (this is exactly the hypothesis consumed by
`hybridBlockSpatial_calibration`); `failureMeasurable` — the coupling failure
event `{Y ≠ Ytilde}` is measurable; `failureBound` — its probability is at
most `eps`. The transfer theorem itself only consumes `failureBound`; the law
invariance is what makes the exact calibration of the coupled p-value
available in applications. -/
structure BlockCouplingWitness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → BlockField M q ell γ) (Ytilde : Ω → BlockField M q ell γ)
    (eps : ℝ≥0∞) : Prop where
  coupledLawInvariant : ∀ h : HybridElt M q,
    P.map (fun ω => hybridAction (Ytilde ω) h) = P.map Ytilde
  failureMeasurable : MeasurableSet {ω : Ω | Y ω ≠ Ytilde ω}
  failureBound : P {ω : Ω | Y ω ≠ Ytilde ω} ≤ eps

omit [MeasurableSpace γ] [MeasurableSpace XData] in
/-- The randomized hybrid p-value at `ω` depends on the field only through its
value at `ω`: if two fields agree at `ω`, the p-values computed from them at
`ω` agree. This is the deterministic-statistic step of the coupling transfer:
`X`, `Hs`, and the field at `ω` determine `hybridMCPValue_rand Psi X · Hs ω`
completely. -/
theorem hybridMCPValue_rand_congr_of_eq {Ω : Type*} {B : ℕ}
    (Psi : XData → BlockField M q ell γ → ℝ)
    (X : Ω → XData) (Y Y' : Ω → BlockField M q ell γ) (Hs : Fin B → Ω → HybridElt M q)
    (ω : Ω) (hEq : Y ω = Y' ω) :
    hybridMCPValue_rand Psi X Y Hs ω = hybridMCPValue_rand Psi X Y' Hs ω := by
  unfold hybridMCPValue_rand tuplePValue tupleUpperRank
  congr
  funext j
  change groupAllStats hybridMCAct (hybridMCStat Psi) (X ω, Y ω) (fun b => Hs b ω) j =
    groupAllStats hybridMCAct (hybridMCStat Psi) (X ω, Y' ω) (fun b => Hs b ω) j
  rw [hEq]

omit [MeasurableSpace XData] in
/-- **Coupling transfer for hybrid p-value size control.** If the coupled
field `Ytilde` yields an exactly calibrated p-value — `hExact`, obtained in
applications from `hybridBlockSpatial_calibration` — and `Y` is coupled to
`Ytilde` with failure probability at most `eps` (`hc.failureBound`), then the
p-value computed from the observed field `Y` is conservative up to the
additive slack `eps`. No measurability of the p-value sets is needed:
monotonicity and subadditivity of the measure hold on arbitrary sets. -/
theorem hybrid_size_control_of_coupling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
    (Psi : XData → BlockField M q ell γ → ℝ)
    (X : Ω → XData) (Y Ytilde : Ω → BlockField M q ell γ) (Hs : Fin B → Ω → HybridElt M q)
    (eps : ℝ≥0∞) (hc : BlockCouplingWitness P Y Ytilde eps)
    (a : ℝ) (hExact : P {ω | hybridMCPValue_rand Psi X Ytilde Hs ω ≤ a} ≤ ENNReal.ofReal a) :
    P {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a} ≤ ENNReal.ofReal a + eps := by
  have hsubset :
      {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a} ⊆
        {ω | hybridMCPValue_rand Psi X Ytilde Hs ω ≤ a} ∪ {ω : Ω | Y ω ≠ Ytilde ω} := by
    intro ω hω
    by_cases hEq : Y ω = Ytilde ω
    · left
      simpa [hybridMCPValue_rand_congr_of_eq Psi X Y Ytilde Hs ω hEq] using hω
    · right
      exact hEq
  calc
    P {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a}
        ≤ P ({ω | hybridMCPValue_rand Psi X Ytilde Hs ω ≤ a} ∪ {ω : Ω | Y ω ≠ Ytilde ω}) :=
          measure_mono hsubset
    _ ≤ P {ω | hybridMCPValue_rand Psi X Ytilde Hs ω ≤ a} + P {ω : Ω | Y ω ≠ Ytilde ω} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal a + eps := by
          exact add_le_add hExact hc.failureBound

/-- **Approximate hybrid block-spatial randomization calibration.** Composes
the exact calibration theorem (Phase V) with the coupling transfer: if the
coupled field `Ytilde` satisfies the exact calibration hypotheses — `X` and
`Ytilde` independent, `Hs` jointly independent of `(X, Ytilde)` and uniform on
`HybridElt M q`, and the law of `Ytilde` invariant under every hybrid action
(the latter from `hc.coupledLawInvariant`) — then the p-value of the observed
field `Y` satisfies `P(p ≤ a) ≤ a + eps`. This is the paper-facing statement
of the hybrid block-spatial randomization route: the honest approximate
calibration bound carries the coupling slack `eps` additively. -/
theorem hybridBlockSpatial_approximate_calibration [Fact (0 < M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Psi : XData → BlockField M q ell γ → ℝ)
    (hPsi_meas : Measurable (fun p : XData × BlockField M q ell γ => Psi p.1 p.2))
    (X : Ω → XData) (Y Ytilde : Ω → BlockField M q ell γ)
    (hXmeas : Measurable X) (hYtilde_meas : Measurable Ytilde)
    (hindep : IndepFun X Ytilde P)
    {B : ℕ} (hBpos : 0 < B) (Hs : Fin B → Ω → HybridElt M q)
    (hJoint : MeasurePreserving (fun ω => ((X ω, Ytilde ω), fun b => Hs b ω)) P
      ((P.map (fun ω => (X ω, Ytilde ω))).prod
        (Measure.pi fun _ : Fin B => finiteHaar (HybridElt M q))))
    (eps : ℝ≥0∞) (hc : BlockCouplingWitness P Y Ytilde eps)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | hybridMCPValue_rand Psi X Y Hs ω ≤ a} ≤ ENNReal.ofReal a + eps := by
  apply hybrid_size_control_of_coupling (Psi := Psi) (X := X) (Y := Y) (Ytilde := Ytilde)
    (Hs := Hs) (eps := eps) (a := a) hc
  exact hybridBlockSpatial_calibration Psi hPsi_meas X Ytilde hXmeas hYtilde_meas hindep
    hc.coupledLawInvariant hBpos Hs hJoint a ha0 ha1

end SteinGate
