/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Cyclic-block calibration (day-block calibration, Theorem 5.1)

Plan-id: SB-SAC-B18 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Standalone corollary instantiating Theorem 5.1 (exact cyclic-block
calibration) from the day-block calibration technical note's abstract machinery.
Theorem 4.1 (`BlockPermutationInvariance.lean` + `BlockPermutationRankUniformity.lean`)
uses the full raw-block permutation group `G := Equiv.Perm (Fin q)`; Theorem 5.1
restricts to the strictly weaker, more practically attainable symmetry of CYCLIC
rotation of the `q` day-blocks, `G := Multiplicative (Fin q)` (order `q`, not `q!`).

**Why a fresh action instead of reusing `blockAction`?** `blockAction`
(`BlockPermutationInvariance.lean`) is defined directly on `Equiv.Perm (Fin q)`, not on
an abstract group acting through a homomorphism into `Equiv.Perm (Fin q)`. Rather than
route through a group-hom embedding `Multiplicative (Fin q) →* Equiv.Perm (Fin q)` (the
image of which — cyclic rotations — would need its own action lemmas re-derived anyway),
this file builds the cyclic rotation action `cyclicBlockAction` directly on
`Fin q → β`, using `Fin q`'s `AddCommGroup` structure (`[NeZero q]`) via
`Multiplicative (Fin q)`. This is both simpler and mirrors `ToroidalShiftBootstrap.lean`'s
"shift" philosophy more closely than a permutation-subgroup detour would.

**Content.**
1. `cyclicBlockAction`, `cyclicBlockAction_one`, `cyclicBlockAction_comp` — the cyclic
   rotation action of `Multiplicative (Fin q)` on `Fin q → β`, direct analogues of
   `blockAction`/`blockAction_one`/`blockAction_comp`.
2. `cyclicBlockPermStat` — the cyclic-block statistic family, analogue of
   `blockPermStat`.
3. `cyclicBlockAction_law_invariant` — the pairwise law-invariance lemma, a direct
   mirror of `blockAction_law_invariant`'s proof.
4. `cyclicBlockPermStat_tuple_law_invariant` — **the step this file adds beyond a bare
   instantiation.** Lifts the pairwise law-invariance of step 3 to the FULL-TUPLE
   invariance `h_exch` that `groupPermPValue_size_control` needs, via the identity
   `cyclicBlockAction (cyclicBlockAction Y τ) i = cyclicBlockAction Y (i * τ)
   = cyclicBlockAction Y (τ * i)` (using commutativity of `Multiplicative (Fin q)`) and
   pushing the pairwise law-invariance through the deterministic map
   `Ψ (x, y) := (i ↦ Rbase x (cyclicBlockAction y i))` via `Measure.map_map`. Note this
   `mul_comm`-based route is specific to the ABELIAN cyclic group — it does not
   generalize to Theorem 4.1's non-abelian `Equiv.Perm (Fin q)`. The analogous step for
   the full permutation group is done in `BlockPermutationSizeControl.lean` via a
   different technique (inverse reindexing, `Ψ σ := Φ σ⁻¹`, needing no commutativity)
   — see that file's docstring for why the two cases need different fixes.
5. `cyclic_block_calibration_size_control` — **Theorem 5.1, fully assembled**: exact
   size control `P(pval ≤ a) ≤ a` for the cyclic-block calibration test, obtained by
   feeding the derived `h_exch` into `groupPermPValue_size_control`
   (`BlockPermutationRankUniformity.lean`) with `G := Multiplicative (Fin q)`. No new
   combinatorics are needed here — `rank_uniform_of_group_exchangeable` and
   `groupPermPValue_size_control` are already generic over any finite group.
-/
import Mathlib
import SteinGate.Spatial.BlockPermutationInvariance
import SteinGate.Spatial.BlockPermutationRankUniformity

open MeasureTheory SteinGate ProbabilityTheory

namespace SteinGate

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {q : ℕ} [NeZero q]

/-- The cyclic rotation action of `Multiplicative (Fin q)` on `Y : Fin q → β`:
`(g_i Y)_j = Y_{j - i}`, the direct cyclic-group analogue of `blockAction`. -/
noncomputable def cyclicBlockAction (Y : Fin q → β) (i : Multiplicative (Fin q)) : Fin q → β :=
  Y ∘ (fun j => j - Multiplicative.toAdd i)

omit [MeasurableSpace β] in
theorem cyclicBlockAction_one (Y : Fin q → β) :
    cyclicBlockAction Y (1 : Multiplicative (Fin q)) = Y := by
  funext j
  show Y (j - Multiplicative.toAdd (1 : Multiplicative (Fin q))) = Y j
  simp

omit [MeasurableSpace β] in
/-- The action composes on the right: `g_{i'} (g_i Y) = g_{i'i} Y`. -/
theorem cyclicBlockAction_comp (Y : Fin q → β) (i i' : Multiplicative (Fin q)) :
    cyclicBlockAction (cyclicBlockAction Y i) i' = cyclicBlockAction Y (i' * i) := by
  funext j
  show Y ((j - Multiplicative.toAdd i') - Multiplicative.toAdd i)
    = Y (j - Multiplicative.toAdd (i' * i))
  congr 1
  rw [sub_sub, toAdd_mul]

/-- The cyclic-block statistic family: `R_ℓ(i) = Rbase X (g_i Y)`, analogue of
`blockPermStat`. -/
noncomputable def cyclicBlockPermStat (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (X : Fin q → α) (Y : Fin q → β) (i : Multiplicative (Fin q)) : ℝ :=
  Rbase X (cyclicBlockAction Y i)

omit [NeZero q] in
/-- **Pairwise law-invariance under cyclic rotation.** Direct mirror of
`blockAction_law_invariant`, for the cyclic action in place of the full permutation
action. -/
theorem cyclicBlockAction_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ i : Multiplicative (Fin q), P.map (fun ω => cyclicBlockAction (Y ω) i) = P.map Y)
    (τ : Multiplicative (Fin q)) :
    P.map (fun ω => (X ω, cyclicBlockAction (Y ω) τ)) = P.map (fun ω => (X ω, Y ω)) := by
  have hτ_meas : Measurable (fun y : Fin q → β => cyclicBlockAction y τ) :=
    Measurable.of_eval (fun j => measurable_pi_apply (j - Multiplicative.toAdd τ))
  have hindep' : IndepFun X (fun ω => cyclicBlockAction (Y ω) τ) P :=
    hindep.comp measurable_id hτ_meas
  have heq1 : Measure.map (fun ω => (X ω, cyclicBlockAction (Y ω) τ)) P
      = (Measure.map X P).prod (Measure.map (fun ω => cyclicBlockAction (Y ω) τ) P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable
      (hτ_meas.comp hYmeas).aemeasurable).mp hindep'
  have heq2 : Measure.map (fun ω => (X ω, Y ω)) P = (Measure.map X P).prod (Measure.map Y P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable hYmeas.aemeasurable).mp hindep
  rw [heq1, heq2, hYinv τ]

/-- **Full-tuple law-invariance, lifted from the pairwise form.** This is the step
needed to turn `cyclicBlockAction_law_invariant`'s pairwise statement into the shape
`groupPermPValue_size_control` requires: invariance of the joint law of the WHOLE
statistic family `i ↦ cyclicBlockPermStat Rbase X Y i`, not just of a single translate.
Proved by pushing the pairwise law-invariance through the deterministic map
`Ψ (x, y) := (i ↦ Rbase x (cyclicBlockAction y i))` via `Measure.map_map`, using
`cyclicBlockAction_comp` plus commutativity of `Multiplicative (Fin q)` to match
`cyclicBlockAction (cyclicBlockAction Y τ) i` with `cyclicBlockAction Y (τ * i)`. -/
theorem cyclicBlockPermStat_tuple_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ i : Multiplicative (Fin q), P.map (fun ω => cyclicBlockAction (Y ω) i) = P.map Y)
    (τ : Multiplicative (Fin q)) :
    P.map (fun ω i => cyclicBlockPermStat Rbase (X ω) (Y ω) i)
      = P.map (fun ω i => cyclicBlockPermStat Rbase (X ω) (Y ω) (τ * i)) := by
  set Ψ : (Fin q → α) × (Fin q → β) → (Multiplicative (Fin q) → ℝ) :=
    fun p i => Rbase p.1 (cyclicBlockAction p.2 i) with hΨdef
  have hΨmeas : Measurable Ψ := by
    apply measurable_pi_lambda
    intro i
    have hrewrite : (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (cyclicBlockAction p.2 i))
        = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
          (fun p : (Fin q → α) × (Fin q → β) => (p.1, cyclicBlockAction p.2 i)) := rfl
    rw [hrewrite]
    refine hRbase_meas.comp (Measurable.prodMk measurable_fst ?_)
    exact (Measurable.of_eval (fun j => measurable_pi_apply (j - Multiplicative.toAdd i))).comp
      measurable_snd
  have hτ_meas : Measurable (fun y : Fin q → β => cyclicBlockAction y τ) :=
    Measurable.of_eval (fun j => measurable_pi_apply (j - Multiplicative.toAdd τ))
  have hpair_meas : Measurable (fun ω => (X ω, cyclicBlockAction (Y ω) τ)) :=
    hXmeas.prodMk (hτ_meas.comp hYmeas)
  have heq1 : Measure.map Ψ (Measure.map (fun ω => (X ω, cyclicBlockAction (Y ω) τ)) P)
      = P.map (fun ω i => cyclicBlockPermStat Rbase (X ω) (Y ω) (τ * i)) := by
    rw [Measure.map_map hΨmeas hpair_meas]
    congr 1
    funext ω i
    show Rbase (X ω) (cyclicBlockAction (cyclicBlockAction (Y ω) τ) i)
      = cyclicBlockPermStat Rbase (X ω) (Y ω) (τ * i)
    rw [cyclicBlockAction_comp, mul_comm]
    rfl
  have heq2 : Measure.map Ψ (Measure.map (fun ω => (X ω, Y ω)) P)
      = P.map (fun ω i => cyclicBlockPermStat Rbase (X ω) (Y ω) i) :=
    Measure.map_map hΨmeas (hXmeas.prodMk hYmeas)
  have hstep := congrArg (Measure.map Ψ)
    (cyclicBlockAction_law_invariant X Y hXmeas hYmeas hindep hYinv τ)
  rw [heq1, heq2] at hstep
  exact hstep.symm

/-- **Theorem 5.1, assembled: exact size control for cyclic-block calibration.**
Instantiates `groupPermPValue_size_control` (`BlockPermutationRankUniformity.lean`)
with `G := Multiplicative (Fin q)` acting via `cyclicBlockAction` — the cyclic-rotation
subgroup, as opposed to Theorem 4.1's full `Equiv.Perm (Fin q)`. Unlike the corollary
assembly note for Theorem 4.1, here the `h_exch` hypothesis of
`groupPermPValue_size_control` is fully *derived*, not merely assumed, from the pairwise
law-invariance `hYinv` via `cyclicBlockPermStat_tuple_law_invariant`. -/
theorem cyclic_block_calibration_size_control
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Rbase : (Fin q → α) → (Fin q → β) → ℝ)
    (hRbase_meas : Measurable (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2))
    (X : Ω → Fin q → α) (Y : Ω → Fin q → β)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ i : Multiplicative (Fin q), P.map (fun ω => cyclicBlockAction (Y ω) i) = P.map Y)
    (h_no_ties : ∀ᵐ ω ∂P, ∀ i₁ i₂ : Multiplicative (Fin q), i₁ ≠ i₂ →
      cyclicBlockPermStat Rbase (X ω) (Y ω) i₁ ≠ cyclicBlockPermStat Rbase (X ω) (Y ω) i₂)
    (a : ℝ) (hapos : 0 < a) (halt1 : a < 1) :
    P {ω | groupPermPValue (fun i ω => cyclicBlockPermStat Rbase (X ω) (Y ω) i) ω ≤ a}
      ≤ ENNReal.ofReal a := by
  set Φ : Multiplicative (Fin q) → Ω → ℝ := fun i ω => cyclicBlockPermStat Rbase (X ω) (Y ω) i
    with hΦdef
  have hΦmeas : ∀ i, Measurable (Φ i) := by
    intro i
    have hrewrite : Φ i = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (cyclicBlockAction p.2 i))
        ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hrewrite]
    refine Measurable.comp ?_ (hXmeas.prodMk hYmeas)
    have hrw2 : (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 (cyclicBlockAction p.2 i))
        = (fun p : (Fin q → α) × (Fin q → β) => Rbase p.1 p.2) ∘
          (fun p : (Fin q → α) × (Fin q → β) => (p.1, cyclicBlockAction p.2 i)) := rfl
    rw [hrw2]
    refine hRbase_meas.comp (Measurable.prodMk measurable_fst ?_)
    exact (Measurable.of_eval (fun j => measurable_pi_apply (j - Multiplicative.toAdd i))).comp
      measurable_snd
  have h_exch : ∀ τ : Multiplicative (Fin q),
      P.map (fun ω i => Φ i ω) = P.map (fun ω i => Φ (τ * i) ω) :=
    cyclicBlockPermStat_tuple_law_invariant Rbase hRbase_meas X Y hXmeas hYmeas hindep hYinv
  exact groupPermPValue_size_control Φ hΦmeas h_exch h_no_ties a hapos halt1

end SteinGate
