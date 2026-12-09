/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-CI-2: the exact finite-sample stratified permutation test

**Purpose.** `CvM/ConditionalIndependenceCvM.lean` defines the stratified (conditional)
independence statistic `conditionalBkrStat X Y = ∑ z, bkrStat (X z) (Y z)` but claims no
calibration. This file supplies the exact finite-sample calibration: the **within-stratum
permutation test**. For the finite group

`StratPerm σ n = (z : σ) → Equiv.Perm (Fin n)`

(one permutation of the `n` sample indices per stratum, pointwise multiplication), the
statistic's orbit is

`conditionalPermStat X Y π = conditionalBkrStat X (permY Y π)`,
`permY Y π z i = Y z (π z i)`

— each stratum's `Y`-sample is re-indexed by its own permutation, `X` is held fixed. The
p-value is the ordinary orbit rank p-value `groupPermPValue` of
`Spatial/GenericGroupRandomizationTest.lean`, so this file is a *concrete instantiation* of
the shared engine: it contributes the statistic's measurability, the group action's
law-invariance, and the resulting size-control theorem, and nothing about the engine itself.

**Why the index inversion `π ↦ π⁻¹`.** The engine
`groupPermPValue_size_control_unconditional` takes as hypothesis the joint law-invariance of
the family `σ ↦ (Φ σ⁻¹, U σ⁻¹)` under left translation `σ ↦ τ * σ` of the index. For the raw
family `π ↦ conditionalPermStat X Y π` this asks for invariance of `σ ↦ Y_{σ⁻¹}` under left
translation, which in terms of the permutation index `ρ = σ⁻¹` is a *right* translation
`ρ ↦ ρ τ⁻¹` of the family `ρ ↦ Y_ρ`. A single re-indexing of the whole `Y` field by a fixed
permutation family (`Y ↦ permY Y τ`) produces a *left* translation of that index
(`Y_{τσ} = permY (permY Y τ) σ`), not a right one, so it does not discharge the raw
hypothesis. Feeding the engine the inverse-indexed family

`Φ π ω = conditionalPermStat (X ω) (Y ω) (π⁻¹)`

converts the requirement into exactly that implementable left translation
(`Φ σ⁻¹ = conditionalBkrStat X (Y_σ)`), and the raw p-value is recovered at the end from
`rankOfElt_inv_reindex` (`rankOfElt (fun σ => Φ σ⁻¹) 1 ω = rankOfElt Φ 1 ω`): re-indexing a
finite family by `π ↦ π⁻¹` is a bijection of `StratPerm σ n`, hence leaves the orbit rank —
and therefore the p-value — unchanged. So the theorem certifies the p-value of the *raw*
statistic.

**The named null.** `hYinv : ∀ π, P.map (fun ω => permY (Y ω) π) = P.map Y` is
*within-stratum exchangeability of `Y`*: each stratum's `Y`-sample is exchangeable in the
sample index, jointly across strata. This is exactly the hypothesis a permutation test needs,
and it is what an iid-within-strata model gives. It is taken here as the **named null**, not
derived from a primitive iid hypothesis: the library has no iid-sample exchangeability lemma
for a `Fin n → Unit → ℝ` array, and deriving one is separate measure-theoretic bookkeeping
with no bearing on the calibration argument. The companion hypotheses are `X ⟂ Y` (the two
fields are independent, stratum-wise) and independence of the auxiliary tie-breaker `U` from
`(X, Y)`.

**Tie-breaking.** As in `Spatial/BlockPermutationTieRobust.lean`, `U : StratPerm σ n → Ω → ℝ`
is an *auxiliary* randomization supplied by the analyst (e.g. iid `Uniform(0,1)` draws
indexed by the group), not part of the data; it is a.s. pairwise distinct, independent of
`(X, Y)`, and exchangeable in its index. No distinctness of the statistic's own orbit values
is assumed, so the theorem certifies the raw p-value.

**Content.**

1. `permY_one`, `permY_mul` — `permY` is a right action of `StratPerm σ n`.
2. `measurable_permY`, `pullback_stratum`, `measurable_bkrStat_unit_pair`,
   `measurable_conditionalBkrStat`, `measurable_conditionalPermStat` — measurability of the
   statistic in the data and in `ω`.
3. `pair_permY_law_invariant` — `(X, permY Y π) =ᵈ (X, Y)` from `X ⟂ Y` and `hYinv`.
4. `inv_tuple_law`, `inv_tuple_reindex_law` — the inverted tie-breaker tuple is exchangeable.
5. `data_permY_law_invariant` — joint law-invariance of `((X, permY Y τ), U ∘ (τ ·)⁻¹)`.
6. `conditionalPermStatU_inv_perm_law` — **the engine's `h_exch_inv`** for the
   inverse-indexed statistic family.
7. `groupPermPValue_conditionalPermStat_inv` — the p-value is unchanged by `π ↦ π⁻¹`.
8. `conditionalIndependencePermTest_size_control` — **the headline**: exact size control.
9. `conditionalPermRejectionRule`, `measurableSet_conditionalPermRejectionRule`,
   `measurableSet_conditionalPermPValue_le` — the rejection rule and its measurability.
10. `map_comp_eq_of_map_eq`, `measurable_rankOfElt` — the two generic glue lemmas used by
    the assembly (push a law equality along a fixed measurable map; measurability of the
    orbit rank).

## Roadmap

- ✔ `permY_one`, `permY_mul`
- ✔ measurability of `bkrStat` / `conditionalBkrStat` / `conditionalPermStat`
- ✔ `pair_permY_law_invariant` (null glue)
- ✔ `data_permY_law_invariant`, `conditionalPermStatU_inv_perm_law` (`h_exch_inv`)
- ✔ `conditionalIndependencePermTest_size_control`
- ✔ rejection rule and its measurability
- ⏳ derivation of `hYinv` from a primitive iid-within-strata hypothesis
- ✗ the conditional CvM limit law (not claimed here; the calibration is exact and finite-`n`)
-/

import Mathlib
import SteinGate.CvM.ConditionalIndependenceCvM
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.GenericGroupRandomizationTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ## The data shape, the group, and the action -/

/-- The `Y` field over the strata: one real-valued sample of size `n` per stratum, indexed by
the trivial `Unit` auxiliary coordinate (the shape `conditionalBkrStat` expects). -/
abbrev StratField (σ : Type*) (n : ℕ) := σ → Fin n → Unit → ℝ

/-- **The finite group of stratum-wise sample permutations**: one permutation of the `n`
sample indices per stratum. `Fintype`, `Group`, and `DecidableEq` all come from the
pointwise Pi instances (the `Fintype` instance needs `[DecidableEq σ]`, as usual for Pi
types). -/
abbrev StratPerm (σ : Type*) (n : ℕ) := (z : σ) → Equiv.Perm (Fin n)

/-- **`bkrStat` is measurable in the pair of sample fields** at the trivial `ω`-index.
Every ingredient of the raw definition is a finite sum of products of indicators of
half-spaces `{p | p.1 a () ≤ p.1 k ()}`. -/
theorem measurable_bkrStat_unit_pair (ι : Type*) [Fintype ι] (s : Finset ι) :
    Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) => bkrStat p.1 p.2 s ()) := by
  have hind1 : ∀ a k : ι, Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      (if p.1 a () ≤ p.1 k () then (1 : ℝ) else 0)) := by
    intro a k
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le
      ((measurable_pi_apply ()).comp ((measurable_pi_apply a).comp measurable_fst))
      ((measurable_pi_apply ()).comp ((measurable_pi_apply k).comp measurable_fst))
  have hind2 : ∀ a k : ι, Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      (if p.2 a () ≤ p.2 k () then (1 : ℝ) else 0)) := by
    intro a k
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le
      ((measurable_pi_apply ()).comp ((measurable_pi_apply a).comp measurable_snd))
      ((measurable_pi_apply ()).comp ((measurable_pi_apply k).comp measurable_snd))
  have hJ : ∀ k : ι, Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      jointEdf p.1 p.2 s (p.1 k ()) (p.2 k ()) ()) := by
    intro k
    unfold jointEdf
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      (hind1 a k).mul (hind2 a k))
  have hX : ∀ k : ι, Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      margEdfX p.1 s (p.1 k ()) ()) := by
    intro k
    unfold margEdfX
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ => hind1 a k)
  have hY' : ∀ k : ι, Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      margEdfY p.2 s (p.2 k ()) ()) := by
    intro k
    unfold margEdfY
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ => hind2 a k)
  unfold bkrStat
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  have hg : Measurable (fun p : (ι → Unit → ℝ) × (ι → Unit → ℝ) =>
      jointEdf p.1 p.2 s (p.1 k ()) (p.2 k ()) ()
        - margEdfX p.1 s (p.1 k ()) () * margEdfY p.2 s (p.2 k ()) ()) :=
    (hJ k).sub ((hX k).mul (hY' k))
  convert hg.mul hg using 1
  funext p
  simp [Pi.mul_apply, pow_two]

/-- **The orbit rank is measurable** for a measurable statistic family: it is a finite sum
of indicators `1{Φ 1 ω ≤ Φ σ ω}`. -/
theorem measurable_rankOfElt {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] (Φ : G → Ω → ℝ) (hΦ : ∀ σ, Measurable (Φ σ)) :
    Measurable (fun ω => (rankOfElt Φ 1 ω : ℝ)) := by
  have h : ∀ ω, (rankOfElt Φ 1 ω : ℝ) = ∑ σ : G, if Φ 1 ω ≤ Φ σ ω then (1 : ℝ) else 0 := by
    intro ω
    unfold rankOfElt
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp [ge_iff_le]
  simp only [h]
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact Measurable.ite (measurableSet_le (hΦ 1) (hΦ σ)) measurable_const measurable_const

/-- Pushing a law equality forward along a fixed measurable map. -/
theorem map_comp_eq_of_map_eq {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} {W W' : Ω → A} {Ξ : A → B}
    (hΞ : Measurable Ξ) (hW : Measurable W) (hW' : Measurable W')
    (h : P.map W = P.map W') :
    P.map (Ξ ∘ W) = P.map (Ξ ∘ W') := by
  rw [← Measure.map_map hΞ hW, ← Measure.map_map hΞ hW', h]

section Basic

variable {σ : Type*} [Fintype σ] {n : ℕ}

/-- **Re-index the `Y` field stratum-wise**: in stratum `z`, sample `i` is read from
position `π z i`. This is the raw right action of the permutation group on the data. -/
def permY (Y : StratField σ n) (π : StratPerm σ n) : StratField σ n :=
  fun z i => Y z (π z i)

omit [Fintype σ] in
@[simp]
theorem permY_one (Y : StratField σ n) : permY Y 1 = Y := by
  funext z i u
  rfl

omit [Fintype σ] in
/-- `permY` is a right action: re-indexing twice composes the permutation families. -/
theorem permY_mul (Y : StratField σ n) (π ρ : StratPerm σ n) :
    permY (permY Y π) ρ = permY Y (π * ρ) := by
  funext z i u
  simp [permY, Pi.mul_apply]

omit [Fintype σ] in
theorem measurable_permY (π : StratPerm σ n) :
    Measurable (fun Y : StratField σ n => permY Y π) :=
  Measurable.of_eval fun z => Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (measurable_pi_apply u).comp ((measurable_pi_apply (π z i)).comp (measurable_pi_apply z))

omit [Fintype σ] in
/-- Pull a measurable function of one stratum's sample pair back along the stratum
projection. -/
theorem pullback_stratum (z : σ) (F : (Fin n → Unit → ℝ) × (Fin n → Unit → ℝ) → ℝ)
    (hF : Measurable F) :
    Measurable (fun p : StratField σ n × StratField σ n => F (p.1 z, p.2 z)) :=
  hF.comp (((measurable_pi_apply z).comp measurable_fst).prodMk
    ((measurable_pi_apply z).comp measurable_snd))

/-- **`conditionalBkrStat` is measurable in the pair of data fields.** -/
theorem measurable_conditionalBkrStat :
    Measurable (fun p : StratField σ n × StratField σ n => conditionalBkrStat p.1 p.2) := by
  have hsum : (fun p : StratField σ n × StratField σ n => conditionalBkrStat p.1 p.2)
      = fun p => ∑ z : σ, bkrStat (p.1 z) (p.2 z) (Finset.univ : Finset (Fin n)) () := rfl
  rw [hsum]
  refine Finset.measurable_sum _ fun z _ => ?_
  exact pullback_stratum z (fun q : (Fin n → Unit → ℝ) × (Fin n → Unit → ℝ) =>
    bkrStat q.1 q.2 (Finset.univ : Finset (Fin n)) ())
    (measurable_bkrStat_unit_pair (Fin n) (Finset.univ : Finset (Fin n)))

/-- **Measurability in `ω`** of the stratified statistic, for a measurable data pair. -/
theorem measurable_conditionalBkrStat_comp {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → StratField σ n) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => conditionalBkrStat (X ω) (Y ω)) := by
  have hfun : (fun ω => conditionalBkrStat (X ω) (Y ω))
      = (fun p : StratField σ n × StratField σ n => conditionalBkrStat p.1 p.2)
        ∘ (fun ω => (X ω, Y ω)) := rfl
  rw [hfun]
  exact measurable_conditionalBkrStat.comp (hX.prodMk hY)

end Basic

section PermTest

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- **The permutation orbit of the stratified independence statistic.** `Y` is re-indexed
stratum-wise by `π`; `X` is held fixed. -/
noncomputable def conditionalPermStat (X Y : StratField σ n) (π : StratPerm σ n) : ℝ :=
  conditionalBkrStat X (permY Y π)

omit [DecidableEq σ] in
/-- **Measurability of the statistic in `ω`**, for a measurable data pair and any fixed
permutation family. -/
theorem measurable_conditionalPermStat {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → StratField σ n} (hX : Measurable X) (hY : Measurable Y)
    (π : StratPerm σ n) :
    Measurable (fun ω => conditionalPermStat (X ω) (Y ω) π) :=
  measurable_conditionalBkrStat_comp X (fun ω => permY (Y ω) π) hX
    ((measurable_permY π).comp hY)

/-! ## The null glue: `(X, permY Y π) =ᵈ (X, Y)` -/

omit [Fintype σ] [DecidableEq σ] in
/-- **Pair law-invariance under the sample re-indexing.** If `X ⟂ Y` and `Y` is
exchangeable under `permY π`, then re-indexing `Y` by `π` leaves the joint law of `(X, Y)`
unchanged. Same argument as `blockAction_law_invariant`, with `blockAction` replaced by the
generic `permY`. -/
theorem pair_permY_law_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X Y : Ω → StratField σ n) (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y P)
    (hYinv : ∀ π : StratPerm σ n, P.map (fun ω => permY (Y ω) π) = P.map Y)
    (π : StratPerm σ n) :
    P.map (fun ω => (X ω, permY (Y ω) π)) = P.map (fun ω => (X ω, Y ω)) := by
  have hπ : Measurable (fun Y' : StratField σ n => permY Y' π) := measurable_permY π
  have hindep' : IndepFun X (fun ω => permY (Y ω) π) P := hindep.comp measurable_id hπ
  have heq1 : P.map (fun ω => (X ω, permY (Y ω) π))
      = (P.map X).prod (P.map (fun ω => permY (Y ω) π)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hπ.comp hY).aemeasurable).mp hindep'
  have heq2 : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  rw [heq1, heq2, hYinv π]

/-! ## The inverse-indexed tie-breaker tuple -/

omit [Fintype σ] [DecidableEq σ] in
/-- The tie-breaker tuple is unchanged in law by the index inversion `π ↦ π⁻¹`. -/
theorem inv_tuple_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (U : StratPerm σ n → Ω → ℝ)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω)) :
    P.map (fun ω π => U (π⁻¹) ω) = P.map (fun ω π => U π ω) :=
  (hUinv (Equiv.inv (StratPerm σ n))).symm

omit [Fintype σ] [DecidableEq σ] in
/-- The inverted tie-breaker tuple is invariant under any re-indexing `κ` of its index. -/
theorem inv_tuple_reindex_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (U : StratPerm σ n → Ω → ℝ)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω))
    (κ : Equiv.Perm (StratPerm σ n)) :
    P.map (fun ω π => U ((κ π)⁻¹) ω) = P.map (fun ω π => U (π⁻¹) ω) := by
  have h := hUinv (κ.trans (Equiv.inv (StratPerm σ n)))
  have hfun : (fun (ω : Ω) π => U ((κ π)⁻¹) ω)
      = fun (ω : Ω) π => U ((κ.trans (Equiv.inv (StratPerm σ n))) π) ω := by
    funext ω π
    simp [Equiv.trans_apply, Equiv.inv_apply]
  rw [hfun, h.symm, inv_tuple_law U hUinv]

omit [Fintype σ] [DecidableEq σ] in
/-- **Joint law-invariance of the data and the inverted tie-breaker.** Re-indexing `Y` by
`τ` and the inverted tie-breaker tuple by `τ * ·` leaves the joint law of the whole triple
unchanged. Combines `pair_permY_law_invariant` (the `Y` margin) with the tie-breaker's
index-exchangeability through `prod_law_invariant_of_indep`. -/
theorem data_permY_law_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X Y : Ω → StratField σ n) (U : StratPerm σ n → Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hUmeas : ∀ π, Measurable (U π))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω π => U π ω) P)
    (hYinv : ∀ π : StratPerm σ n, P.map (fun ω => permY (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω))
    (τ : StratPerm σ n) :
    P.map (fun ω => ((X ω, permY (Y ω) τ), fun π => U ((τ * π)⁻¹) ω))
      = P.map (fun ω => ((X ω, Y ω), fun π => U (π⁻¹) ω)) := by
  have hpair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have hreindex : Measurable (fun u : StratPerm σ n → ℝ => fun π => u (π⁻¹)) :=
    Measurable.of_eval fun π => measurable_pi_apply (π⁻¹)
  have hUinv_meas : Measurable (fun ω π => U (π⁻¹) ω) :=
    Measurable.of_eval fun π => hUmeas (π⁻¹)
  have hT2 : Measurable (fun u : StratPerm σ n → ℝ => fun π => u (τ * π)) :=
    Measurable.of_eval fun π => measurable_pi_apply (τ * π)
  have hindepUinv : IndepFun (fun ω => (X ω, Y ω)) (fun ω π => U (π⁻¹) ω) P :=
    hindepU.comp measurable_id hreindex
  have hT1 : Measurable (fun p : StratField σ n × StratField σ n =>
      (p.1, permY p.2 τ)) :=
    measurable_fst.prodMk ((measurable_permY τ).comp measurable_snd)
  have hT1inv : P.map (fun ω => (fun p : StratField σ n × StratField σ n =>
      (p.1, permY p.2 τ)) ((fun ω => (X ω, Y ω)) ω)) = P.map (fun ω => (X ω, Y ω)) :=
    pair_permY_law_invariant X Y hX hY hindepXY hYinv τ
  have hU' : P.map (fun ω π => U ((τ * π)⁻¹) ω) = P.map (fun ω π => U (π⁻¹) ω) :=
    inv_tuple_reindex_law U hUinv (Equiv.mulLeft τ)
  exact prod_law_invariant_of_indep (fun ω => (X ω, Y ω))
    (fun ω π => U (π⁻¹) ω) hpair hUinv_meas hindepUinv
    (fun p => (p.1, permY p.2 τ)) (fun u => fun π => u (τ * π)) hT1 hT2 hT1inv hU'

/-! ## The engine's exchangeability hypothesis -/

omit [DecidableEq σ] in
/-- **The engine's `h_exch_inv`, discharged** (in `conditionalBkrStat` form). For the
inverse-indexed statistic family `Φ π ω = conditionalBkrStat (X ω) (permY (Y ω) (π⁻¹))`,
the joint law of `(Φ σ⁻¹, U σ⁻¹)` is invariant under left translation `σ ↦ τ * σ`.

Route: `Φ σ⁻¹ = conditionalBkrStat X (Y_σ)` by the double inversion `(σ⁻¹)⁻¹ = σ`, and
`Y_{τ * σ} = permY (permY Y τ) σ` by `permY_mul`. So the family at `τ` is the family at `1`
built from the re-indexed field `permY Y τ`, with the inverted tie-breaker tuple re-indexed
by `τ * ·`; both re-indexings are law-preserving by `data_permY_law_invariant`, and pushing
the resulting law equality forward along the fixed measurable map `Ξ` gives the claim. -/
theorem conditionalBkrStatU_inv_perm_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X Y : Ω → StratField σ n) (U : StratPerm σ n → Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hUmeas : ∀ π, Measurable (U π))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω π => U π ω) P)
    (hYinv : ∀ π : StratPerm σ n, P.map (fun ω => permY (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω))
    (τ : StratPerm σ n) :
    P.map (fun ω σ => (conditionalBkrStat (X ω) (permY (Y ω) σ), U (σ⁻¹) ω))
      = P.map (fun ω σ => (conditionalBkrStat (X ω) (permY (Y ω) (τ * σ)),
          U ((τ * σ)⁻¹) ω)) := by
  have hdata : P.map (fun ω => ((X ω, permY (Y ω) τ), fun π => U ((τ * π)⁻¹) ω))
      = P.map (fun ω => ((X ω, Y ω), fun π => U (π⁻¹) ω)) :=
    data_permY_law_invariant X Y U hX hY hUmeas hindepXY hindepU hYinv hUinv τ
  have hΞ : Measurable (fun w : (StratField σ n × StratField σ n) × (StratPerm σ n → ℝ) =>
      fun π => (conditionalBkrStat w.1.1 (permY w.1.2 π), w.2 π)) := by
    refine Measurable.of_eval fun π => Measurable.prodMk ?_ ?_
    · have hcomp : (fun w : (StratField σ n × StratField σ n) × (StratPerm σ n → ℝ) =>
          conditionalBkrStat w.1.1 (permY w.1.2 π))
          = (fun p : StratField σ n × StratField σ n => conditionalBkrStat p.1 p.2)
            ∘ (fun w => (w.1.1, permY w.1.2 π)) := rfl
      rw [hcomp]
      exact measurable_conditionalBkrStat.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_permY π).comp (measurable_snd.comp measurable_fst)))
    · exact (measurable_pi_apply π).comp measurable_snd
  have hW : Measurable (fun ω => ((X ω, Y ω), fun π => U (π⁻¹) ω)) :=
    (hX.prodMk hY).prodMk (Measurable.of_eval fun π => hUmeas (π⁻¹))
  have hW' : Measurable (fun ω => ((X ω, permY (Y ω) τ), fun π => U ((τ * π)⁻¹) ω)) :=
    (hX.prodMk ((measurable_permY τ).comp hY)).prodMk
      (Measurable.of_eval fun π => hUmeas ((τ * π)⁻¹))
  have hpush := map_comp_eq_of_map_eq hΞ hW hW' hdata.symm
  have h1 : (fun w : (StratField σ n × StratField σ n) × (StratPerm σ n → ℝ) =>
        fun σ => (conditionalBkrStat w.1.1 (permY w.1.2 σ), w.2 σ))
      ∘ (fun ω => ((X ω, Y ω), fun π => U (π⁻¹) ω))
      = fun ω σ => (conditionalBkrStat (X ω) (permY (Y ω) σ), U (σ⁻¹) ω) := by
    funext ω σ
    rfl
  have h2 : (fun w : (StratField σ n × StratField σ n) × (StratPerm σ n → ℝ) =>
        fun σ => (conditionalBkrStat w.1.1 (permY w.1.2 σ), w.2 σ))
      ∘ (fun ω => ((X ω, permY (Y ω) τ), fun π => U ((τ * π)⁻¹) ω))
      = fun ω σ => (conditionalBkrStat (X ω) (permY (Y ω) (τ * σ)), U ((τ * σ)⁻¹) ω) := by
    funext ω σ
    simp only [Function.comp_apply]
    rw [permY_mul]
  rw [h1, h2] at hpush
  exact hpush

omit [DecidableEq σ] in
/-- **The engine's `h_exch_inv`, in `conditionalPermStat` form.** -/
theorem conditionalPermStatU_inv_perm_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X Y : Ω → StratField σ n) (U : StratPerm σ n → Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hUmeas : ∀ π, Measurable (U π))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω π => U π ω) P)
    (hYinv : ∀ π : StratPerm σ n, P.map (fun ω => permY (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω))
    (τ : StratPerm σ n) :
    P.map (fun ω σ => (conditionalPermStat (X ω) (Y ω) σ, U (σ⁻¹) ω))
      = P.map (fun ω σ => (conditionalPermStat (X ω) (Y ω) (τ * σ), U ((τ * σ)⁻¹) ω)) :=
  conditionalBkrStatU_inv_perm_law X Y U hX hY hUmeas hindepXY hindepU hYinv hUinv τ

/-! ## P-value invariance under index inversion -/

/-- **The orbit p-value does not see the index inversion.** Re-indexing the family by
`π ↦ π⁻¹` is a bijection of the finite group, so the `≥`-count at the identity is unchanged
(`rankOfElt_inv_reindex`). -/
theorem groupPermPValue_conditionalPermStat_inv {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → StratField σ n) (ω : Ω) :
    groupPermPValue (fun π ω' => conditionalPermStat (X ω') (Y ω') π) ω
      = groupPermPValue (fun π ω' => conditionalPermStat (X ω') (Y ω') (π⁻¹)) ω := by
  show (rankOfElt (fun π ω' => conditionalPermStat (X ω') (Y ω') π) 1 ω : ℝ) /
      (Fintype.card (StratPerm σ n) : ℝ)
    = (rankOfElt (fun π ω' => conditionalPermStat (X ω') (Y ω') (π⁻¹)) 1 ω : ℝ) /
      (Fintype.card (StratPerm σ n) : ℝ)
  have h : rankOfElt (fun π (ω' : Ω) => conditionalPermStat (X ω') (Y ω') (π⁻¹)) 1 ω
      = rankOfElt (fun π (ω' : Ω) => conditionalPermStat (X ω') (Y ω') π) 1 ω :=
    rankOfElt_inv_reindex (fun π (ω' : Ω) => conditionalPermStat (X ω') (Y ω') π) ω
  rw [h]

/-! ## The headline -/

/-- **Exact finite-sample size control for the stratified permutation test of conditional
independence.** Under within-stratum exchangeability of `Y` (`hYinv`), independence of `X`
and `Y` within strata, an auxiliary tie-breaker `U` independent of `(X, Y)`, exchangeable in
its group index, and a.s. pairwise distinct, the raw orbit p-value of
`conditionalPermStat` controls Type I error at level `α`:

`P {ω | p(ω) ≤ α} ≤ α`.

No distinctness of the statistic's own orbit values is assumed. -/
theorem conditionalIndependencePermTest_size_control
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Ω → StratField σ n) (U : StratPerm σ n → Ω → ℝ)
    (hXmeas : Measurable X) (hYmeas : Measurable Y) (hUmeas : ∀ π, Measurable (U π))
    (hindepXY : IndepFun X Y P)
    (hindepU : IndepFun (fun ω => (X ω, Y ω)) (fun ω π => U π ω) P)
    (hYinv : ∀ π : StratPerm σ n, P.map (fun ω => permY (Y ω) π) = P.map Y)
    (hUinv : ∀ ρ : Equiv.Perm (StratPerm σ n),
      P.map (fun ω π => U π ω) = P.map (fun ω π => U (ρ π) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ π₁ π₂ : StratPerm σ n, π₁ ≠ π₂ → U π₁ ω ≠ U π₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun π ω' => conditionalPermStat (X ω') (Y ω') π) ω ≤ α}
      ≤ ENNReal.ofReal α := by
  set Φ : StratPerm σ n → Ω → ℝ := fun π ω => conditionalPermStat (X ω) (Y ω) (π⁻¹) with hΦdef
  have hΦmeas : ∀ π, Measurable (Φ π) := fun π =>
    measurable_conditionalPermStat hXmeas hYmeas π⁻¹
  have h_exch : ∀ τ : StratPerm σ n,
      P.map (fun ω σ => (Φ σ⁻¹ ω, U σ⁻¹ ω))
        = P.map (fun ω σ => (Φ (τ * σ)⁻¹ ω, U (τ * σ)⁻¹ ω)) := by
    intro τ
    have h := conditionalPermStatU_inv_perm_law X Y U hXmeas hYmeas hUmeas hindepXY hindepU
      hYinv hUinv τ
    simpa [hΦdef, inv_inv] using h
  have hmain := groupPermPValue_size_control_unconditional Φ U hΦmeas hUmeas h_exch
    hU_no_ties α hαpos hαlt1
  have hpval : ∀ ω, groupPermPValue (fun π ω' => conditionalPermStat (X ω') (Y ω') π) ω
      = groupPermPValue Φ ω := by
    intro ω
    simpa [hΦdef] using groupPermPValue_conditionalPermStat_inv X Y ω
  have hset : {ω | groupPermPValue (fun π ω' => conditionalPermStat (X ω') (Y ω') π) ω ≤ α}
      = {ω | groupPermPValue Φ ω ≤ α} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpval ω]
  rw [hset]
  exact hmain

/-! ## The rejection rule and its measurability -/

/-- **The stratified permutation rejection rule** for a realised data pair, at level `α`:
reject conditional independence when the orbit p-value is at most `α`. The data are
deterministic here, so the `ω`-index of `groupPermPValue` is the trivial `Unit`. -/
noncomputable def conditionalPermRejectionRule (X Y : StratField σ n) (α : ℝ) : Prop :=
  groupPermPValue (fun π (_ : Unit) => conditionalPermStat X Y π) () ≤ α

/-- **The p-value event is measurable.** -/
theorem measurableSet_conditionalPermPValue_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → StratField σ n} (hX : Measurable X) (hY : Measurable Y) (α : ℝ) :
    MeasurableSet {ω | groupPermPValue
      (fun π ω' => conditionalPermStat (X ω') (Y ω') π) ω ≤ α} := by
  have hΦ : ∀ π : StratPerm σ n, Measurable (fun ω => conditionalPermStat (X ω) (Y ω) π) :=
    fun π => measurable_conditionalPermStat hX hY π
  have hrank := measurable_rankOfElt (fun π ω => conditionalPermStat (X ω) (Y ω) π) hΦ
  exact measurableSet_le (hrank.div_const _) measurable_const

/-- **The rejection region of the rule is measurable in the data.** -/
theorem measurableSet_conditionalPermRejectionRule (α : ℝ) :
    MeasurableSet {p : StratField σ n × StratField σ n |
      conditionalPermRejectionRule p.1 p.2 α} := by
  have hΦ : ∀ π : StratPerm σ n,
      Measurable (fun p : StratField σ n × StratField σ n => conditionalPermStat p.1 p.2 π) :=
    fun π => measurable_conditionalPermStat measurable_fst measurable_snd π
  have hrank := measurable_rankOfElt
    (fun π (p : StratField σ n × StratField σ n) => conditionalPermStat p.1 p.2 π) hΦ
  have hle : MeasurableSet {p : StratField σ n × StratField σ n |
      (rankOfElt (fun π (p : StratField σ n × StratField σ n) =>
        conditionalPermStat p.1 p.2 π) 1 p : ℝ)
        / (Fintype.card (StratPerm σ n) : ℝ) ≤ α} :=
    measurableSet_le (hrank.div_const _) measurable_const
  convert hle using 1
  ext p
  simp [conditionalPermRejectionRule, groupPermPValue, rankOfElt]

end PermTest

end SteinGate
