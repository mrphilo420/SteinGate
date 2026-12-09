/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: exact finite-sample label-permutation test for surface cover CvM

This file assembles the exact finite-sample permutation test for the cover-labelled
surface CvM of `SurfacePermutation.lean`. The observed data are surface locations
`X : Fin n → Fin 2 → ℝ` together with cover labels `C : Fin n → ℝ`. The statistic is
`coverCvM μ C X`; the label-permutation orbit is

`π ↦ surfacePermStat μ C X π = coverCvM μ (C ∘ π) X`.

The null is **independent returns**: the labels `C` are exchangeable (iid in the
corollary below) and independent of the locations `X`, so the fitted constant-cover
model is correct. The null enters through three named hypotheses:

* `hCinv : ∀ π, P.map (fun ω i => C ω (π i)) = P.map C` — the label vector is
  exchangeable in law (derived below from `iIndepFun` plus a common marginal law);
* `IndepFun C X P` and `IndepFun (C, X) U P` — locations independent of labels, and an
  auxiliary tie-breaker independent of the data.

The p-value is the ordinary orbit fraction `groupPermPValue` from
`Spatial/GenericGroupRandomizationTest.lean`; exact size control is inherited from
`groupPermPValue_size_control_unconditional`, so **no a.s.-distinctness hypothesis is
imposed on the statistic itself**. The only distinctness required is that of the
auxiliary uniform tie-breaker `U`, which is an analyst-supplied randomization and not
a modelling assumption on the data.

## Orientation

`coverCvM` is invariant under simultaneous relabeling of labels and locations
(`coverCvM_comp_perm`), but the label permutation `π ↦ C ∘ π` is a *right* action of
`Equiv.Perm (Fin n)` on the label vector. The shared engine consumes the
inverse-indexed family `σ ↦ Φ (σ⁻¹)` and asks for its left-translation invariance.
For the forward family `Φ σ = coverCvM μ (C ∘ σ) X` we prove

`law (σ ↦ (Φ (τ * σ), U (τ * σ))) = law (σ ↦ (Φ σ, U σ))`,

because `Φ (τ * σ)` is `Φ σ` evaluated at the relabelled vector `C ∘ τ`, whose law is
`P.map C` by `hCinv`. Since `rankOfElt_inv_reindex` leaves the p-value unchanged under
`Φ ↦ Φ ∘ inv`, the engine is applied to the inverse-indexed family `Φ' = Φ ∘ inv`
(together with the tie-breaker `U' = U ∘ inv`, whose a.s. distinctness is inherited
from `U`); the conclusion is then transferred back to the forward family. No
exchangeability of the locations `X` is used or needed.

## Roadmap

- ✔ `surfacePermStat`, `surfacePermStat_one`, `surfacePermStat_nonneg`
- ✔ `measurable_surfaceCornerCdf` — measurability of the surface corner CDF
- ✔ `measurable_coverEdf_comp_prod`, `measurable_coverMean`,
  `measurable_coverCvMAtCorner_comp`, `measurable_coverCvM_comp` — measurability of the
  statistic in the sample, uniformly over a measurable base space
- ✔ `measurable_coverCvM` — measurability in the sample `(C, X)`
- ✔ `measurable_surfacePermStat_apply`, `measurable_surfacePermStat_orbit`,
  `measurable_surfacePermStat` — measurability in all arguments
- ✔ `surfacePermMap_law_iid` — derivation of `hCinv` from `iIndepFun` + common marginal
- ✔ `surfacePermStat_pair_law_invariant` — forward left-translation law invariance
- ✔ `surfacePermStatU_inv_tuple_law_invariant` — the engine's `h_exch_inv`
- ✔ `surfacePermPValue`, `surfacePermReject`, measurability of the rejection event
- ✔ `surfacePermTest_size_control` — exact finite-sample size control
- ✔ `surfacePermTest_size_control_iid` — the same with `hCinv` derived from iid labels
- ⏳ power and consistency under dependent-return alternatives
-/

import Mathlib
import SteinGate.CvM.SurfacePermutation
import SteinGate.CvM.CvMOmegaBarMeasurable
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.GenericGroupRandomizationTest
import SteinGate.OrderStatistics.OrderStatistics


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SteinGate

variable {n : ℕ}

/-! ## The permuted-label statistic -/

/-- The corner-averaged surface CvM with the cover labels relabelled by `π`. -/
noncomputable def surfacePermStat (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  coverCvM μ (fun i => C (π i)) X

/-- Unfolding equation for the permuted-label statistic. -/
theorem surfacePermStat_apply (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (π : Equiv.Perm (Fin n)) :
    surfacePermStat μ C X π = coverCvM μ (fun i => C (π i)) X := rfl

/-- The identity permutation gives the observed statistic `coverCvM μ C X`. -/
theorem surfacePermStat_one (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) :
    surfacePermStat μ C X 1 = coverCvM μ C X := by
  simp [surfacePermStat]

/-- The permuted-label statistic is nonnegative. -/
theorem surfacePermStat_nonneg (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (π : Equiv.Perm (Fin n)) :
    0 ≤ surfacePermStat μ C X π := by
  unfold surfacePermStat
  exact coverCvM_nonneg μ _ _

/-! ## Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The surface corner CDF is measurable in the evaluation point. The corner box is a
monotone family, and its measure is the Lebesgue integral of the box indicator, which
is jointly measurable in `(x, y)`; Tonelli then gives measurability in `x`. -/
theorem measurable_surfaceCornerCdf (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (c : Corner 2) :
    Measurable (fun x : Fin 2 → ℝ => surfaceCornerCdf μ c x) := by
  classical
  have hunitCube : MeasurableSet (unitCube 2) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have hbox : MeasurableSet {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cornerLe c q.2 q.1} := by
    have hset : {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cornerLe c q.2 q.1}
        = ⋂ k : Fin 2, {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
            if c k then q.1 k ≤ q.2 k else q.2 k ≤ q.1 k} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, cornerLe]
    rw [hset]
    refine MeasurableSet.iInter (fun k => ?_)
    have h1 : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have h2 : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    rcases Bool.eq_false_or_eq_true (c k) with hck | hck
    · simp only [hck, ite_true]
      exact measurableSet_le h1 h2
    · simp only [hck, Bool.false_eq_true, ite_false]
      exact measurableSet_le h2 h1
  have hcond : MeasurableSet {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      q.2 ∈ unitCube 2 ∩ cornerBox c q.1} := by
    have hset : {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | q.2 ∈ unitCube 2 ∩ cornerBox c q.1}
        = {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | q.2 ∈ unitCube 2}
          ∩ {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cornerLe c q.2 q.1} := by
      ext q
      simp [cornerBox]
    rw [hset]
    exact (hunitCube.preimage measurable_snd).inter hbox
  have hjoint : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (unitCube 2 ∩ cornerBox c q.1).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) q.2) := by
    have hrewrite : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (unitCube 2 ∩ cornerBox c q.1).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) q.2)
        = fun q => if q.2 ∈ unitCube 2 ∩ cornerBox c q.1 then (1 : ℝ≥0∞) else 0 := by
      funext q
      simp [Set.indicator]
    rw [hrewrite]
    exact Measurable.ite hcond measurable_const measurable_const
  have hmeas := hjoint.lintegral_prod_right' (ν := μ)
  have heq : (fun x : Fin 2 → ℝ => surfaceCornerCdf μ c x) =
      fun x => (∫⁻ y, (unitCube 2 ∩ cornerBox c x).indicator
        (1 : (Fin 2 → ℝ) → ℝ≥0∞) y ∂μ).toReal := by
    funext x
    rw [lintegral_indicator_one
      (measurableSet_unitCube_two.inter (measurableSet_cornerBox c x))]
    rfl
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmeas

/-- The label-weighted empirical CDF is jointly measurable in the labels, the
locations and the evaluation point, uniformly over a measurable base space. -/
theorem measurable_coverEdf_comp_prod {α : Type*} [MeasurableSpace α]
    {C : α → Fin n → ℝ} {X : α → Fin n → Fin 2 → ℝ}
    (hC : Measurable C) (hX : Measurable X) (c : Corner 2) :
    Measurable (fun q : α × (Fin 2 → ℝ) => coverEdf (C q.1) (X q.1) c q.2) := by
  unfold coverEdf
  have hterm : ∀ i : Fin n,
      Measurable (fun q : α × (Fin 2 → ℝ) =>
        C q.1 i * (if cornerLe c (X q.1 i) q.2 then (1 : ℝ) else 0)) := by
    intro i
    refine Measurable.mul ?_ ?_
    · exact (measurable_pi_apply i).comp (hC.comp measurable_fst)
    · have h : MeasurableSet {q : α × (Fin 2 → ℝ) | cornerLe c (X q.1 i) q.2} :=
        (measurableSet_cornerLe_prod (d := 2) (n := n) c i).preimage
          ((hX.comp measurable_fst).prodMk measurable_snd)
      exact Measurable.ite h measurable_const measurable_const
  exact (Finset.measurable_sum _ fun i _ => hterm i).div_const _

/-- The fitted constant cover is measurable in the labels, uniformly over a measurable
base space. -/
theorem measurable_coverMean_comp {α : Type*} [MeasurableSpace α]
    {C : α → Fin n → ℝ} (hC : Measurable C) :
    Measurable (fun a => coverMean (C a)) := by
  unfold coverMean
  exact (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp hC).div_const _

/-- The fitted constant cover is measurable in the labels. -/
theorem measurable_coverMean :
    Measurable (fun C : Fin n → ℝ => coverMean C) :=
  measurable_coverMean_comp measurable_id

/-- Each per-corner label-weighted CvM is measurable in the sample, uniformly over a
measurable base space. -/
theorem measurable_coverCvMAtCorner_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    {C : α → Fin n → ℝ} {X : α → Fin n → Fin 2 → ℝ}
    (hC : Measurable C) (hX : Measurable X) (c : Corner 2) :
    Measurable (fun a => coverCvMAtCorner μ (C a) (X a) c) := by
  have hunitCube : MeasurableSet (unitCube 2) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have hcoverMean' : Measurable
      (fun q : α × (Fin 2 → ℝ) => coverMean (C q.1)) :=
    (measurable_coverMean_comp hC).comp measurable_fst
  have hsurf' : Measurable
      (fun q : α × (Fin 2 → ℝ) => surfaceCornerCdf μ c q.2) :=
    (measurable_surfaceCornerCdf μ c).comp measurable_snd
  have hjoint : Measurable (fun q : α × (Fin 2 → ℝ) =>
      (coverEdf (C q.1) (X q.1) c q.2 - coverMean (C q.1) *
        surfaceCornerCdf μ c q.2) ^ 2) :=
    ((measurable_coverEdf_comp_prod hC hX c).sub (hcoverMean'.mul hsurf')).pow_const 2
  have hset : MeasurableSet {q : α × (Fin 2 → ℝ) | q.2 ∈ unitCube 2} :=
    hunitCube.preimage measurable_snd
  have hind : StronglyMeasurable (fun q =>
      {q : α × (Fin 2 → ℝ) | q.2 ∈ unitCube 2}.indicator
        (fun q => (coverEdf (C q.1) (X q.1) c q.2 - coverMean (C q.1) *
          surfaceCornerCdf μ c q.2) ^ 2) q) :=
    (hjoint.indicator hset).stronglyMeasurable
  have hmeas := hind.integral_prod_right' (ν := μ)
  have heq : (fun a => coverCvMAtCorner μ (C a) (X a) c) =
      fun a => ∫ x, {q : α × (Fin 2 → ℝ) | q.2 ∈ unitCube 2}.indicator
        (fun q => (coverEdf (C q.1) (X q.1) c q.2 - coverMean (C q.1) *
          surfaceCornerCdf μ c q.2) ^ 2) (a, x) ∂μ := by
    funext a
    unfold coverCvMAtCorner
    rw [← integral_indicator hunitCube]
    congr 1
  rw [heq]
  exact hmeas.measurable

/-- The corner-averaged label-weighted CvM is measurable in the sample, uniformly over
a measurable base space. -/
theorem measurable_coverCvM_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    {C : α → Fin n → ℝ} {X : α → Fin n → Fin 2 → ℝ}
    (hC : Measurable C) (hX : Measurable X) :
    Measurable (fun a => coverCvM μ (C a) (X a)) := by
  unfold coverCvM zimmermanAvg
  exact (Finset.measurable_sum _ fun c _ =>
    measurable_coverCvMAtCorner_comp μ hC hX c).div_const _

/-- The corner-averaged label-weighted CvM is measurable in the sample `(C, X)`. -/
theorem measurable_coverCvM (μ : Measure (Fin 2 → ℝ)) [SFinite μ] :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) => coverCvM μ p.1 p.2) :=
  measurable_coverCvM_comp μ measurable_fst measurable_snd

/-- For fixed `π`, the permuted-label statistic is measurable in `(C, X)`. -/
theorem measurable_surfacePermStat_apply (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) =>
      surfacePermStat μ p.1 p.2 π) := by
  unfold surfacePermStat
  exact measurable_coverCvM_comp μ
    (Measurable.of_eval (fun i => (measurable_pi_apply (π i)).comp measurable_fst))
    measurable_snd

/-- Measurability of the full permutation-orbit tuple `(C, X) ↦ (π ↦ stat π)`. -/
theorem measurable_surfacePermStat_orbit (μ : Measure (Fin 2 → ℝ)) [SFinite μ] :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) =>
      fun π : Equiv.Perm (Fin n) => surfacePermStat μ p.1 p.2 π) := by
  apply Measurable.of_eval
  intro π
  exact measurable_surfacePermStat_apply μ π

/-- **Measurability in all arguments.** The permutation argument is not given a
measurable structure (mathlib has no canonical one on `Equiv.Perm (Fin n)`); joint
measurability in all arguments is expressed in the equivalent product form
`(C, X) ↦ (π ↦ surfacePermStat μ C X π)`, which is the form consumed downstream. -/
theorem measurable_surfacePermStat (μ : Measure (Fin 2 → ℝ)) [SFinite μ] :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) =>
      fun π : Equiv.Perm (Fin n) => surfacePermStat μ p.1 p.2 π) :=
  measurable_surfacePermStat_orbit μ

/-- Measurability of `ω ↦ surfacePermStat μ (C ω) (X ω) π` for a measurable random
sample and a fixed permutation. -/
theorem measurable_surfacePermStat_comp (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    {C : Ω → Fin n → ℝ} {X : Ω → Fin n → Fin 2 → ℝ}
    (hC : Measurable C) (hX : Measurable X) (π : Equiv.Perm (Fin n)) :
    Measurable (fun ω => surfacePermStat μ (C ω) (X ω) π) := by
  unfold surfacePermStat
  exact measurable_coverCvM_comp μ
    (Measurable.of_eval (fun i => (measurable_pi_apply (π i)).comp hC)) hX

end Measurability

/-! ## From iid labels to exchangeability of the label vector -/

/-- **The label-exchangeability null from iid labels.** If the coordinates of `C` are
independent, have a common law `ν`, and `P` is a probability measure, then permuting
the coordinates preserves the law of the label vector. This discharges the named null
`hCinv` from the iid structure. -/
theorem surfacePermMap_law_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Fin n → ℝ} {ν : Measure ℝ}
    (hCmeas : ∀ i, Measurable (fun ω => C ω i))
    (hindep : iIndepFun (fun i ω => C ω i) P)
    (hlaw : ∀ i, P.map (fun ω => C ω i) = ν)
    (π : Equiv.Perm (Fin n)) :
    P.map (fun ω i => C ω (π i)) = P.map C := by
  have h := map_eq_map_perm (X := fun i ω => C ω i) hindep hCmeas hlaw π
  simpa using h.symm

/-! ## Exchangeability of the permutation orbit -/

section Exchangeability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Forward left-translation law invariance of the label-permutation orbit.** Under
the label-exchangeability null `hCinv`, independence of labels and locations, and a
tie-breaker `U` independent of `(C, X)` whose index-law is invariant under arbitrary
reindexing, the joint law of `(surfacePermStat μ C X σ, U σ)` is invariant under left
translation `σ ↦ τ * σ` of the permutation index. -/
theorem surfacePermStat_pair_law_invariant
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (U : Equiv.Perm (Fin n) → Ω → ℝ)
    (hCmeas : Measurable C) (hXmeas : Measurable X)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hCinv : ∀ π : Equiv.Perm (Fin n), P.map (fun ω i => C ω (π i)) = P.map C)
    (hindepCX : IndepFun C X P)
    (hindepU : IndepFun (fun ω => (C ω, X ω)) (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin n)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : Equiv.Perm (Fin n)) :
    P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) (τ * σ), U (τ * σ) ω))
      = P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) σ, U σ ω)) := by
  set Utuple : Ω → (Equiv.Perm (Fin n) → ℝ) := fun ω σ => U σ ω with hUtupledef
  have hUtuple_meas : Measurable Utuple := Measurable.of_eval hUmeas
  set Ξ : ((Fin n → ℝ) × (Fin n → Fin 2 → ℝ)) × (Equiv.Perm (Fin n) → ℝ) →
      (Equiv.Perm (Fin n) → ℝ × ℝ) :=
    fun z σ => (surfacePermStat μ z.1.1 z.1.2 σ, z.2 σ) with hΞdef
  have hΞmeas : Measurable Ξ := by
    apply Measurable.of_eval
    intro σ
    exact ((measurable_surfacePermStat_apply μ σ).comp measurable_fst).prodMk
      ((measurable_pi_apply σ).comp measurable_snd)
  set T1 : (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) → (Fin n → ℝ) × (Fin n → Fin 2 → ℝ) :=
    fun p => (fun j => p.1 (τ j), p.2) with hT1def
  set T2 : (Equiv.Perm (Fin n) → ℝ) → (Equiv.Perm (Fin n) → ℝ) :=
    fun u => fun σ => u (τ * σ) with hT2def
  have hT1meas : Measurable T1 := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.of_eval (fun j => (measurable_pi_apply (τ j)).comp measurable_fst)
  have hT2meas : Measurable T2 :=
    Measurable.of_eval (fun σ => measurable_pi_apply (τ * σ))
  have hT1inv : P.map (T1 ∘ (fun ω => (C ω, X ω))) =
      P.map (fun ω => (C ω, X ω)) := by
    have hCact : P.map (fun ω => (fun j => C ω (τ j))) = P.map C := hCinv τ
    exact prod_law_invariant_of_indep C X hCmeas hXmeas hindepCX
      (fun c j => c (τ j)) id
      (Measurable.of_eval (fun j => measurable_pi_apply (τ j))) measurable_id
      hCact (by simp)
  have hT2inv : P.map (T2 ∘ Utuple) = P.map Utuple := by
    have h := hUinv (Equiv.mulLeft τ)
    have h' : P.map (fun ω σ => U (τ * σ) ω) = P.map (fun ω σ => U σ ω) := h.symm
    change P.map (fun ω => T2 (Utuple ω)) = P.map Utuple
    have hcomp : (fun ω => T2 (Utuple ω)) = fun ω σ => U (τ * σ) ω := by
      funext ω σ
      simp [hT2def, hUtupledef]
    rw [hcomp]
    exact h'
  have hprod := prod_law_invariant_of_indep (fun ω => (C ω, X ω)) Utuple
    (hCmeas.prodMk hXmeas) hUtuple_meas hindepU T1 T2 hT1meas hT2meas hT1inv hT2inv
  have hpair_meas : Measurable (fun ω => (T1 (C ω, X ω), T2 (Utuple ω))) :=
    (hT1meas.comp (hCmeas.prodMk hXmeas)).prodMk (hT2meas.comp hUtuple_meas)
  have horig_meas : Measurable (fun ω => ((C ω, X ω), Utuple ω)) :=
    (hCmeas.prodMk hXmeas).prodMk hUtuple_meas
  have heq1 : Measure.map Ξ (Measure.map (fun ω => (T1 (C ω, X ω), T2 (Utuple ω))) P)
      = P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) (τ * σ), U (τ * σ) ω)) := by
    rw [Measure.map_map hΞmeas hpair_meas]
    rfl
  have heq2 : Measure.map Ξ (Measure.map (fun ω => ((C ω, X ω), Utuple ω)) P)
      = P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) σ, U σ ω)) := by
    rw [Measure.map_map hΞmeas horig_meas]
    rfl
  have hstep := congrArg (Measure.map Ξ) hprod
  rw [heq1, heq2] at hstep
  exact hstep

/-- **The engine's `h_exch_inv` for the inverse-indexed label-permutation family.**
The family fed to `groupPermPValue_size_control_unconditional` is
`Φ' σ = surfacePermStat μ C X σ⁻¹`; its inverse indexing cancels, so the required
`h_exch_inv` is the forward left-translation law invariance
`(Φ (τ * σ), U (τ * σ)) =ᵈ (Φ σ, U σ)`. -/
theorem surfacePermStatU_inv_tuple_law_invariant
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (U : Equiv.Perm (Fin n) → Ω → ℝ)
    (hCmeas : Measurable C) (hXmeas : Measurable X)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hCinv : ∀ π : Equiv.Perm (Fin n), P.map (fun ω i => C ω (π i)) = P.map C)
    (hindepCX : IndepFun C X P)
    (hindepU : IndepFun (fun ω => (C ω, X ω)) (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin n)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : Equiv.Perm (Fin n)) :
    P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) σ, U σ ω))
      = P.map (fun ω σ => (surfacePermStat μ (C ω) (X ω) (τ * σ), U (τ * σ) ω)) := by
  exact (surfacePermStat_pair_law_invariant μ C X U hCmeas hXmeas hUmeas hCinv
    hindepCX hindepU hUinv τ).symm

end Exchangeability

/-! ## The p-value and the rejection rule -/

/-- The label-permutation p-value of one realised sample: the fraction of the orbit
`{surfacePermStat μ C X π}` whose value is at least the observed value at `π = 1`. -/
noncomputable def surfacePermPValue (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) : ℝ :=
  groupPermPValue (fun (π : Equiv.Perm (Fin n)) (_ : Unit) => surfacePermStat μ C X π) ()

/-- The level-`α` rejection rule: reject when the orbit p-value is at most `α`. -/
def surfacePermReject (μ : Measure (Fin 2 → ℝ))
    (C : Fin n → ℝ) (X : Fin n → Fin 2 → ℝ) (α : ℝ) : Prop :=
  surfacePermPValue μ C X ≤ α

/-- The realised p-value is the orbit p-value of the random family. -/
theorem surfacePermPValue_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin 2 → ℝ)) (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (ω : Ω) :
    surfacePermPValue μ (C ω) (X ω) =
      groupPermPValue (fun π ω' => surfacePermStat μ (C ω') (X ω') π) ω := rfl

/-- The orbit p-value of a measurable statistic family is measurable. -/
theorem measurable_groupPermPValue_of_measurable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] (Φ : G → Ω → ℝ)
    (hΦ : ∀ σ, Measurable (Φ σ)) :
    Measurable (fun ω => groupPermPValue Φ ω) := by
  have hrank : ∀ ω : Ω, (rankOfElt Φ 1 ω : ℝ) =
      ∑ σ : G, if Φ σ ω ≥ Φ 1 ω then (1 : ℝ) else 0 := by
    intro ω
    rw [rankOfElt, Finset.card_filter]
    push_cast
    simp
  have hsum : Measurable (fun ω : Ω =>
      ∑ σ : G, if Φ σ ω ≥ Φ 1 ω then (1 : ℝ) else 0) :=
    Finset.measurable_sum (Finset.univ : Finset G) fun σ _ =>
      Measurable.ite (measurableSet_le (hΦ 1) (hΦ σ))
        (measurable_const : Measurable (fun _ : Ω => (1 : ℝ)))
        (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  unfold groupPermPValue
  simp only [hrank]
  exact hsum.div_const (Fintype.card G : ℝ)

/-- The event that the orbit p-value is at most `α` is measurable. -/
theorem measurableSet_groupPermPValue_le_of_measurable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] (Φ : G → Ω → ℝ)
    (hΦ : ∀ σ, Measurable (Φ σ)) (α : ℝ) :
    MeasurableSet {ω : Ω | groupPermPValue Φ ω ≤ α} :=
  measurableSet_le (measurable_groupPermPValue_of_measurable Φ hΦ) measurable_const

/-- **The surface label-permutation rejection event is measurable.** -/
theorem measurableSet_surfacePermReject {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    {C : Ω → Fin n → ℝ} {X : Ω → Fin n → Fin 2 → ℝ}
    (hC : Measurable C) (hX : Measurable X) (α : ℝ) :
    MeasurableSet {ω | surfacePermReject μ (C ω) (X ω) α} := by
  have hΦ : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω => surfacePermStat μ (C ω) (X ω) σ) :=
    fun σ => measurable_surfacePermStat_comp μ hC hX σ
  have h := measurableSet_groupPermPValue_le_of_measurable
    (fun π ω' => surfacePermStat μ (C ω') (X ω') π) hΦ α
  convert h using 1
  ext ω
  rfl

/-! ## Exact finite-sample size control -/

section SizeControl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Exact finite-sample size control for the surface cover label-permutation test.**

Under the named independent-returns null — label-vector exchangeability `hCinv`,
independence of labels and locations, and an auxiliary tie-breaker `U` that is
independent of the data, law-invariant under reindexing, and a.s. distinct — the
label-permutation p-value satisfies `P(p ≤ α) ≤ α` for every `0 < α < 1`.

No distinctness or continuity hypothesis is imposed on the statistic itself: the raw,
possibly tied orbit p-value is controlled exactly. -/
theorem surfacePermTest_size_control
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (U : Equiv.Perm (Fin n) → Ω → ℝ)
    (hCmeas : Measurable C) (hXmeas : Measurable X)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hCinv : ∀ π : Equiv.Perm (Fin n), P.map (fun ω i => C ω (π i)) = P.map C)
    (hindepCX : IndepFun C X P)
    (hindepU : IndepFun (fun ω => (C ω, X ω)) (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin n)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue
        (fun π ω' => surfacePermStat μ (C ω') (X ω') π) ω ≤ α}
      ≤ ENNReal.ofReal α := by
  set Φ : Equiv.Perm (Fin n) → Ω → ℝ :=
    fun π ω' => surfacePermStat μ (C ω') (X ω') π with hΦdef
  set Φ' : Equiv.Perm (Fin n) → Ω → ℝ :=
    fun π ω' => surfacePermStat μ (C ω') (X ω') π⁻¹ with hΦ'def
  set U' : Equiv.Perm (Fin n) → Ω → ℝ := fun σ ω => U σ⁻¹ ω with hU'def
  have hΦ'meas : ∀ σ : Equiv.Perm (Fin n), Measurable (Φ' σ) :=
    fun σ => measurable_surfacePermStat_comp μ hCmeas hXmeas σ⁻¹
  have hU'meas : ∀ σ : Equiv.Perm (Fin n), Measurable (U' σ) :=
    fun σ => hUmeas σ⁻¹
  have hU'_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ → U' σ₁ ω ≠ U' σ₂ ω := by
    filter_upwards [hU_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have h_exch' : ∀ τ : Equiv.Perm (Fin n),
      P.map (fun ω σ => (Φ' σ⁻¹ ω, U' σ⁻¹ ω))
        = P.map (fun ω σ => (Φ' (τ * σ)⁻¹ ω, U' (τ * σ)⁻¹ ω)) := by
    intro τ
    have hfwd := surfacePermStatU_inv_tuple_law_invariant μ C X U hCmeas hXmeas hUmeas
      hCinv hindepCX hindepU hUinv τ
    simpa [hΦ'def, hU'def] using hfwd
  have hsize := groupPermPValue_size_control_unconditional
    (P := P) Φ' U' hΦ'meas hU'meas h_exch' hU'_no_ties α hαpos hαlt1
  have hrank : ∀ ω, rankOfElt Φ 1 ω = rankOfElt Φ' 1 ω := by
    intro ω
    have := rankOfElt_inv_reindex Φ ω
    simpa [hΦdef, hΦ'def] using this.symm
  have hset : {ω | groupPermPValue Φ ω ≤ α} = {ω | groupPermPValue Φ' ω ≤ α} := by
    ext ω
    simp only [Set.mem_ofPred_eq, groupPermPValue, hrank ω]
  change P {ω | groupPermPValue Φ ω ≤ α} ≤ ENNReal.ofReal α
  rw [hset]
  exact hsize

/-- **The rejection-rule form of exact size control.** -/
theorem surfacePermTest_size_control_reject
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (U : Equiv.Perm (Fin n) → Ω → ℝ)
    (hCmeas : Measurable C) (hXmeas : Measurable X)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hCinv : ∀ π : Equiv.Perm (Fin n), P.map (fun ω i => C ω (π i)) = P.map C)
    (hindepCX : IndepFun C X P)
    (hindepU : IndepFun (fun ω => (C ω, X ω)) (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin n)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | surfacePermReject μ (C ω) (X ω) α} ≤ ENNReal.ofReal α := by
  have h := surfacePermTest_size_control μ C X U hCmeas hXmeas hUmeas hCinv
    hindepCX hindepU hUinv hU_no_ties α hαpos hαlt1
  have hset : {ω | surfacePermReject μ (C ω) (X ω) α} =
      {ω | groupPermPValue
        (fun π ω' => surfacePermStat μ (C ω') (X ω') π) ω ≤ α} := by
    ext ω
    rfl
  rw [hset]
  exact h

/-- **Exact size control with `hCinv` derived from iid labels.** The label vector is
assumed to have independent coordinates with a common marginal law `ν`; no explicit
exchangeability hypothesis is needed. -/
theorem surfacePermTest_size_control_iid
    (μ : Measure (Fin 2 → ℝ)) [SFinite μ]
    (C : Ω → Fin n → ℝ) (X : Ω → Fin n → Fin 2 → ℝ)
    (U : Equiv.Perm (Fin n) → Ω → ℝ) {ν : Measure ℝ}
    (hXmeas : Measurable X)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hCcoord : ∀ i, Measurable (fun ω => C ω i))
    (hCindep : iIndepFun (fun i ω => C ω i) P)
    (hClaw : ∀ i, P.map (fun ω => C ω i) = ν)
    (hindepCX : IndepFun C X P)
    (hindepU : IndepFun (fun ω => (C ω, X ω)) (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin n)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue
        (fun π ω' => surfacePermStat μ (C ω') (X ω') π) ω ≤ α}
      ≤ ENNReal.ofReal α :=
  surfacePermTest_size_control μ C X U (measurable_pi_iff.mpr hCcoord) hXmeas hUmeas
    (fun π => surfacePermMap_law_iid hCcoord hCindep hClaw π)
    hindepCX hindepU hUinv hU_no_ties α hαpos hαlt1

end SizeControl

end SteinGate
