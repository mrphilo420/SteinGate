/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-P12-HB1: Independence of components and finite-index reindexing invariance

This module belongs to the spatial-statistics cluster and supports paper 12
(`preprints/12_bivariate_independence_cvm/`). It formalises the operational content of
the *independence of components* benchmark of the Handbook of Spatial Statistics,
§18.7.1 and §21.8, for co-located continuous fields. It consumes only `Mathlib` and
hands the randomisation invariance to paper 12's evidence map.

**Source.** *Handbook of Spatial Statistics* (Gelfand, Diggle, Fuentes and Guttorp, eds.,
Chapman & Hall/CRC, 2010), §18.7.1 (Diggle, "Nonparametric Methods", pp. 310–312) and
§21.8 (Baddeley, "Multivariate and Marked Point Processes", pp. 394–396). The handbook's *independence of
components* benchmark says that the component patterns are realisations of independent
spatial processes. It summarises departure from that benchmark through the
nearest-neighbour identities (18.16)–(18.17) and the cross-`K` identity
`K_{jk}(u) = π u²` (18.19), and it prescribes a Monte Carlo test: under independence,
the distribution of any statistic is invariant under independent random toroidal shifts
of the component patterns.

**What this file formalises.** The finite-index, distributional core of that Monte Carlo
device for co-located fields. If the two component samples are independent and each
component's law is invariant under its reindexing (in particular, i.i.d. samples, or a
stationary field under a toroidal shift), then reindexing the two components by
permutations leaves the joint law — and hence the law of any statistic — unchanged. This
is the exact statement a permutation/randomisation test consumes. It is the finite-index
analogue of the handbook's independent-shift invariance, not the geometric toroidal-shift
theorem itself; the latter is formalised for point patterns in
`SteinGate.Spatial.ToroidalShiftBootstrapMain`.

**Deliberately not formalised here.** The point-process summaries (18.16)–(18.19): this
development has no `K`-function or nearest-neighbour-distance infrastructure, and the
handbook's identities are not needed for the randomisation result. The Cramér–von Mises
statistic of paper 12 is also not in the handbook; it is that paper's own functional for
the same independence-of-components null.

## Roadmap

- ✔ `permuteIndex`, measurability and product-measure preservation
- ✔ `identDistrib_pair_perm_of_indep` (general law-preserving form)
- ✔ `identDistrib_pair_perm_of_iid` (i.i.d. components)
- ✔ `identDistrib_stat_perm_of_iid` (any statistic)
- ✗ handbook (18.16)–(18.19) point-process summaries
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- Reindex a finite sample by a permutation of its index set:
`permuteIndex τ x = fun i => x (τ i)`. -/
def permuteIndex {ι : Type*} (τ : Equiv.Perm ι) (x : ι → ℝ) : ι → ℝ := fun i => x (τ i)

theorem measurable_permuteIndex {ι : Type*} (τ : Equiv.Perm ι) :
    Measurable (permuteIndex τ) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (τ i))

/-- A permutation of the index set preserves the product law of an exchangeable
sample. For a constant product `Measure.pi (fun _ => ν)` this is immediate from
`measurePreserving_piCongrLeft`. -/
theorem measurePreserving_permuteIndex_pi {ι : Type*} [Fintype ι]
    (ν : Measure ℝ) [SigmaFinite ν] (τ : Equiv.Perm ι) :
    MeasurePreserving (permuteIndex τ) (Measure.pi (fun _ : ι => ν))
      (Measure.pi (fun _ : ι => ν)) := by
  have h := measurePreserving_piCongrLeft (fun _ : ι => ν) τ.symm
  have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) τ.symm) : (ι → ℝ) → (ι → ℝ))
      = permuteIndex τ := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft]
    conv_lhs => rw [← Equiv.symm_apply_apply τ i]
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  rwa [hfun] at h

/-- **Independence of components: independent reindexings preserve the joint law.**
Let `X` and `Y` be two independent finite samples, and let `τ`, `σ` be permutations of
the index set that preserve the laws of `X` and `Y` respectively (automatic for
exchangeable samples). Then `(X, Y)` and `(X ∘ τ, Y ∘ σ)` are identically distributed.

This is the finite-index form of the handbook's independent-shift Monte Carlo device:
any statistic of the two components has the same law after independent reindexing, so
its observed value can be compared with the reindexed values to calibrate a test of
independence of components. -/
theorem identDistrib_pair_perm_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : ι → Ω → ℝ} {τ σ : Equiv.Perm ι}
    (hX : AEMeasurable (fun ω => fun i => X i ω) μ)
    (hY : AEMeasurable (fun ω => fun i => Y i ω) μ)
    (hXY : IndepFun (fun ω => fun i => X i ω) (fun ω => fun i => Y i ω) μ)
    (hXperm : Measure.map (permuteIndex τ) (Measure.map (fun ω => fun i => X i ω) μ)
      = Measure.map (fun ω => fun i => X i ω) μ)
    (hYperm : Measure.map (permuteIndex σ) (Measure.map (fun ω => fun i => Y i ω) μ)
      = Measure.map (fun ω => fun i => Y i ω) μ) :
    IdentDistrib
      (fun ω => ((fun i => X i ω), (fun i => Y i ω)))
      (fun ω => ((fun i => X (τ i) ω), (fun i => Y (σ i) ω))) μ μ := by
  have hXτ : AEMeasurable (fun ω => permuteIndex τ (fun i => X i ω)) μ :=
    (measurable_permuteIndex τ).comp_aemeasurable hX
  have hYσ : AEMeasurable (fun ω => permuteIndex σ (fun i => Y i ω)) μ :=
    (measurable_permuteIndex σ).comp_aemeasurable hY
  have h1 : Measure.map (fun ω => ((fun i => X i ω), (fun i => Y i ω))) μ
      = (Measure.map (fun ω => fun i => X i ω) μ).prod
          (Measure.map (fun ω => fun i => Y i ω) μ) :=
    hXY.map_prod_eq_prod_map_map hX hY
  have h2 : Measure.map
      (fun ω => ((fun i => X (τ i) ω), (fun i => Y (σ i) ω))) μ
      = (Measure.map (fun ω => fun i => X (τ i) ω) μ).prod
          (Measure.map (fun ω => fun i => Y (σ i) ω) μ) := by
    have hcomp : IndepFun (fun ω => permuteIndex τ (fun i => X i ω))
        (fun ω => permuteIndex σ (fun i => Y i ω)) μ :=
      hXY.comp (measurable_permuteIndex τ) (measurable_permuteIndex σ)
    exact hcomp.map_prod_eq_prod_map_map hXτ hYσ
  have hXmap : Measure.map (fun ω => fun i => X (τ i) ω) μ
      = Measure.map (fun ω => fun i => X i ω) μ := by
    change Measure.map (permuteIndex τ ∘ (fun ω => fun i => X i ω)) μ
      = Measure.map (fun ω => fun i => X i ω) μ
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_permuteIndex τ).aemeasurable hX]
    exact hXperm
  have hYmap : Measure.map (fun ω => fun i => Y (σ i) ω) μ
      = Measure.map (fun ω => fun i => Y i ω) μ := by
    change Measure.map (permuteIndex σ ∘ (fun ω => fun i => Y i ω)) μ
      = Measure.map (fun ω => fun i => Y i ω) μ
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_permuteIndex σ).aemeasurable hY]
    exact hYperm
  refine ⟨hX.prodMk hY, hXτ.prodMk hYσ, ?_⟩
  rw [h1, h2, hXmap, hYmap]

/-- **Independence of components for i.i.d. samples.** If each component is an i.i.d.
sample from the same law `ν` and the two components are independent, then arbitrary
independent permutations of their index sets leave the joint law unchanged. -/
theorem identDistrib_pair_perm_of_iid
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ι → Ω → ℝ} {νX νY : Measure ℝ}
    [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    (hX : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_law : ∀ i, Measure.map (X i) μ = νX)
    (hY : iIndepFun Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_law : ∀ i, Measure.map (Y i) μ = νY)
    (hXY : IndepFun (fun ω => fun i => X i ω) (fun ω => fun i => Y i ω) μ)
    (τ σ : Equiv.Perm ι) :
    IdentDistrib
      (fun ω => ((fun i => X i ω), (fun i => Y i ω)))
      (fun ω => ((fun i => X (τ i) ω), (fun i => Y (σ i) ω))) μ μ := by
  have hXvec : AEMeasurable (fun ω => fun i => X i ω) μ :=
    AEMeasurable.of_eval hX_meas
  have hYvec : AEMeasurable (fun ω => fun i => Y i ω) μ :=
    AEMeasurable.of_eval hY_meas
  have hXlawvec : Measure.map (fun ω => fun i => X i ω) μ
      = Measure.pi (fun _ : ι => νX) := by
    rw [hX.map_fun_eq_pi_map hX_meas]
    simp only [hX_law]
  have hYlawvec : Measure.map (fun ω => fun i => Y i ω) μ
      = Measure.pi (fun _ : ι => νY) := by
    rw [hY.map_fun_eq_pi_map hY_meas]
    simp only [hY_law]
  refine identDistrib_pair_perm_of_indep μ hXvec hYvec hXY ?_ ?_
  · rw [hXlawvec]
    exact (measurePreserving_permuteIndex_pi νX τ).map_eq
  · rw [hYlawvec]
    exact (measurePreserving_permuteIndex_pi νY σ).map_eq

/-- **Randomisation invariance of any statistic.** Under the hypotheses of
`identDistrib_pair_perm_of_iid`, every statistic `T` of the paired sample has the same
law before and after independent reindexing of the two components. This is the form in
which the handbook's Monte Carlo device is applied. -/
theorem identDistrib_stat_perm_of_iid
    {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ι → Ω → ℝ} {νX νY : Measure ℝ}
    [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    (hX : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_law : ∀ i, Measure.map (X i) μ = νX)
    (hY : iIndepFun Y μ) (hY_meas : ∀ i, AEMeasurable (Y i) μ)
    (hY_law : ∀ i, Measure.map (Y i) μ = νY)
    (hXY : IndepFun (fun ω => fun i => X i ω) (fun ω => fun i => Y i ω) μ)
    (T : (ι → ℝ) × (ι → ℝ) → γ) (hT : Measurable T) (τ σ : Equiv.Perm ι) :
    IdentDistrib
      (fun ω => T ((fun i => X i ω), (fun i => Y i ω)))
      (fun ω => T ((fun i => X (τ i) ω), (fun i => Y (σ i) ω))) μ μ :=
  (identDistrib_pair_perm_of_iid μ hX hX_meas hX_law hY hY_meas hY_law hXY τ σ).comp hT

end SteinGate
