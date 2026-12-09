/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-2S-PERM: exact finite-sample permutation test for the two-sample CvM statistic

**Positioning.** `CvM/TwoSampleCvM.lean` defines the origin-invariant two-sample statistic
`omegaBarSqDTwoSample`; `CvM/StatisticalTestExistenceAndExtensions.lean` proves it
measurable and records that a proper test against all alternatives exists. What is missing
for the permutation calibration is the exact finite-sample null distribution of the
pooled-label permutation p-value. This file supplies it, in the tie-robust form: no
distinctness hypothesis is imposed on the CvM statistic itself (it is a continuous
functional of empirical CDFs, and finite samples do tie on the diagonal with positive
probability).

The heavy lifting is done by the committed generic engine
`Spatial/GenericGroupRandomizationTest.lean` (`groupPermPValue_size_control_unconditional`)
with `G := Equiv.Perm (Fin N)`, plus the generic independence-gluing lemma
`Spatial/BlockPermutationTieRobust.lean`'s `prod_law_invariant_of_indep`. What this file
adds is the two-sample instantiation:

1. the pooled split and the permuted statistic `twoSamplePermStat`, with its reindexing
   identity `twoSamplePermStat_comp` (`F (Z ∘ β) ρ = F Z (β * ρ)`, Lean convention
   `a * b = a ∘ b`), which turns a relabelling of the data into a left translation of the
   permutation index — the analogue of `blockAction_comp` for the two-sample split;
2. measurability of the statistic in the pooled sample and of the joint
   (statistic, tie-breaker) tuple;
3. `pooled_law_invariant_of_iid` — the named null hypothesis
   `hZinv : ∀ σ, P.map (fun ω i => Z ω (σ i)) = P.map Z` derived from `iIndepFun` plus
   `IdentDistrib` via `iIndepFun.map_fun_eq_pi_map` and `Measure.pi` reindexing;
4. `twoSamplePermStatU_law_invariant` — joint law-invariance of the inverse-indexed
   (statistic, tie-breaker) pair under left translation of the index, by the
   `prod_law_invariant_of_indep` pattern, with the orientation handled exactly as in
   `Spatial/BlockPermutationTieRobust.lean`'s `blockPermStatU_inv_tuple_law_invariant`;
5. the headline `twoSamplePermTest_size_control` and its `iid` corollary;
6. measurability and monotonicity of the rejection region.

**Orientation.** The engine wants the *inverse-indexed* family `σ ↦ Φ σ⁻¹` to be
jointly law-invariant under `σ ↦ τ * σ`. For the two-sample split that invariance is
available for the family `σ ↦ F (Z, σ⁻¹)` with data transform `Z ↦ Z ∘ τ`
(`F (Z ∘ τ, σ) = F (Z, τ * σ)`); the raw p-value `groupPermPValue (F (Z, ·))` is the same
number by `rankOfElt_inv_reindex`, and the engine's conclusion is transferred across that
identity at the end of the headline proof.

**What is unconditional.** The bound `P {ω | p ≤ α} ≤ ENNReal.ofReal α` holds for the RAW
p-value of the CvM statistic: no no-ties hypothesis on `omegaBarSqDTwoSample`, and no
continuity of the underlying law. The only assumptions are structural: the pooled sample is
exchangeable (named null, discharged from `iid` in `pooled_law_invariant_of_iid`), and an
auxiliary tie-breaker `U` exists that is independent of the data, a.s. distinct, and
invariant in law under reindexing of its index. `U` is an analyst-supplied randomization
(e.g. iid `Uniform(0,1)` draws indexed by `Equiv.Perm (Fin N)`), not part of the data; see
the header of `Spatial/GenericGroupRandomizationTest.lean` for why that is not a modelling
assumption on the null.

**Conventions.** The pooled sample is `Z : Fin N → Fin d → ℝ`; the observed split is the
first `n` labels versus the remaining `N - n` (`twoSampleLeft h`, `twoSampleRight h`, using
`Fin.castLE h` and `Fin.cast (Nat.add_sub_of_le h) ∘ Fin.natAdd n`). The permutation group
is `Equiv.Perm (Fin N)` acting on the labels, so `twoSamplePermStat h Z σ` is the CvM
statistic of `i ↦ Z (σ i)` split at `n`.

**Not claimed.** No asymptotic null law, no computing formula, no power statement: the
permutation null distribution is exact at every finite `n ≤ N`, which is the whole content
here. The engine's `⌊α |G|⌋ / |G|` granularity is inherited unchanged.

## Roadmap

- ✔ `twoSampleLeft`, `twoSampleRight` — the pooled split
- ✔ `twoSamplePermStat` — the CvM statistic of the permuted split
- ✔ `twoSamplePermStat_comp` — `F (Z ∘ β) ρ = F Z (β * ρ)` (definitional)
- ✔ `measurable_twoSampleLeft`, `measurable_twoSampleRight`,
  `measurable_twoSamplePermStat`, `measurable_twoSamplePermStatU_tuple`
- ✔ `pooled_law_invariant_of_iid` — the exchangeable-pool null from `iid` coordinates
- ✔ `twoSamplePermStatU_law_invariant` — `h_exch_inv` for the inverse-indexed pair
- ✔ `twoSamplePermTest_size_control` — headline, exact size control of the raw p-value
- ✔ `twoSamplePermTest_size_control_of_iid` — with the null discharged from `iid`
- ✔ `measurableSet_twoSamplePermRejects` — the rejection rule is an event, via the existing
  `measurableSet_rankOfElt_eq` (`Spatial/BlockPermutationRankUniformity.lean`)
- ✔ `twoSamplePermRejects_mono` — the rejection region is monotone in the level
- ⏳ concrete tie-breaker `U` (iid `Uniform(0,1)` on `Equiv.Perm (Fin N)`) — downstream
- ✗ no-ties on `omegaBarSqDTwoSample` itself — deliberately not assumed; handled by `U`
-/

import Mathlib
import SteinGate.CvM.TwoSampleCvM
import SteinGate.CvM.StatisticalTestExistenceAndExtensions
import SteinGate.Spatial.GenericGroupRandomizationTest
import SteinGate.Spatial.BlockPermutationTieRobust

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ## The pooled split and the permuted statistic -/

/-- The first pooled sub-sample: the first `n` labels of the pooled vector. -/
def twoSampleLeft {d N n : ℕ} (h : n ≤ N) (Z : Fin N → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i => Z (Fin.castLE h i)

/-- The second pooled sub-sample: the remaining `N - n` labels of the pooled vector. -/
def twoSampleRight {d N n : ℕ} (h : n ≤ N) (Z : Fin N → Fin d → ℝ) :
    Fin (N - n) → Fin d → ℝ :=
  fun j => Z (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd n j))

/-- The two-sample CvM statistic evaluated at the split induced by the relabelling `σ` of the
pooled sample: the first `n` relabelled labels form the first sample, the remaining `N - n`
the second. -/
noncomputable def twoSamplePermStat {d N n : ℕ} (h : n ≤ N) (Z : Fin N → Fin d → ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  omegaBarSqDTwoSample (twoSampleLeft h (fun k => Z (σ k)))
    (twoSampleRight h (fun k => Z (σ k)))

/-- **Reindexing identity.** Pre-composing the pooled sample with `β` and then evaluating at
`ρ` is evaluating the original sample at `ρ * β` (Lean convention `a * b = a ∘ b`).
Definitional. This is the identity that converts a relabelling of the data into a left
translation of the permutation index, and is the two-sample analogue of `blockAction_comp`
in `Spatial/BlockPermutationInvariance.lean`. -/
theorem twoSamplePermStat_comp {d N n : ℕ} (h : n ≤ N) (Z : Fin N → Fin d → ℝ)
    (β ρ : Equiv.Perm (Fin N)) :
    twoSamplePermStat h (fun i => Z (β i)) ρ = twoSamplePermStat h Z (β * ρ) := rfl

/-! ## Measurability -/

/-- Measurability of the first pooled split. -/
theorem measurable_twoSampleLeft {d N n : ℕ} (h : n ≤ N) :
    Measurable (twoSampleLeft (d := d) h) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (Fin.castLE h i)

/-- Measurability of the second pooled split. -/
theorem measurable_twoSampleRight {d N n : ℕ} (h : n ≤ N) :
    Measurable (twoSampleRight (d := d) h) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd n j))

/-- **Measurability of the permuted two-sample statistic** in the pooled sample, for fixed
relabelling `σ`.

The split is written through `twoSampleLeft`/`twoSampleRight`, the same form as the
definition, so that the final `Measurable.comp` matches `twoSamplePermStat` up to unfolding
of that definition only. The intermediate `f` and `g` of `Measurable.comp` are given
explicitly: leaving the middle type to inference makes the unifier unfold the (large) CvM
definition and diverge. -/
theorem measurable_twoSamplePermStat {d N n : ℕ} (h : n ≤ N) (σ : Equiv.Perm (Fin N)) :
    Measurable (fun Z : Fin N → Fin d → ℝ => twoSamplePermStat h Z σ) := by
  have hreindex : Measurable (fun Z : Fin N → Fin d → ℝ => fun k => Z (σ k)) := by
    rw [measurable_pi_iff]
    intro k
    exact measurable_pi_apply (σ k)
  exact Measurable.comp
    (f := fun Z : Fin N → Fin d → ℝ =>
      (twoSampleLeft h (fun k => Z (σ k)), twoSampleRight h (fun k => Z (σ k))))
    (g := fun p : (Fin n → Fin d → ℝ) × (Fin (N - n) → Fin d → ℝ) =>
      omegaBarSqDTwoSample p.1 p.2)
    measurable_omegaBarSqDTwoSample
    ((measurable_twoSampleLeft h).comp hreindex |>.prodMk
      ((measurable_twoSampleRight h).comp hreindex))

/-- Measurability of the joint `(statistic, tie-breaker)` tuple, inverse-indexed, as a
function of the pooled sample and the whole tie-breaker family. This is the `Ξ` of the
`prod_law_invariant_of_indep` argument. -/
theorem measurable_twoSamplePermStatU_tuple {d N n : ℕ} (h : n ≤ N) :
    Measurable (fun p : (Fin N → Fin d → ℝ) × (Equiv.Perm (Fin N) → ℝ) =>
      fun σ => ((twoSamplePermStat h p.1 σ : ℝ), p.2 σ⁻¹)) := by
  apply Measurable.of_eval
  intro σ
  exact ((measurable_twoSamplePermStat h σ).comp measurable_fst).prodMk
    ((measurable_pi_apply σ⁻¹).comp measurable_snd)

/-! ## The exchangeable-pool null -/

/-- **The exchangeable-pool null, discharged from `iid` coordinates.** If the pooled sample
`Z` has independent coordinates with a common law, then reindexing the observation labels by
any permutation `σ` preserves the law of the whole pooled vector.

This is the named null hypothesis of the permutation test; every later theorem takes it as
an assumption, so the calibration result is independent of how exchangeability is obtained.
-/
theorem pooled_law_invariant_of_iid {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → Fin N → Fin d → ℝ)
    (hZmeas : ∀ i, Measurable (fun ω => Z ω i))
    (hind : iIndepFun (fun i ω => Z ω i) P)
    (hid : ∀ i, IdentDistrib (fun ω => Z ω i) (fun ω => Z ω 0) P P) :
    ∀ σ : Equiv.Perm (Fin N), P.map (fun ω i => Z ω (σ i)) = P.map Z := by
  intro σ
  have hmeas : ∀ i, AEMeasurable (fun ω => Z ω i) P := fun i => (hZmeas i).aemeasurable
  have h1 : P.map (fun ω i => Z ω i)
      = Measure.pi (fun i => P.map (fun ω => Z ω i)) :=
    hind.map_fun_eq_pi_map hmeas
  have hσ : iIndepFun (fun i ω => Z ω (σ i)) P := hind.precomp (g := σ) σ.injective
  have h2 : P.map (fun ω i => Z ω (σ i))
      = Measure.pi (fun i => P.map (fun ω => Z ω (σ i))) :=
    hσ.map_fun_eq_pi_map (fun i => hmeas (σ i))
  have hmain : P.map (fun ω i => Z ω (σ i)) = P.map (fun ω i => Z ω i) := by
    calc P.map (fun ω i => Z ω (σ i))
        = Measure.pi (fun i => P.map (fun ω => Z ω (σ i))) := h2
      _ = Measure.pi (fun i => P.map (fun ω => Z ω i)) := by
          congr 1
          funext j
          exact ((hid (σ j)).map_eq).trans ((hid j).map_eq.symm)
      _ = P.map (fun ω i => Z ω i) := h1.symm
  simpa using hmain

/-! ## Joint law-invariance of the inverse-indexed pair -/

/-- **`h_exch_inv` for the two-sample permutation test.** The pair
`σ ↦ (F (Z, σ), U σ⁻¹)` has a law invariant under left translation `σ ↦ τ * σ` of the
permutation index, where `F (Z, σ) = twoSamplePermStat h Z σ`.

The proof is the `prod_law_invariant_of_indep` pattern of
`Spatial/BlockPermutationTieRobust.lean`: with `T1 Z = Z ∘ τ` and `T2 U ρ = U (ρ * τ⁻¹)`,
the pair `(T1 Z, T2 U)` pushes the tuple forward to `σ ↦ (F (Z, τ * σ), U (τ * σ)⁻¹)`,
while `T1` preserves the law of `Z` by the exchangeable-pool null and `T2` preserves the law
of `U` by reindexing. The two transformations act on independent parts, so the joint law is
preserved. Both index identities are definitional here (because Lean's `a * b` on
`Equiv.Perm` is `a ∘ b` and `(τ * σ)⁻¹` reduces to `σ⁻¹ * τ⁻¹` for permutations); the
lemma `twoSamplePermStat_comp` records the first of them as a reusable statement. -/
theorem twoSamplePermStatU_law_invariant {d N n : ℕ} (h : n ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → Fin N → Fin d → ℝ) (U : Equiv.Perm (Fin N) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZinv : ∀ β : Equiv.Perm (Fin N), P.map (fun ω i => Z ω (β i)) = P.map Z)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin N)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : Equiv.Perm (Fin N)) :
    P.map (fun ω σ => ((twoSamplePermStat h (Z ω) σ : ℝ), U σ⁻¹ ω))
      = P.map (fun ω σ => ((twoSamplePermStat h (Z ω) (τ * σ) : ℝ), U (τ * σ)⁻¹ ω)) := by
  set Utuple : Ω → (Equiv.Perm (Fin N) → ℝ) := fun ω σ => U σ ω with hUtupledef
  have hUtuple_meas : Measurable Utuple := Measurable.of_eval hUmeas
  set Ξ : ((Fin N → Fin d → ℝ) × (Equiv.Perm (Fin N) → ℝ)) →
      (Equiv.Perm (Fin N) → ℝ × ℝ) :=
    fun zz σ => (twoSamplePermStat h zz.1 σ, zz.2 σ⁻¹) with hΞdef
  have hΞmeas : Measurable Ξ := measurable_twoSamplePermStatU_tuple h
  set T1 : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) :=
    fun z i => z (τ i) with hT1def
  set T2 : (Equiv.Perm (Fin N) → ℝ) → (Equiv.Perm (Fin N) → ℝ) :=
    fun u ρ => u (ρ * τ⁻¹) with hT2def
  have hT1meas : Measurable T1 :=
    Measurable.of_eval (fun i => measurable_pi_apply (τ i))
  have hT2meas : Measurable T2 :=
    Measurable.of_eval (fun ρ => measurable_pi_apply (ρ * τ⁻¹))
  have hT1inv : P.map (T1 ∘ Z) = P.map Z := by
    simpa [hT1def, Function.comp_def] using hZinv τ
  have hT2inv : P.map (T2 ∘ Utuple) = P.map Utuple :=
    (hUinv (Equiv.mulRight τ⁻¹)).symm
  have hprod := prod_law_invariant_of_indep Z Utuple hZmeas hUtuple_meas hindepU
    T1 T2 hT1meas hT2meas hT1inv hT2inv
  have hpair_meas : Measurable (fun ω => (T1 (Z ω), T2 (Utuple ω))) :=
    (hT1meas.comp hZmeas).prodMk (hT2meas.comp hUtuple_meas)
  have horig_meas : Measurable (fun ω => (Z ω, Utuple ω)) := hZmeas.prodMk hUtuple_meas
  have heq1 : Measure.map Ξ (Measure.map (fun ω => (T1 (Z ω), T2 (Utuple ω))) P)
      = P.map (fun ω σ => ((twoSamplePermStat h (Z ω) (τ * σ) : ℝ), U (τ * σ)⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas hpair_meas]
    rfl
  have heq2 : Measure.map Ξ (Measure.map (fun ω => (Z ω, Utuple ω)) P)
      = P.map (fun ω σ => ((twoSamplePermStat h (Z ω) σ : ℝ), U σ⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas horig_meas]
    rfl
  have hstep := congrArg (Measure.map Ξ) hprod
  rw [heq1, heq2] at hstep
  exact hstep.symm

/-! ## The permutation test -/

/-- The rejection region of the two-sample CvM permutation test at level `α`: the set of
outcomes on which the raw orbit p-value of the permuted CvM statistic is at most `α`. -/
noncomputable def twoSamplePermRejects {d N n : ℕ} (h : n ≤ N) (α : ℝ) {Ω : Type*}
    (Z : Ω → Fin N → Fin d → ℝ) : Set Ω :=
  {ω | groupPermPValue (fun σ ω' => twoSamplePermStat h (Z ω') σ) ω ≤ α}

/-- **Headline: exact finite-sample size control of the two-sample CvM permutation test.**
The raw orbit p-value of `omegaBarSqDTwoSample` over the full symmetric group on the pooled
labels controls Type I error at level `α`, with no tie assumption on the statistic.

The null hypothesis is `hZinv` (exchangeability of the pooled sample; discharged from `iid`
in `pooled_law_invariant_of_iid`). `U` is the auxiliary tie-breaker: measurable, a.s.
distinct, independent of `Z`, invariant in law under reindexing of its index. -/
theorem twoSamplePermTest_size_control {d N n : ℕ} (h : n ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → Fin N → Fin d → ℝ) (U : Equiv.Perm (Fin N) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZinv : ∀ β : Equiv.Perm (Fin N), P.map (fun ω i => Z ω (β i)) = P.map Z)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin N)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin N), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω' => twoSamplePermStat h (Z ω') σ) ω ≤ α}
      ≤ ENNReal.ofReal α := by
  have hexch : ∀ τ : Equiv.Perm (Fin N),
      P.map (fun ω σ => ((fun σ ω' => twoSamplePermStat h (Z ω') σ⁻¹) σ⁻¹ ω, U σ⁻¹ ω))
        = P.map (fun ω σ =>
            ((fun σ ω' => twoSamplePermStat h (Z ω') σ⁻¹) (τ * σ)⁻¹ ω, U (τ * σ)⁻¹ ω)) := by
    intro τ
    simpa [inv_inv] using
      twoSamplePermStatU_law_invariant h Z U hZmeas hUmeas hindepU hZinv hUinv τ
  have hinv := groupPermPValue_size_control_unconditional
    (Φ := fun σ ω => twoSamplePermStat h (Z ω) σ⁻¹) (U := U)
    (fun σ => (measurable_twoSamplePermStat h σ⁻¹).comp hZmeas) hUmeas hexch
    hU_no_ties α hαpos hαlt1
  have hset : {ω | groupPermPValue (fun σ ω' => twoSamplePermStat h (Z ω') σ) ω ≤ α}
      = {ω | groupPermPValue (fun σ ω' => twoSamplePermStat h (Z ω') σ⁻¹) ω ≤ α} := by
    ext ω
    simp only [groupPermPValue, Set.mem_ofPred_eq]
    rw [rankOfElt_inv_reindex (fun σ ω' => twoSamplePermStat h (Z ω') σ) ω]
  rw [hset]
  exact hinv

/-- **Headline, with the exchangeable-pool null discharged from `iid` coordinates.** The
pooled sample `Z` has independent coordinates with a common law (the two-sample null: both
samples are draws from one population, so the pooled vector is `iid`). -/
theorem twoSamplePermTest_size_control_of_iid {d N n : ℕ} (h : n ≤ N) [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → Fin N → Fin d → ℝ) (U : Equiv.Perm (Fin N) → Ω → ℝ)
    (hZmeas : ∀ i, Measurable (fun ω => Z ω i))
    (hind : iIndepFun (fun i ω => Z ω i) P)
    (hid : ∀ i, IdentDistrib (fun ω => Z ω i) (fun ω => Z ω 0) P P)
    (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin N)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P,
      ∀ σ₁ σ₂ : Equiv.Perm (Fin N), σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω' => twoSamplePermStat h (Z ω') σ) ω ≤ α}
      ≤ ENNReal.ofReal α :=
  twoSamplePermTest_size_control h Z U (measurable_pi_iff.mpr hZmeas) hUmeas hindepU
    (pooled_law_invariant_of_iid Z hZmeas hind hid) hUinv hU_no_ties α hαpos hαlt1

/-! ## Measurability and monotonicity of the rejection rule

The rank level sets `measurableSet_rankOfElt_eq` are already available from
`Spatial/BlockPermutationRankUniformity.lean`. The p-value wrapper below is `private` on
purpose: `CvM/SurfacePermutationTest.lean` and `CvM/StationarityRandomizationTest.lean`
already carry public copies of the same statement under the name
`measurableSet_groupPermPValue_le`, and a further public copy would be one more chance of an
import clash. -/

/-- The event that the orbit p-value is at most `α` is measurable. -/
private theorem measurableSet_groupPermPValue_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] {Φ : G → Ω → ℝ} (hΦ : ∀ σ, Measurable (Φ σ))
    (α : ℝ) : MeasurableSet {ω : Ω | groupPermPValue Φ ω ≤ α} := by
  classical
  set T : Finset ℕ := (Finset.Icc (1 : ℕ) (Fintype.card G)).filter
    (fun j => (j : ℝ) / (Fintype.card G : ℝ) ≤ α) with hTdef
  have hset : {ω : Ω | groupPermPValue Φ ω ≤ α} =
      ⋃ j ∈ T, {ω : Ω | rankOfElt Φ 1 ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hle
      refine ⟨rankOfElt Φ 1 ω, ?_, rfl⟩
      rw [hTdef, Finset.mem_filter]
      exact ⟨rankOfElt_mem_Icc Φ 1 ω, hle⟩
    · rintro ⟨j, hjT, hj⟩
      obtain ⟨hjIcc, hjle⟩ := Finset.mem_filter.mp (hTdef ▸ hjT)
      rw [show groupPermPValue Φ ω = (j : ℝ) / (Fintype.card G : ℝ) by
        unfold groupPermPValue
        rw [hj]]
      exact hjle
  rw [hset]
  refine Finset.measurableSet_biUnion T (fun j hj => ?_)
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hshift : 1 + j' = j' + 1 := by omega
  rw [hshift]
  exact measurableSet_rankOfElt_eq hΦ 1 j'

/-- **The two-sample permutation rejection region is an event.** -/
theorem measurableSet_twoSamplePermRejects {d N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (h : n ≤ N) (Z : Ω → Fin N → Fin d → ℝ) (hZmeas : Measurable Z) (α : ℝ) :
    MeasurableSet (twoSamplePermRejects h α Z) :=
  measurableSet_groupPermPValue_le
    (Φ := fun σ ω' => twoSamplePermStat h (Z ω') σ)
    (fun σ => (measurable_twoSamplePermStat h σ).comp hZmeas) α

/-- **The rejection region is monotone in the level.** -/
theorem twoSamplePermRejects_mono {d N n : ℕ} (h : n ≤ N) {Ω : Type*}
    (Z : Ω → Fin N → Fin d → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    twoSamplePermRejects h α₁ Z ⊆ twoSamplePermRejects h α₂ Z :=
  fun _ hω => le_trans hω hα

end SteinGate
