/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact finite-sample randomization test for toroidal-shift stationarity

**Purpose.** `CvM/IsotropyCvM.lean` defines the finite toroidal-shift stationarity
discrepancy `omegaBarSqDStationarity X S` (the corner-averaged CvM distance between the
empirical copula of `X` and that of its translates by the shifts in `S`) but records as
open the calibration of that statistic. This file closes the *finite-sample* calibration:
it builds the exact randomization test driven by the **finite toroidal shift group**
`(ℤ/M)^d`, acting on a dataset by translating every point, and proves that the raw orbit
p-value controls Type I error at level `α` exactly, with no tie-breaking assumption on
the statistic itself.

**Positioning — what this is and is not.**
- It *is* a finite-sample, distribution-free size-control theorem for the stationarity
  discrepancy under the null that the data law is invariant under every shift of the
  finite group `(ℤ/M)^d`. The tie-robustness is inherited from
  `Spatial/GenericGroupRandomizationTest.lean`; the only extra input is that the finite
  group acts on the sample space by *measure-preserving* maps (hypothesis `hXinv`), which
  is the honest null "the data law is stationary on the torus".
- It is *not* a power or consistency statement, and it says nothing about `M → ∞` or
  about shifts with irrational coordinates. It is also not a rotation-isotropy test:
  the acting group is a finite translation group, matching `omegaBarSqDStationarity`'s
  own scope note.
- The auxiliary tie-breaker `U` is **not** a modelling assumption on the statistic: it is
  an analyst-supplied randomization (e.g. iid `Uniform(0,1)` draws indexed by the group),
  and the theorem certifies the *raw* p-value of `omegaBarSqDStationarity`, not a
  modified one. See the header of `GenericGroupRandomizationTest.lean`.

**Group conventions.** `G := Fin d → Multiplicative (ZMod M)` is the additive group
`(ℤ/M)^d` written multiplicatively so that the generic engine's `Group` structure
applies (`[NeZero M]`, i.e. `0 < M`, is required for `ZMod M` to be finite). The index
`g` maps to the real shift vector `shiftVec g k = (g k).val / M`, and
`shiftSample g X = toroidalShiftDataset X (shiftVec g)`. The action is a *right* action
in the engine's orientation:

  `shiftSample (g * h) X = shiftSample h (shiftSample g X)`   (`shiftSample_mul`)

so an inverse index `(τ * σ)⁻¹` splits as `shiftSample σ⁻¹ ∘ shiftSample τ⁻¹`, which is
exactly the reparametrization `h_exch_inv` needs.

**Roadmap.**

- ✔ `ShiftIndex` — the finite group `(ℤ/M)^d`
- ✔ `shiftVec`, `fract_div_add_div` — the real shift vector and its mod-`1` arithmetic
- ✔ `card_shiftIndex` — `|G| = M^d`, so the p-value lives on the grid `1/M^d`
- ✔ `shiftSample`, `stationarityPermStat` — the group action and the statistic family
- ✔ `shiftVec_mul`, `shiftSample_mul` — `shiftSample (g * h) = shiftSample h ∘ shiftSample g`
- ✔ `shiftSample_one`, `shiftSample_one_of_mem_Ico` — the identity index wraps into
  `[0,1)`, and is the identity on data already there (the only sense in which
  `shiftSample 0 = id`: `toroidalShift` is defined by `Int.fract`, which is idempotent but
  not the identity on raw reals, so the unqualified statement is false)
- ✔ `shiftSample_inv_mul` — `shiftSample g⁻¹ ∘ shiftSample g = shiftSample 1`
- ✔ `measurable_shiftSample`, `measurable_stationarityPermStat` — measurability
- ✔ `stationarityPermStatU_inv_tuple_law_invariant` — joint law-invariance of the
  inverse-indexed `(statistic, tie-breaker)` tuple, via `prod_law_invariant_of_indep`
- ✔ `stationarityPermTest_size_control` — **the headline**: exact level-`α` size control
  for the raw orbit p-value of `omegaBarSqDStationarity`
- ✔ `measurableSet_groupPermPValue_le`, `measurableSet_stationarityPermTest_rejects` —
  the rejection event is measurable
- ✔ `stationarityPermTest_rejects_mono` — monotonicity in `α`
- ✔ `map_shiftSample_dataMeasure`, `stationarityPermTest_size_control_of_map_dataMeasure` —
  the null is inhabited: iid product-uniform data satisfies `hXinv`
- ⏳ constructing the auxiliary `U` inside a given probability space (it is supplied as a
  hypothesis here, exactly as in the engine)
- ✗ power, consistency, `M → ∞`, irrational shifts — out of scope
-/

import Mathlib
import SteinGate.Spatial.BlockPermutationRankUniformity
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.GenericGroupRandomizationTest
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.CvM.IsotropyCvM
import SteinGate.CvM.StatisticalTestExistenceAndExtensions

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ## The finite toroidal shift group `(ℤ/M)^d` -/

/-- The finite shift index group `(ℤ/M)^d`, written multiplicatively: multiplication is
pointwise addition of residues. `[NeZero M]` (equivalently `0 < M`) is needed so that
`ZMod M` is finite; the definitions `shiftVec`, `shiftSample` and `stationarityPermStat`
below do not need it. -/
abbrev ShiftIndex (d M : ℕ) := Fin d → Multiplicative (ZMod M)

variable {d n M : ℕ}

/-- The real shift vector attached to an index `g`: coordinate `k` is translated by
`(g k).val / M ∈ [0, 1)`. -/
noncomputable def shiftVec (g : ShiftIndex d M) : Fin d → ℝ :=
  fun k => ((Multiplicative.toAdd (g k)).val : ℝ) / M

/-- The shift of a dataset by the index `g`. -/
noncomputable def shiftSample (g : ShiftIndex d M) (X : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  toroidalShiftDataset X (shiftVec g)

/-- The stationarity CvM statistic evaluated on the shift of `X` by `g`: the
`g`-indexed member of the randomization orbit. -/
noncomputable def stationarityPermStat (S : Finset (Fin d → ℝ))
    (X : Fin n → Fin d → ℝ) (g : ShiftIndex d M) : ℝ :=
  omegaBarSqDStationarity (shiftSample g X) S

/-- The identity index carries the zero shift. -/
theorem shiftVec_one : shiftVec (d := d) (M := M) (1 : ShiftIndex d M) = fun _ => 0 := by
  funext k
  simp [shiftVec]

/-- The identity index performs one toroidal wrapping and nothing else. This is why the
literal statement `shiftSample 1 = id` cannot hold on raw `ℝ`-valued data: `toroidalShift`
is built from `Int.fract`, which is idempotent but not the identity off `[0,1)`. -/
theorem shiftSample_one (X : Fin n → Fin d → ℝ) :
    shiftSample (1 : ShiftIndex d M) X = fun i k => Int.fract (X i k) := by
  unfold shiftSample
  rw [shiftVec_one]
  funext i k
  simp [toroidalShiftDataset, toroidalShift]

/-- The identity index acts as the identity on data already in the half-open unit cube. -/
theorem shiftSample_one_of_mem_Ico (X : Fin n → Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1) :
    shiftSample (1 : ShiftIndex d M) X = X := by
  rw [shiftSample_one]
  funext i k
  exact fract_eq_self_of_mem_Ico (hX i k)

/-- Measurability of a shift of the dataset. -/
theorem measurable_shiftSample (g : ShiftIndex d M) :
    Measurable (fun X : Fin n → Fin d → ℝ => shiftSample g X) :=
  measurable_toroidalShiftDataset (shiftVec g)

/-- Measurability of the statistic family in the data, at a fixed index. -/
theorem measurable_stationarityPermStat (S : Finset (Fin d → ℝ)) (g : ShiftIndex d M) :
    Measurable (fun X : Fin n → Fin d → ℝ => stationarityPermStat S X g) :=
  (measurable_omegaBarSqDStationarity S).comp (measurable_shiftSample g)

/-- The product-uniform dataset law is invariant under every shift of the finite group. -/
theorem map_shiftSample_dataMeasure (g : ShiftIndex d M) :
    Measure.map (fun X : Fin n → Fin d → ℝ => shiftSample g X) (dataMeasure n d)
      = dataMeasure n d :=
  (toroidalShiftDataset_measurePreserving (d := d) (n := n) (shiftVec g)).map_eq

section WithModulus

variable [NeZero M]

/-- The modulus is positive: the `[NeZero M]` section hypothesis in disguise. -/
theorem shiftIndex_mod_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)

/-- The group has `M ^ d` elements, so the orbit p-value lives on the grid
`{1/M^d, …, 1}`. -/
theorem card_shiftIndex : Fintype.card (ShiftIndex d M) = M ^ d := by
  simp

/-- **The mod-`1` arithmetic of the shift group.** Adding two shift coordinates
`a/M`, `b/M` and wrapping once gives the coordinate of the residue `a + b`. This is the
only arithmetic input to the group law `shiftSample_mul`. -/
theorem fract_div_add_div (a b : ZMod M) :
    Int.fract ((a.val : ℝ) / M + (b.val : ℝ) / M) = ((a + b).val : ℝ) / M := by
  have hM : 0 < M := shiftIndex_mod_pos (M := M)
  have hval : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one (by exact_mod_cast hM), hval]
    exact_mod_cast Nat.mod_lt _ hM
  · refine ⟨((a.val + b.val) / M : ℕ), ?_⟩
    have hcast : ((a + b).val : ℝ) + (M : ℝ) * (((a.val + b.val) / M : ℕ) : ℝ)
        = (a.val : ℝ) + (b.val : ℝ) := by
      rw [hval]
      have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.mod_add_div (a.val + b.val) M)
      push_cast at h
      linarith
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hgoal : (a.val : ℝ) / M + (b.val : ℝ) / M - ((a + b).val : ℝ) / M
        = (((a.val + b.val) / M : ℕ) : ℝ) := by
      field_simp
      linarith
    simpa only [Int.cast_natCast] using hgoal

/-- Multiplication of indices adds shift vectors modulo `1`. -/
theorem shiftVec_mul (g h : ShiftIndex d M) :
    shiftVec (d := d) (M := M) (g * h) =
      fun k => Int.fract (shiftVec g k + shiftVec h k) := by
  funext k
  simp only [shiftVec, Pi.mul_apply, toAdd_mul]
  exact (fract_div_add_div (M := M) _ _).symm

/-- **The group law, in the engine's orientation.** Shifting by `g * h` is shifting by
`g` and then by `h`; equivalently `g ↦ shiftSample g` is an anti-homomorphism into the
monoid of self-maps of the dataset space. -/
theorem shiftSample_mul (g h : ShiftIndex d M) (X : Fin n → Fin d → ℝ) :
    shiftSample (g * h) X = shiftSample h (shiftSample g X) := by
  unfold shiftSample
  rw [shiftVec_mul]
  exact (toroidalShiftDataset_comp X (shiftVec g) (shiftVec h)).symm

/-- The inverse-index law: shifting by `g` and then by `g⁻¹` returns the wrapped data. -/
theorem shiftSample_inv_mul (g : ShiftIndex d M) (X : Fin n → Fin d → ℝ) :
    shiftSample g⁻¹ (shiftSample g X) = shiftSample (1 : ShiftIndex d M) X := by
  rw [← shiftSample_mul, mul_inv_cancel]

/-- The orbit p-value of the toroidal-shift stationarity test at the sample point `ω`.
This is the raw group-permutation p-value of the statistic family
`g ↦ omegaBarSqDStationarity (shiftSample g (X ω)) S`; it is *not* tie-corrected. -/
noncomputable def stationarityPermPValue (M : ℕ) [NeZero M] {Ω : Type*}
    (S : Finset (Fin d → ℝ)) (X : Ω → Fin n → Fin d → ℝ) (ω : Ω) : ℝ :=
  groupPermPValue (G := ShiftIndex d M) (fun g ω' => stationarityPermStat S (X ω') g) ω

/-- Unfolding lemma: the stationarity p-value is the engine's `groupPermPValue` applied to
the statistic family `g ↦ omegaBarSqDStationarity (shiftSample g (X ω)) S`. -/
theorem stationarityPermPValue_eq {Ω : Type*} (S : Finset (Fin d → ℝ))
    (X : Ω → Fin n → Fin d → ℝ) (ω : Ω) :
    stationarityPermPValue M S X ω
      = groupPermPValue (G := ShiftIndex d M)
          (fun g ω' => stationarityPermStat S (X ω') g) ω := rfl

/-! ## Joint law-invariance of the inverse-indexed orbit

The engine wants the *inverse-indexed* family `σ ↦ Φ σ⁻¹` to have a joint law with the
tie-breaker that is invariant under left translation of the index. The computation is:

  `Φ (τ * σ)⁻¹ X = stationarityPermStat S (shiftSample (τ * σ)⁻¹ X)`
                `= stationarityPermStat S (shiftSample σ⁻¹ (shiftSample τ⁻¹ X))`
                `= Φ σ⁻¹ (shiftSample τ⁻¹ X)`,

using `shiftSample_mul` and commutativity of `(ℤ/M)^d`. So the family at `τ * σ` is the
family at `σ` evaluated at the fixed shift `shiftSample τ⁻¹ X`, whose law is `P.map X` by
`hXinv`; `prod_law_invariant_of_indep` glues that with the tie-breaker's own invariance.
-/

/-- **The index identity behind the reparametrization.** -/
theorem stationarityPermStat_inv_mul_apply (S : Finset (Fin d → ℝ))
    (X : Fin n → Fin d → ℝ) (τ σ : ShiftIndex d M) :
    stationarityPermStat S (shiftSample τ⁻¹ X) σ⁻¹
      = stationarityPermStat S X (τ * σ)⁻¹ := by
  unfold stationarityPermStat
  rw [← shiftSample_mul (g := τ⁻¹) (h := σ⁻¹), mul_inv_rev, mul_comm]

/-- **Joint (statistic, tie-breaker) law-invariance for the stationarity orbit.** Given
shift-invariance of the data law (`hXinv`), independence of the data from an auxiliary
tie-breaker `U` whose tuple law is invariant under reindexing (`hUinv`), the
inverse-indexed pair `(stationarityPermStat S X σ⁻¹, U σ⁻¹)` has a joint law invariant
under left translation of the index. -/
theorem stationarityPermStatU_inv_tuple_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset (Fin d → ℝ))
    (X : Ω → Fin n → Fin d → ℝ) (U : ShiftIndex d M → Ω → ℝ)
    (hXmeas : Measurable X) (hUmeas : ∀ σ, Measurable (U σ))
    (hXinv : ∀ g : ShiftIndex d M, P.map (fun ω => shiftSample g (X ω)) = P.map X)
    (hindepU : IndepFun X (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (ShiftIndex d M),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : ShiftIndex d M) :
    P.map (fun ω σ => (stationarityPermStat S (X ω) σ⁻¹, U σ⁻¹ ω))
      = P.map (fun ω σ => (stationarityPermStat S (X ω) (τ * σ)⁻¹, U (τ * σ)⁻¹ ω)) := by
  set Utuple : Ω → (ShiftIndex d M → ℝ) := fun ω σ => U σ ω with hUtupledef
  have hUtuple_meas : Measurable Utuple := Measurable.of_eval hUmeas
  -- the readout: dataset and tie-breaker tuple ↦ the inverse-indexed pair family
  set Ξ : (Fin n → Fin d → ℝ) × (ShiftIndex d M → ℝ) →
      (ShiftIndex d M → ℝ × ℝ) :=
    fun z σ => (stationarityPermStat S z.1 σ⁻¹, z.2 σ⁻¹) with hΞdef
  have hΞmeas : Measurable Ξ := by
    apply Measurable.of_eval
    intro σ
    exact ((measurable_stationarityPermStat S σ⁻¹).comp measurable_fst).prodMk
      ((measurable_pi_apply σ⁻¹).comp measurable_snd)
  -- the two separately law-preserving transformations
  set T1 : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ) := fun Y => shiftSample τ⁻¹ Y
    with hT1def
  set T2 : (ShiftIndex d M → ℝ) → (ShiftIndex d M → ℝ) :=
    fun u σ => u (σ * τ⁻¹) with hT2def
  have hT1meas : Measurable T1 := measurable_shiftSample τ⁻¹
  have hT2meas : Measurable T2 := Measurable.of_eval (fun σ => measurable_pi_apply (σ * τ⁻¹))
  have hT1inv : P.map (T1 ∘ X) = P.map X := hXinv τ⁻¹
  have hT2inv : P.map (T2 ∘ Utuple) = P.map Utuple :=
    (hUinv (Equiv.mulRight τ⁻¹)).symm
  have hprod := prod_law_invariant_of_indep X Utuple hXmeas hUtuple_meas hindepU
    T1 T2 hT1meas hT2meas hT1inv hT2inv
  have hpair_meas : Measurable (fun ω => (T1 (X ω), T2 (Utuple ω))) :=
    (hT1meas.comp hXmeas).prodMk (hT2meas.comp hUtuple_meas)
  have horig_meas : Measurable (fun ω => (X ω, Utuple ω)) := hXmeas.prodMk hUtuple_meas
  have hfun1 : (Ξ ∘ fun ω => (T1 (X ω), T2 (Utuple ω)))
      = (fun ω σ => (stationarityPermStat S (X ω) (τ * σ)⁻¹, U (τ * σ)⁻¹ ω)) := by
    funext ω σ
    have hstat : stationarityPermStat S (shiftSample τ⁻¹ (X ω)) σ⁻¹
        = stationarityPermStat S (X ω) (τ * σ)⁻¹ :=
      stationarityPermStat_inv_mul_apply S (X ω) τ σ
    have hinv : (σ⁻¹ * τ⁻¹) = (τ * σ)⁻¹ := by rw [mul_inv_rev]
    simp only [Function.comp_apply, hΞdef, hT1def, hT2def, hUtupledef, hstat, hinv]
  have heq1 : Measure.map Ξ (Measure.map (fun ω => (T1 (X ω), T2 (Utuple ω))) P)
      = P.map (fun ω σ => (stationarityPermStat S (X ω) (τ * σ)⁻¹, U (τ * σ)⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas hpair_meas, hfun1]
  have hfun2 : (Ξ ∘ fun ω => (X ω, Utuple ω))
      = (fun ω σ => (stationarityPermStat S (X ω) σ⁻¹, U σ⁻¹ ω)) := by
    funext ω σ
    simp only [Function.comp_apply, hΞdef, hUtupledef]
  have heq2 : Measure.map Ξ (Measure.map (fun ω => (X ω, Utuple ω)) P)
      = P.map (fun ω σ => (stationarityPermStat S (X ω) σ⁻¹, U σ⁻¹ ω)) := by
    rw [Measure.map_map hΞmeas horig_meas, hfun2]
  have hstep := congrArg (Measure.map Ξ) hprod
  rw [heq1, heq2] at hstep
  exact hstep.symm

/-! ## The randomization test -/

/-- **Headline: exact level-`α` size control for the toroidal-shift stationarity test.**
Under the shift-invariance null `hXinv`, with an auxiliary tie-breaker `U` that is
independent of the data, a.s. distinct, and law-invariant under reindexing, the raw orbit
p-value of `stationarityPermStat S X ·` satisfies `P(p ≤ α) ≤ α` for every `α ∈ (0,1)`.
No distinctness assumption is made on the statistic itself.

Note on `hUinv`: only the right translations `Equiv.mulRight τ⁻¹` are consumed, so the
full-permutation form is stronger than necessary; it is the natural hypothesis for an iid
auxiliary family and keeps the interface aligned with
`Spatial/BlockPermutationTieRobust.lean`. -/
theorem stationarityPermTest_size_control
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset (Fin d → ℝ))
    (X : Ω → Fin n → Fin d → ℝ) (U : ShiftIndex d M → Ω → ℝ)
    (hXmeas : Measurable X) (hUmeas : ∀ σ, Measurable (U σ))
    (hXinv : ∀ g : ShiftIndex d M, P.map (fun ω => shiftSample g (X ω)) = P.map X)
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : ShiftIndex d M, σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (hindepU : IndepFun X (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (ShiftIndex d M),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | stationarityPermPValue M S X ω ≤ α} ≤ ENNReal.ofReal α := by
  change P {ω | groupPermPValue
    (fun g ω' => stationarityPermStat S (X ω') g) ω ≤ α} ≤ ENNReal.ofReal α
  refine groupPermPValue_size_control_unconditional
    (fun g ω => stationarityPermStat S (X ω) g) U
    (fun g => (measurable_stationarityPermStat S g).comp hXmeas) hUmeas ?_ hU_no_ties
    α hαpos hαlt1
  intro τ
  exact stationarityPermStatU_inv_tuple_law_invariant S X U hXmeas hUmeas hXinv
    hindepU hUinv τ

/-! ## Measurability and monotonicity of the rejection region -/

/-- The rejection region of any group randomization test with a measurable statistic
family is measurable: the rank is a finite-cardinality counting function, so
`{p ≤ α}` is a finite union of rank level sets. -/
theorem measurableSet_groupPermPValue_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Ω : Type*} [MeasurableSpace Ω] {Φ : G → Ω → ℝ}
    (hΦmeas : ∀ σ, Measurable (Φ σ)) (α : ℝ) :
    MeasurableSet {ω : Ω | groupPermPValue Φ ω ≤ α} := by
  set T : Finset ℕ := (Finset.Icc (1 : ℕ) (Fintype.card G)).filter
    (fun j => (j : ℝ) / (Fintype.card G : ℝ) ≤ α) with hTdef
  have hset : {ω : Ω | groupPermPValue Φ ω ≤ α} =
      ⋃ j ∈ T, {ω : Ω | rankOfElt Φ 1 ω = j} := by
    ext ω
    constructor
    · intro hle
      rw [Set.mem_iUnion]
      refine ⟨rankOfElt Φ 1 ω, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (Finset.mem_Icc.mp (rankOfElt_mem_Icc Φ 1 ω)), hle⟩
    · intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨j, hmem⟩ := hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨hjT, hj⟩ := hmem
      have hjle : (j : ℝ) / (Fintype.card G : ℝ) ≤ α := (Finset.mem_filter.mp hjT).2
      change (rankOfElt Φ 1 ω : ℝ) / (Fintype.card G : ℝ) ≤ α
      rw [hj]
      exact hjle
  rw [hset]
  refine Finset.measurableSet_biUnion T (fun j hj => ?_)
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hshift : 1 + j' = j' + 1 := by omega
  rw [hshift]
  exact measurableSet_rankOfElt_eq hΦmeas 1 j'

/-- The rejection event of the toroidal-shift stationarity test is measurable. -/
theorem measurableSet_stationarityPermTest_rejects
    {Ω : Type*} [MeasurableSpace Ω]
    (S : Finset (Fin d → ℝ)) (X : Ω → Fin n → Fin d → ℝ) (hXmeas : Measurable X) (α : ℝ) :
    MeasurableSet {ω : Ω | stationarityPermPValue M S X ω ≤ α} :=
  measurableSet_groupPermPValue_le
    (Φ := fun g ω => stationarityPermStat S (X ω) g)
    (fun g => (measurable_stationarityPermStat S g).comp hXmeas) α

/-- The rejection probability of the stationarity test is monotone in the level `α`. -/
theorem stationarityPermTest_rejects_mono
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset (Fin d → ℝ)) (X : Ω → Fin n → Fin d → ℝ) :
    Monotone (fun α : ℝ => P {ω : Ω | stationarityPermPValue M S X ω ≤ α}) := by
  intro α β hαβ
  apply measure_mono
  intro ω hω
  exact le_trans hω hαβ

/-- **Size control under the concrete product-uniform null.** If the data law is the
product-uniform law on `[0,1)^{n×d}`, the shift-invariance hypothesis `hXinv` of
`stationarityPermTest_size_control` is automatic. This witnesses that the theorem's null
is satisfiable, so the size-control statement is not vacuous. -/
theorem stationarityPermTest_size_control_of_map_dataMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset (Fin d → ℝ))
    (X : Ω → Fin n → Fin d → ℝ) (U : ShiftIndex d M → Ω → ℝ)
    (hXmeas : Measurable X) (hUmeas : ∀ σ, Measurable (U σ))
    (hXlaw : P.map X = dataMeasure n d)
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : ShiftIndex d M, σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (hindepU : IndepFun X (fun ω σ => U σ ω) P)
    (hUinv : ∀ ρ : Equiv.Perm (ShiftIndex d M),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | stationarityPermPValue M S X ω ≤ α} ≤ ENNReal.ofReal α := by
  refine stationarityPermTest_size_control S X U hXmeas hUmeas (fun g => ?_) hU_no_ties
    hindepU hUinv α hαpos hαlt1
  calc P.map (fun ω => shiftSample g (X ω))
      = Measure.map (fun X => shiftSample g X) (P.map X) := by
        rw [Measure.map_map (measurable_shiftSample g) hXmeas]; rfl
    _ = Measure.map (fun X => shiftSample g X) (dataMeasure n d) := by rw [hXlaw]
    _ = dataMeasure n d := map_shiftSample_dataMeasure g
    _ = P.map X := by rw [hXlaw]

end WithModulus

end SteinGate
