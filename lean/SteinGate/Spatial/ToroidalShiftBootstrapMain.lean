/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The assembled toroidal shift randomization test: rank uniformity, size, exactness

**Purpose.** `ToroidalShiftBootstrap.lean` proves exact size control *conditionally* on
`ToroidallyExchangeable (allStats_rand X shifts) P` and the no-ties lemmas
(`allStats_rand_no_ties_general_n`, `allStats_rand_exch_swap`) discharge its two inputs, but no
single declaration states the assembled result. This file assembles it, and adds

* the definitional bridge between the bootstrap p-value and the tie-robust exceedance p-value
  `tuplePValue`;
* a tie-robust size bound that does not use the no-ties theorem at all;
* the exactness statement `P{pval = (k+1)/(B+1)} = 1/(B+1)`.

All hypotheses are: `0 < d`, `0 < n`, `0 < B` (the tie-robust bound only needs `0 < B`) and that
`(X, shifts)` is distributed as `dataMeasure n d ⊗ shiftMeasure dᴮ`. Measurability of the data and
of the shifts is derived from that hypothesis rather than assumed.

Roadmap: `toroidalShift_rankUniform` ✔, `toroidalShiftBootstrap_sizeControl` ✔,
`toroidalShiftBootstrapPValue_rand_eq_tuplePValue` ✔, `toroidalShiftBootstrap_sizeControl_tieRobust` ✔,
`toroidalShiftBootstrap_pValue_eq_prob` ✔.
-/
import Mathlib
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.Spatial.ExchangeableTupleTieRobust
import SteinGate.Spatial.GeneralNHAtomlessWiring
import SteinGate.Spatial.GeneralNTwoShiftHAtomlessWiring

namespace SteinGate

open MeasureTheory

/-- The null model: data and shifts jointly distributed as `dataMeasure n d ⊗ shiftMeasure dᴮ`. -/
def NullModel {n d B : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ) : Prop :=
  MeasurePreserving (fun ω => ((fun i k => X i ω k), (fun b k => shifts b ω k))) P
    ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))

theorem NullModel.measurable_data {n d B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → Fin d → ℝ} {shifts : Fin B → Ω → Fin d → ℝ}
    (h : NullModel P X shifts) (i : Fin n) : Measurable (X i) := by
  have := (measurable_pi_apply i).comp h.measurable.fst
  exact this

theorem NullModel.measurable_shift {n d B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → Fin d → ℝ} {shifts : Fin B → Ω → Fin d → ℝ}
    (h : NullModel P X shifts) (b : Fin B) : Measurable (shifts b) := by
  have := (measurable_pi_apply b).comp h.measurable.snd
  exact this

/-- **Exact rank uniformity.** Under the null model, for every `n ≥ 1`, `d ≥ 1`, `B ≥ 1`, the
upper rank of the observed statistic among the `B+1` toroidally shifted statistics is exactly
uniform. -/
theorem toroidalShift_rankUniform {n d B : ℕ} (hd : 0 < d) (hn : 0 < n) (hB : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hmp : NullModel P X shifts) :
    ToroidallyExchangeable (allStats_rand X shifts) P := by
  have hmeas : ∀ b, Measurable (allStats_rand X shifts b) :=
    allStats_rand_measurable X shifts hmp.measurable_data hmp.measurable_shift
  exact rank_uniform_of_exchangeable_continuous (allStats_rand X shifts) hmeas
    (fun i => allStats_rand_exch_swap hB X shifts hmp i)
    (allStats_rand_no_ties_general_n hd hn hB X shifts hmp) hB

/-- **Exact size control**, unconditional on the rank-uniformity hypothesis. -/
theorem toroidalShiftBootstrap_sizeControl {n d B : ℕ} (hd : 0 < d) (hn : 0 < n) (hB : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hmp : NullModel P X shifts) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    P {ω | toroidalShiftBootstrapPValue_rand X shifts ω ≤ α} ≤ ENNReal.ofReal α :=
  toroidalShiftBootstrap_size_control X shifts hmp.measurable_data hmp.measurable_shift hB
    (toroidalShift_rankUniform hd hn hB X shifts hmp) α h0 h1

/-- The bootstrap p-value is the raw exceedance-count p-value of the `(B+1)`-tuple of statistics
at coordinate `0`. -/
theorem toroidalShiftBootstrapPValue_rand_eq_tuplePValue {n d B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ) (ω : Ω) :
    toroidalShiftBootstrapPValue_rand X shifts ω = tuplePValue (allStats_rand X shifts) 0 ω := by
  unfold toroidalShiftBootstrapPValue_rand toroidalShiftBootstrapPValue tuplePValue
    tupleUpperRank tupleUpperRankFn
  have hcard : ((Finset.univ : Finset (Fin (B+1))).filter
      (fun j => allStats_rand X shifts j ω ≥ allStats_rand X shifts 0 ω)).card
      = ((Finset.univ : Finset (Fin B)).filter (fun b =>
          stat (toroidalShiftDataset (fun i k => X i ω k) (fun k => shifts b ω k))
            ≥ stat (fun i k => X i ω k))).card + 1 := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [allStats_rand, allStats_zero, allStats_succ, ge_iff_le, le_refl, ite_true]
    rw [add_comm]
  rw [hcard]
  push_cast
  rfl

/-- **Tie-robust validity.** The size bound holds for every `0 ≤ α ≤ 1` with no no-ties
hypothesis: it uses only swap-invariance of the law of the tuple of statistics. -/
theorem toroidalShiftBootstrap_sizeControl_tieRobust {n d B : ℕ} (hB : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hmp : NullModel P X shifts) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    P {ω | toroidalShiftBootstrapPValue_rand X shifts ω ≤ α} ≤ ENNReal.ofReal α := by
  have : NeZero (B+1) := ⟨by omega⟩
  have hmeas : ∀ b, Measurable (allStats_rand X shifts b) :=
    allStats_rand_measurable X shifts hmp.measurable_data hmp.measurable_shift
  have := tuplePValue_size_control_of_swap_invariant (allStats_rand X shifts) hmeas
    (fun i => allStats_rand_exch_swap hB X shifts hmp i) α h0 h1
  simpa [toroidalShiftBootstrapPValue_rand_eq_tuplePValue] using this

/-- **Exactness.** Each attainable value `(k+1)/(B+1)`, `k = 0, …, B`, of the p-value has
probability exactly `1/(B+1)`. -/
theorem toroidalShiftBootstrap_pValue_eq_prob {n d B : ℕ} (hd : 0 < d) (hn : 0 < n) (hB : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hmp : NullModel P X shifts) (k : ℕ) (hk : k ≤ B) :
    P {ω | toroidalShiftBootstrapPValue_rand X shifts ω = ((k : ℝ) + 1) / ((B : ℝ) + 1)}
      = ENNReal.ofReal (1 / ((B : ℝ) + 1)) := by
  have hU := toroidalShift_rankUniform hd hn hB X shifts hmp k hk
  have : NeZero (B+1) := ⟨by omega⟩
  have hpos : ((B : ℝ) + 1) ≠ 0 := by positivity
  have hset : {ω | toroidalShiftBootstrapPValue_rand X shifts ω = ((k : ℝ) + 1) / ((B : ℝ) + 1)}
      = {ω | (Finset.filter
            (fun b : Fin (B+1) => allStats_rand X shifts b ω ≥ allStats_rand X shifts 0 ω)
            Finset.univ).card = k + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, toroidalShiftBootstrapPValue_rand_eq_tuplePValue, tuplePValue,
      tupleUpperRank, tupleUpperRankFn]
    push_cast
    rw [div_left_inj' hpos]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [hset]
  exact hU

end SteinGate

#print axioms SteinGate.toroidalShift_rankUniform
#print axioms SteinGate.toroidalShiftBootstrap_sizeControl
#print axioms SteinGate.toroidalShiftBootstrapPValue_rand_eq_tuplePValue
#print axioms SteinGate.toroidalShiftBootstrap_sizeControl_tieRobust
#print axioms SteinGate.toroidalShiftBootstrap_pValue_eq_prob
