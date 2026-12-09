/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `hAtomless` closed for general `n`, at the `(0, c.succ)` pair family

Plan-id: SB-SAC-B13 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Sixth and final step of this strand: wires `omegaBarSqD_shift_atom_null`
(`GeneralNShiftAtomNull.lean`) into `allStats_rand_no_ties`'s (`ToroidalShiftBootstrap.lean`)
`hAtomless` hypothesis, for the `(0, c.succ)` / `(c.succ, 0)` pair family, at general
`n ≥ 1`, `d ≥ 1`, any `B`. This is the direct generalization of
`ToroidalShiftRegionDecomposition.lean`'s `hAtomless_zero_succ_n1` /
`hAtomless_succ_zero_n1` (`n = 1`) to arbitrary `n`.

**Proof route.**
1. `goodSet_X_ae`: a.e. dataset `X` has all coordinates in `[0,1)` — the nested
   analogue of `GeneralNShiftAtomNull.lean`'s `goodSet_s_ae`, via
   `Measure.tendsto_eval_ae_ae` applied to `dataMeasure`'s outer `Fin n` factor.
2. `measurable_toroidalShiftDataset_pair`: `toroidalShiftDataset` is measurable jointly
   in `(X, s)`.
3. `omegaBarSqD_shift_atom_null_prod`: the genuinely hard content, general `n`. Under
   `(dataMeasure n d).prod (shiftMeasure d)`, the event
   `{(X,s) : omegaBarSqD (shift X s) = omegaBarSqD X}` is null — by Tonelli
   (`Measure.prod_apply`), reducing to `omegaBarSqD_shift_atom_null` applied at a.e. `X`.
4. `hAtomless_zero_succ_general_n`: marginalizes the joint `(data, all B shifts)`
   measure down to `(data, shift c)` via `measurePreserving_eval` on the shift factor
   ALONE — unlike the `n = 1` file, no data-side marginalization is needed here, since
   `allStats · · 0` and `allStats · · c.succ` both already depend on the full `n`-point
   dataset, not a sub-coordinate.
5. `hAtomless_succ_zero_general_n`: the symmetric closure, via negation.

**What this file does NOT establish.** `hAtomless`'s FULL statement requires ALL pairs
`i ≠ j` in `Fin (B+1)`, not just those involving index `0` — the remaining `(c₁.succ,
c₂.succ)` pairs (`c₁ ≠ c₂`, comparing two DIFFERENT shifted replicates against each
other, neither the base) are a genuinely different, harder case. At `n = 1`, this
required an entire separate file (`ToroidalShiftTwoShiftRegionDecomposition.lean`, ~700
lines) with its own witness-based argument; the general-`n` analogue of that file is
NOT attempted here and remains open. Consequently `allStats_rand_no_ties_n1_B1`-style
full discharge (which only works because `B = 1` makes the `(0, c.succ)` family
*exhaustive*) does not carry over to general `n`, `B` without that further work. -/
import SteinGate.Spatial.GeneralNShiftAtomNull

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-- A.e. dataset `X` has all coordinates in `[0,1)`, since `dataMeasure` is built from
`uniformOnUnitInterval`. -/
theorem goodSet_X_ae {n d : ℕ} :
    ∀ᵐ X : Fin n → Fin d → ℝ ∂(dataMeasure n d), ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ y : Fin d → ℝ ∂(Measure.pi fun _ : Fin d => uniformOnUnitInterval),
      ∀ k, y k ∈ Set.Ico (0:ℝ) 1 := goodSet_s_ae
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => Measure.pi fun _ : Fin d => uniformOnUnitInterval)
    (i := i)).eventually h

/-- `toroidalShiftDataset` is measurable jointly in `(X, s)`. -/
theorem measurable_toroidalShiftDataset_pair {n d : ℕ} :
    Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => toroidalShiftDataset q.1 q.2) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro k
  have h1 : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.1 i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  unfold toroidalShiftDataset toroidalShift
  exact measurable_fract.comp (h1.add h2)

/-- **The genuinely hard content, general `n`.** Under the product measure
`(dataMeasure n d).prod (shiftMeasure d)`, the event
`{(X,s) | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}` is null — via
Tonelli's theorem: the slice at fixed `X` has `shiftMeasure d`-measure `0` for a.e.
`X` (`omegaBarSqD_shift_atom_null`, applied at every `X` satisfying `goodSet_X_ae`). -/
theorem omegaBarSqD_shift_atom_null_prod {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ((dataMeasure n d).prod (shiftMeasure d))
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
        omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1} = 0 := by
  have hmeas : MeasurableSet {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
      omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1} := by
    have h1 : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
        omegaBarSqD (toroidalShiftDataset q.1 q.2)) :=
      measurable_omegaBarSqD.comp measurable_toroidalShiftDataset_pair
    have h2 : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => omegaBarSqD q.1) :=
      measurable_omegaBarSqD.comp measurable_fst
    exact measurableSet_eq_fun h1 h2
  unfold dataMeasure shiftMeasure
  rw [Measure.prod_apply hmeas]
  have hzero : ∀ᵐ X : Fin n → Fin d → ℝ ∂(Measure.pi fun _ : Fin n =>
      Measure.pi fun _ : Fin d => uniformOnUnitInterval),
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
        (Prod.mk X ⁻¹' {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1}) = 0 := by
    filter_upwards [goodSet_X_ae (n := n) (d := d)] with X hX
    have hset_eq : Prod.mk X ⁻¹' {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1}
        = {s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X} := by
      ext s; simp
    rw [hset_eq]
    exact omegaBarSqD_shift_atom_null hd hn X hX
  rw [MeasureTheory.lintegral_congr_ae (hzero.mono (fun X hX => by rw [hX]))]
  simp

/-- **`hAtomless` is discharged for general `n`, at the `(0, c.succ)` pair.**
Marginalizes the joint `(data, all `B` shifts)` product measure down to
`(data, shift c)` via `measurePreserving_eval` on the shift factor (the data factor
needs no marginalization — `allStats · · 0` and `allStats · · c.succ` both already
depend on the FULL dataset, not a sub-coordinate), then applies
`omegaBarSqD_shift_atom_null_prod`. -/
theorem hAtomless_zero_succ_general_n {n d B : ℕ} (hd : 0 < d) (hn : 0 < n) (c : Fin B) :
    (((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 0 - allStats p.1 p.2 c.succ)) {(0:ℝ)} = 0 := by
  set g : (Fin B → Fin d → ℝ) → (Fin d → ℝ) := Function.eval c with hgdef
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin B => shiftMeasure d) (shiftMeasure d) :=
    measurePreserving_eval (fun _ : Fin B => shiftMeasure d) c
  have hfg : MeasurePreserving (Prod.map (id : (Fin n → Fin d → ℝ) → _) g)
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      ((dataMeasure n d).prod (shiftMeasure d)) :=
    (MeasurePreserving.id (dataMeasure n d)).prod hg
  set φ : (Fin n → Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q =>
      omegaBarSqD q.1 - omegaBarSqD (toroidalShiftDataset q.1 q.2) with hφdef
  have hcomp : (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) = φ ∘ (Prod.map id g) := by
    funext p
    show allStats p.1 p.2 0 - allStats p.1 p.2 c.succ = φ (p.1, g p.2)
    rw [allStats_zero, allStats_succ]
    rfl
  rw [hcomp]
  have hφ_meas : Measurable φ := (measurable_omegaBarSqD.comp measurable_fst).sub
    (measurable_omegaBarSqD.comp measurable_toroidalShiftDataset_pair)
  rw [← Measure.map_map hφ_meas hfg.measurable, hfg.map_eq,
    Measure.map_apply hφ_meas (measurableSet_singleton (0:ℝ))]
  have hset_eq : φ ⁻¹' {(0:ℝ)}
      = {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hφdef, sub_eq_zero]
    exact eq_comm
  rw [hset_eq]
  exact omegaBarSqD_shift_atom_null_prod hd hn

/-- Measurability of the `(0, c.succ)` statistic-difference, general `n`. -/
theorem measurable_allStats_diff_zero_succ_general_n {n d B : ℕ} (c : Fin B) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) := by
  have h0 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0) := measurable_omegaBarSqD.comp measurable_fst
  have hsucc : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ) := by
    have hshift_meas : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        toroidalShiftDataset p.1 (p.2 c)) := by
      apply measurable_pi_lambda; intro i
      apply measurable_pi_lambda; intro k
      have h1 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) => p.1 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
      have h2 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) => p.2 c k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply c).comp measurable_snd)
      exact measurable_fract.comp (h1.add h2)
    exact measurable_omegaBarSqD.comp hshift_meas
  exact h0.sub hsucc

/-- **Symmetric closure: `hAtomless` at the `(c.succ, 0)` pair too.** The reversed-order
difference is just the negation of the `(0, c.succ)` one, and negation fixes the
zero-set, so nullity transfers via `Measure.map_map`/`Measure.map_apply` on `Neg.neg`. -/
theorem hAtomless_succ_zero_general_n {n d B : ℕ} (hd : 0 < d) (hn : 0 < n) (c : Fin B) :
    (((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 c.succ - allStats p.1 p.2 0)) {(0:ℝ)} = 0 := by
  have hneg : (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ - allStats p.1 p.2 0)
      = Neg.neg ∘ (fun p => allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) := by
    funext p; simp
  rw [hneg, ← Measure.map_map measurable_neg
    (measurable_allStats_diff_zero_succ_general_n c),
    Measure.map_apply measurable_neg (measurableSet_singleton (0:ℝ))]
  have hset_eq : (Neg.neg : ℝ → ℝ) ⁻¹' {(0:ℝ)} = {(0:ℝ)} := by
    ext x; simp
  rw [hset_eq]
  exact hAtomless_zero_succ_general_n hd hn c

end SteinGate
