/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `hAtomless` fully discharged for general `n`, any `B` — the capstone

Plan-id: SB-SAC-B17 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Fourth and final step of the two-shift strand: wires
`omegaBarSqD_two_shift_atom_null_prod` (`GeneralNTwoShiftAtomNull.lean`) into
`allStats_rand_no_ties`'s (`ToroidalShiftBootstrap.lean`) `hAtomless` hypothesis, for
the `(c₁.succ, c₂.succ)` pair family (`c₁ ≠ c₂`), at general `n ≥ 1`, `d ≥ 1`, any `B`.
Combined with `GeneralNHAtomlessWiring.lean`'s `(0, c.succ)` family, this discharges
**every** off-diagonal pair in `Fin (B+1)` — `hAtomless` is now available in FULL, for
ANY `n ≥ 1`, closing the gap `GeneralNHAtomlessWiring.lean`'s `B = 1`-only special case
left open, exactly mirroring `ToroidalShiftTwoShiftRegionDecomposition.lean`'s
`allStats_rand_no_ties_n1` capstone (`n = 1` only) generalized to arbitrary `n`.

**Proof route.**
1. `measurable_allStats_diff_succ_succ_general_n`: measurability of the
   `(c₁.succ, c₂.succ)` statistic-difference, general `n`.
2. `hAtomless_succ_succ_general_n`: marginalizes the joint `(data, B shifts)` measure
   down to `(data, shift c₁, shift c₂)` via the IDENTITY on the data factor (no
   marginalization needed — unlike `n = 1`, `allStats · · c₁.succ`/`c₂.succ` already
   depend on the FULL dataset) and `measurePreserving_eval_pair`
   (`ToroidalShiftTwoShiftRegionDecomposition.lean`, the two-distinct-coordinates
   analogue of `measurePreserving_eval`), then applies
   `omegaBarSqD_two_shift_atom_null_prod`.
3. `allStats_rand_no_ties_general_n`: the capstone, combining
   `hAtomless_zero_succ_general_n` / `hAtomless_succ_zero_general_n`
   (`GeneralNHAtomlessWiring.lean`) with `hAtomless_succ_succ_general_n` across all
   three pair shapes in `Fin (B+1)`. -/
import SteinGate.Spatial.GeneralNTwoShiftAtomNull
import SteinGate.Spatial.ToroidalShiftTwoShiftRegionDecomposition

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-- Measurability of the `(c1.succ, c2.succ)` statistic-difference, general `n`. -/
theorem measurable_allStats_diff_succ_succ_general_n {n d B : ℕ} (c1 c2 : Fin B) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ) := by
  have hshift : ∀ c : Fin B, Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ) := by
    intro c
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
  exact (hshift c1).sub (hshift c2)

private lemma measurable_comp_pair_wiring {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (fun p : β × γ => F p.1 p.2))
    {g1 : α → β} {g2 : α → γ} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    Measurable (fun a => F (g1 a) (g2 a)) :=
  hF.comp (hg1.prodMk hg2)

/-- **`hAtomless` is discharged for general `n`, at the `(c1.succ, c2.succ)` pair
(`c1 ≠ c2`).** Marginalizes the joint `(data, all `B` shifts)` product measure down to
`(data, shift c1, shift c2)` via the IDENTITY on the data factor (no marginalization
needed — unlike `n = 1`, `allStats · · c1.succ`/`c2.succ` already depend on the full
dataset) and `measurePreserving_eval_pair` (the two distinct shift indices), then
applies `omegaBarSqD_two_shift_atom_null_prod`. -/
theorem hAtomless_succ_succ_general_n {n d B : ℕ} (hd : 0 < d) (hn : 0 < n)
    {c1 c2 : Fin B} (hc : c1 ≠ c2) :
    (((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ)) {(0:ℝ)} = 0 := by
  set g : (Fin B → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun s => (s c1, s c2) with hgdef
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin B => shiftMeasure d)
      ((shiftMeasure d).prod (shiftMeasure d)) :=
    measurePreserving_eval_pair (fun _ : Fin B => shiftMeasure d) hc
  have hfg : MeasurePreserving (Prod.map (id : (Fin n → Fin d → ℝ) → _) g)
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      ((dataMeasure n d).prod ((shiftMeasure d).prod (shiftMeasure d))) :=
    (MeasurePreserving.id (dataMeasure n d)).prod hg
  set φ : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun q =>
      omegaBarSqD (toroidalShiftDataset q.1 q.2.1) - omegaBarSqD (toroidalShiftDataset q.1 q.2.2)
    with hφdef
  have hcomp : (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ) = φ ∘ (Prod.map id g) := by
    funext p
    show allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ = φ (p.1, g p.2)
    rw [allStats_succ, allStats_succ]
    rfl
  rw [hcomp]
  have hφ_meas : Measurable φ := by
    have hjoint : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
        omegaBarSqD (toroidalShiftDataset p.1 p.2)) :=
      measurable_omegaBarSqD.comp measurable_toroidalShiftDataset_pair
    have h1 : Measurable (fun q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        omegaBarSqD (toroidalShiftDataset q.1 q.2.1)) :=
      measurable_comp_pair_wiring (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_fst (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        omegaBarSqD (toroidalShiftDataset q.1 q.2.2)) :=
      measurable_comp_pair_wiring (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_fst (measurable_snd.comp measurable_snd)
    exact h1.sub h2
  rw [← Measure.map_map hφ_meas hfg.measurable, hfg.map_eq,
    Measure.map_apply hφ_meas (measurableSet_singleton (0:ℝ))]
  have hset_eq : φ ⁻¹' {(0:ℝ)}
      = {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
            = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hφdef, sub_eq_zero]
  rw [hset_eq]
  exact omegaBarSqD_two_shift_atom_null_prod hd hn

/-! ### The capstone: `hAtomless` fully discharged for general `n`, any `B` -/

/-- **`allStats_rand_no_ties` fully discharged for general `n ≥ 1`, for ANY `B`.**
Every off-diagonal pair `(i, j)` in `Fin (B+1)` is either `(0, c.succ)`, `(c.succ, 0)`
(`GeneralNHAtomlessWiring.lean`) or `(c1.succ, c2.succ)` with `c1 ≠ c2` (this file) —
so `hAtomless` is *completely* available at ANY `n ≥ 1`, closing the gap
`GeneralNHAtomlessWiring.lean` (alone) only closed for `B = 1`. This is the final
theorem of the general-`n` toroidal shift bootstrap strand: it establishes
`stat = omegaBarSqD`'s bootstrap p-value has genuinely no tied statistics
almost surely, for any sample size `n`, dimension `d`, and bootstrap replicate
count `B`. -/
theorem allStats_rand_no_ties_general_n {n d B : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hBpos : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))) :
    ∀ᵐ ω ∂P, ∀ (i j : Fin (B+1)), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω := by
  refine allStats_rand_no_ties hBpos X shifts hJoint (fun i j hij => ?_)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c1, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c2, rfl⟩
    · exact absurd rfl hij
    · exact hAtomless_zero_succ_general_n hd hn c2
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c2, rfl⟩
    · exact hAtomless_succ_zero_general_n hd hn c1
    · have hc : c1 ≠ c2 := fun h => hij (by rw [h])
      exact hAtomless_succ_succ_general_n hd hn hc

end SteinGate
