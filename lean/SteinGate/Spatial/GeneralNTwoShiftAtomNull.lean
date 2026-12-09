/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Nullity of the general-`n` two-shift atom event, joint `(X, s₁, s₂)` measure

Plan-id: SB-SAC-B16 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Third step toward closing `hAtomless` for the `(c₁.succ, c₂.succ)` pair
family at general `n ≥ 3`. Packages `omegaBarSqD_two_shift_diff_eq`
(`GeneralNTwoShiftGeometricBridge.lean`) with `totalMv2_ae_null`
(`GeneralNTwoShiftMvNullity.lean`) into: (1) per-fixed-`(X,s₂)` nullity in `s₁`
(`omegaBarSqD_two_shift_atom_null`, the direct two-shift analogue of
`GeneralNShiftAtomNull.lean`'s `omegaBarSqD_shift_atom_null`), then (2) a DOUBLE
Tonelli lift — fix `X` (a.e.), then fix `s₂` (no constraint needed, since `s₂`'s value
never needs to lie in `[0,1)` for the argument to work) — recovering full nullity over
the joint `(dataMeasure n d).prod ((shiftMeasure d).prod (shiftMeasure d))` measure
(`omegaBarSqD_two_shift_atom_null_prod`).

**What this file does NOT establish.** The final `hAtomless` wiring for the
`(c₁.succ, c₂.succ)` pair family — marginalizing the full `(data, B shifts)` measure
down to `(data, shift c₁, shift c₂)` via TWO `measurePreserving_eval` applications —
still open, scoped as explicit follow-up. -/
import SteinGate.Spatial.GeneralNTwoShiftGeometricBridge
import SteinGate.Spatial.GeneralNHAtomlessWiring

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-- **Per-fixed-`(X,s₂)` nullity of the two-shift-atom event.** For any `n ≥ 1`,
`d ≥ 1`, any fixed dataset `X` with all coordinates in `[0,1)`, and ANY fixed `s₂`
(no constraint needed), the set of shifts `s₁` for which
`omegaBarSqD (shift X s₁) = omegaBarSqD (shift X s₂)` is null under `shiftMeasure d`. -/
theorem omegaBarSqD_two_shift_atom_null {n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1) (s2 : Fin d → ℝ) :
    shiftMeasure d
      {s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
        = omegaBarSqD (toroidalShiftDataset X s2)} = 0 := by
  have hgood := goodSet_s_ae (d := d)
  have hsubset : {s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
        = omegaBarSqD (toroidalShiftDataset X s2)}
      ∩ {s1 | ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1}
      ⊆ ⋃ off : Fin n → Fin d → Bool, ⋃ w : Fin n → Fin n → Fin d → Bool,
          {s1 : Fin d → ℝ |
            MvPolynomial.eval s1 (totalMv2 off w X (fun i => toroidalShift (X i) s2)) = 0} := by
    intro s1 hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [Set.mem_ofPred_eq] at hs1
    set off : Fin n → Fin d → Bool := fun i k => decide (1 ≤ X i k + s1 k) with hoffdef
    set w : Fin n → Fin n → Fin d → Bool :=
      fun i j k => decide (toroidalShift (X j) s1 k ≤ toroidalShift (X i) s1 k) with hwdef
    have hoff : ∀ i k, (1 ≤ X i k + s1 k) ↔ off i k = true := fun i k => decide_eq_true_iff.symm
    have hw : ∀ i j k, w i j k = true
        ↔ toroidalShift (X j) s1 k ≤ toroidalShift (X i) s1 k := fun i j k => decide_eq_true_iff
    have heq := omegaBarSqD_two_shift_diff_eq X s1 s2 hX hs2 off hoff w hw
    simp only [Set.mem_iUnion]
    refine ⟨off, w, ?_⟩
    show MvPolynomial.eval s1 (totalMv2 off w X (fun i => toroidalShift (X i) s2)) = 0
    rw [← heq, hs1, sub_self]
  have hnull_int : shiftMeasure d
      ({s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
          = omegaBarSqD (toroidalShiftDataset X s2)}
        ∩ {s1 | ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1}) = 0 := by
    apply measure_mono_null hsubset
    apply measure_iUnion_null
    intro off
    apply measure_iUnion_null
    intro w
    exact totalMv2_ae_null hd hn off w X (fun i => toroidalShift (X i) s2) uniformOnUnitInterval
  have hcompl_null : shiftMeasure d {s1 : Fin d → ℝ | ¬ ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1} = 0 := by
    rwa [ae_iff] at hgood
  refine le_antisymm ?_ bot_le
  calc shiftMeasure d
        {s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
          = omegaBarSqD (toroidalShiftDataset X s2)}
      ≤ shiftMeasure d
          ({s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
              = omegaBarSqD (toroidalShiftDataset X s2)}
            ∩ {s1 | ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1})
        + shiftMeasure d {s1 : Fin d → ℝ | ¬ ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1} := by
        apply le_trans (measure_mono (show
          {s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
              = omegaBarSqD (toroidalShiftDataset X s2)} ⊆
          ({s1 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s1)
                = omegaBarSqD (toroidalShiftDataset X s2)}
              ∩ {s1 | ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1})
            ∪ {s1 : Fin d → ℝ | ¬ ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1} from by
          intro s1 hs
          by_cases hgs : ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1
          · exact Or.inl ⟨hs, hgs⟩
          · exact Or.inr hgs))
        exact measure_union_le _ _
    _ ≤ 0 := by rw [hnull_int, hcompl_null]; simp

private lemma measurable_comp_pair_atom {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (fun p : β × γ => F p.1 p.2))
    {g1 : α → β} {g2 : α → γ} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    Measurable (fun a => F (g1 a) (g2 a)) :=
  hF.comp (hg1.prodMk hg2)

/-- **The genuinely hard content, two-shift, general `n`.** Under
`(dataMeasure n d).prod ((shiftMeasure d).prod (shiftMeasure d))`, the event
`{(X,s1,s2) | omegaBarSqD (shift X s1) = omegaBarSqD (shift X s2)}` is null — via
DOUBLE Tonelli: fix `X` (a.e.), then fix `s2` (ANY value), reducing to
`omegaBarSqD_two_shift_atom_null`. -/
theorem omegaBarSqD_two_shift_atom_null_prod {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ((dataMeasure n d).prod ((shiftMeasure d).prod (shiftMeasure d)))
      {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
          = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)} = 0 := by
  have hjoint : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      omegaBarSqD (toroidalShiftDataset p.1 p.2)) :=
    measurable_omegaBarSqD.comp measurable_toroidalShiftDataset_pair
  have hmeasInner : ∀ X : Fin n → Fin d → ℝ, MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) |
      omegaBarSqD (toroidalShiftDataset X p.1) = omegaBarSqD (toroidalShiftDataset X p.2)} := by
    intro X
    have h1 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        omegaBarSqD (toroidalShiftDataset X p.1)) :=
      measurable_comp_pair_atom (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_const measurable_fst
    have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        omegaBarSqD (toroidalShiftDataset X p.2)) :=
      measurable_comp_pair_atom (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_const measurable_snd
    exact measurableSet_eq_fun h1 h2
  have hmeas : MeasurableSet {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
      omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
        = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)} := by
    have h1 : Measurable (fun q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        omegaBarSqD (toroidalShiftDataset q.1 q.2.1)) :=
      measurable_comp_pair_atom (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_fst (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        omegaBarSqD (toroidalShiftDataset q.1 q.2.2)) :=
      measurable_comp_pair_atom (F := fun a b => omegaBarSqD (toroidalShiftDataset a b))
        hjoint measurable_fst (measurable_snd.comp measurable_snd)
    exact measurableSet_eq_fun h1 h2
  unfold dataMeasure
  rw [Measure.prod_apply hmeas]
  have hzero : ∀ᵐ X : Fin n → Fin d → ℝ ∂(Measure.pi fun _ : Fin n =>
      Measure.pi fun _ : Fin d => uniformOnUnitInterval),
      ((shiftMeasure d).prod (shiftMeasure d))
        (Prod.mk X ⁻¹' {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
            = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)}) = 0 := by
    filter_upwards [goodSet_X_ae (n := n) (d := d)] with X hX
    have hset_eq : Prod.mk X ⁻¹' {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
          omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
            = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)}
        = {p : (Fin d → ℝ) × (Fin d → ℝ) |
            omegaBarSqD (toroidalShiftDataset X p.1) = omegaBarSqD (toroidalShiftDataset X p.2)} := by
      ext p; simp
    rw [hset_eq, Measure.prod_apply (hmeasInner X)]
    have hzero2 : ∀ᵐ s1 : Fin d → ℝ ∂(shiftMeasure d),
        shiftMeasure d (Prod.mk s1 ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) |
          omegaBarSqD (toroidalShiftDataset X p.1) = omegaBarSqD (toroidalShiftDataset X p.2)})
          = 0 := by
      filter_upwards with s1
      have hset_eq2 : (Prod.mk s1 ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) |
            omegaBarSqD (toroidalShiftDataset X p.1) = omegaBarSqD (toroidalShiftDataset X p.2)})
          = {s2 : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s2)
              = omegaBarSqD (toroidalShiftDataset X s1)} := by
        ext s2; simp [eq_comm]
      rw [hset_eq2]
      exact omegaBarSqD_two_shift_atom_null hd hn X hX s1
    rw [MeasureTheory.lintegral_congr_ae (hzero2.mono (fun s1 h => by rw [h]))]
    simp
  rw [MeasureTheory.lintegral_congr_ae (hzero.mono (fun X hX => by rw [hX]))]
  simp

end SteinGate
