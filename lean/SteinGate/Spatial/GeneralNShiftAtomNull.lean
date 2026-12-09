/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Per-fixed-`X` nullity of the general-`n` shift-atom event

Plan-id: SB-SAC-B12 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Fifth step toward closing `hAtomless` for `omegaBarSqD`'s toroidal-shift
bootstrap at general `n ≥ 3`. Packages `omegaBarSqD_shift_diff_eq`
(`GeneralNGeometricBridge.lean`, faithfulness on the true region) with `totalMv_ae_null`
(`GeneralNMvNullity.lean`, nullity per formal region) into the finite-union argument:
for ANY fixed dataset `X`, the set of shifts `s` for which
`omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X` is null under the `d`-fold
product of `uniformOnUnitInterval`.

**Proof route.**
1. `goodSet_s_ae`: a.e. shift `s` has all coordinates in `[0,1)` — the same technique as
   `ToroidalShiftRegionDecomposition.lean`'s `goodSet_ae`, via
   `uniformOnUnitInterval_eq_restrict_Ico` and `Measure.tendsto_eval_ae_ae`.
2. On the `[0,1)^d`-restricted event, EVERY `s` determines a SPECIFIC formal region
   combo `(off, w)` (`off i k := decide (1 ≤ X i k + s k)`, `w i j k := decide
   (toroidalShift (X j) s k ≤ toroidalShift (X i) s k)`) — and, being in the event,
   lands `s` in that combo's `totalMv`-zero-set (`omegaBarSqD_shift_diff_eq`). Since
   `(off, w)` ranges over a FINITE type (`Fin n → Fin d → Bool` × `Fin n → Fin n → Fin d
   → Bool`), the restricted event is contained in a finite union of null sets
   (`totalMv_ae_null`), hence is itself null (`measure_iUnion_null`).
3. Combine steps 1–2 via a union bound (`measure_union_le`) to conclude the
   UNRESTRICTED event is null.

**What this file does NOT establish.** The Fubini/Tonelli step lifting this per-`X`
result to nullity over the JOINT `(X, s)` product measure, and the final `hAtomless`
wiring into `allStats_rand_no_ties` — both still open, scoped as explicit follow-up. -/
import SteinGate.Spatial.GeneralNGeometricBridge

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-- A.e. shift `s` has all coordinates in `[0,1)`, since `uniformOnUnitInterval` is a
restriction of Lebesgue measure to `Ico 0 1`. -/
theorem goodSet_s_ae {d : ℕ} :
    ∀ᵐ s : Fin d → ℝ ∂(Measure.pi fun _ : Fin d => uniformOnUnitInterval),
      ∀ k, s k ∈ Set.Ico (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  have h : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Ico (0:ℝ) 1 := by
    rw [uniformOnUnitInterval_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => uniformOnUnitInterval)
    (i := k)).eventually h

/-- **Per-fixed-`X` nullity of the shift-atom event.** For any `n ≥ 1`, `d ≥ 1`, and any
fixed dataset `X` with all coordinates in `[0,1)`, the set of shifts `s` for which the
shifted and unshifted `omegaBarSqD` values coincide is null under the `d`-fold product
of `uniformOnUnitInterval`. -/
theorem omegaBarSqD_shift_atom_null {n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Fin n → Fin d → ℝ) (hX : ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1) :
    (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      {s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X} = 0 := by
  have hgood := goodSet_s_ae (d := d)
  have hsubset : {s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}
      ∩ {s | ∀ k, s k ∈ Set.Ico (0:ℝ) 1}
      ⊆ ⋃ off : Fin n → Fin d → Bool, ⋃ w : Fin n → Fin n → Fin d → Bool,
          {s : Fin d → ℝ | MvPolynomial.eval s (totalMv off w X) = 0} := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [Set.mem_ofPred_eq] at hs1
    set off : Fin n → Fin d → Bool := fun i k => decide (1 ≤ X i k + s k) with hoffdef
    set w : Fin n → Fin n → Fin d → Bool :=
      fun i j k => decide (toroidalShift (X j) s k ≤ toroidalShift (X i) s k) with hwdef
    have hoff : ∀ i k, (1 ≤ X i k + s k) ↔ off i k = true := fun i k => decide_eq_true_iff.symm
    have hw : ∀ i j k, w i j k = true
        ↔ toroidalShift (X j) s k ≤ toroidalShift (X i) s k := fun i j k => decide_eq_true_iff
    have heq := omegaBarSqD_shift_diff_eq X s hX hs2 off hoff w hw
    simp only [Set.mem_iUnion]
    refine ⟨off, w, ?_⟩
    show MvPolynomial.eval s (totalMv off w X) = 0
    rw [← heq, hs1, sub_self]
  have hnull_int : (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      ({s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}
        ∩ {s | ∀ k, s k ∈ Set.Ico (0:ℝ) 1}) = 0 := by
    apply measure_mono_null hsubset
    apply measure_iUnion_null
    intro off
    apply measure_iUnion_null
    intro w
    exact totalMv_ae_null hd hn off w X uniformOnUnitInterval
  have hcompl_null : (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      {s : Fin d → ℝ | ¬ ∀ k, s k ∈ Set.Ico (0:ℝ) 1} = 0 := by
    rwa [ae_iff] at hgood
  refine le_antisymm ?_ bot_le
  calc (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
        {s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}
      ≤ (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
          ({s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}
            ∩ {s | ∀ k, s k ∈ Set.Ico (0:ℝ) 1})
        + (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
          {s : Fin d → ℝ | ¬ ∀ k, s k ∈ Set.Ico (0:ℝ) 1} := by
        apply le_trans (measure_mono (show
          {s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X} ⊆
          ({s : Fin d → ℝ | omegaBarSqD (toroidalShiftDataset X s) = omegaBarSqD X}
              ∩ {s | ∀ k, s k ∈ Set.Ico (0:ℝ) 1})
            ∪ {s : Fin d → ℝ | ¬ ∀ k, s k ∈ Set.Ico (0:ℝ) 1} from by
          intro s hs
          by_cases hgs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1
          · exact Or.inl ⟨hs, hgs⟩
          · exact Or.inr hgs))
        exact measure_union_le _ _
    _ ≤ 0 := by rw [hnull_int, hcompl_null]; simp

end SteinGate
