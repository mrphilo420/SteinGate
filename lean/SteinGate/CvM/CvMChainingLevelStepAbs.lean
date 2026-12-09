/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The absolute-value chaining level step

Abs-value analogs of `CvMChainingLevelStep.lean`'s `cvmChainingLevelStep` /
`cvmChainingLevelStepRobust`, built on `radCvmProcessRel_pair_link_abs_bound`
(`CvMPairChainingAbsBound.lean`) instead of the signed `radCvmProcessRel_pair_link_bound`. Part of
rebuilding the whole chaining pipeline natively with absolute values (see
`CvMPairChainingAbsBound.lean`'s docstring for why this sidesteps the zero-witness obstruction
that blocked combining two signed bounds after the fact).
-/
import SteinGate.CvM.CvMPairChainingAbsBound
import SteinGate.CvM.CvMChainingLevelStep

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **A single chaining step, absolute-value bound.** Abs-value analog of
`cvmChainingLevelStep`. -/
theorem cvmChainingLevelStepAbs {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card) :
    ∃ target : CvMIndex d → CvMIndex d,
      (∀ j ∈ T, (target j).1 = c) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (target j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log (2 * T.card)) := by
  classical
  obtain ⟨Gd, _, hcover⟩ := cornerLe_and_cornerCdf_grid hd c ω hω hωinj ε hε hn hNε
  choose g hgGd hgIcc hgdis hgcdf using
    fun j : CvMIndex d => hcover j.pt (CvMIndex.pt_mem j)
  set target : CvMIndex d → CvMIndex d := fun j => (c, fun k => ⟨g j k, hgIcc j k⟩) with htdef
  have htpt : ∀ j, (target j).pt = g j := by intro j; rfl
  have htcorner : ∀ j, (target j).1 = c := by intro j; rfl
  refine ⟨target, fun j _ => htcorner j, ?_⟩
  have hbound := radCvmProcessRel_pair_link_abs_bound ω hn (id : CvMIndex d → CvMIndex d) target
    (T := T) hT2 ε hε ?_ ?_ ?_
  · simpa using hbound
  · intro j hj
    simp only [id]
    rw [htcorner j, hTc j hj]
  · intro j hj
    simp only [id]
    rw [htpt j, htcorner j]
    have hseteq : univ.filter (fun k => cornerLe c (ω k) (g j) ≠ cornerLe c (ω k) j.pt)
        = univ.filter (fun k => cornerLe c (ω k) j.pt ≠ cornerLe c (ω k) (g j)) := by
      apply Finset.filter_congr
      intro k _
      exact ne_comm
    rw [hseteq]
    exact hgdis j
  · intro j hj
    simp only [id]
    rw [htpt j, htcorner j, hTc j hj, abs_sub_comm]
    exact hgcdf j

/-- **A "safe to iterate" chaining step, absolute-value bound.** Abs-value analog of
`cvmChainingLevelStepRobust`. -/
theorem cvmChainingLevelStepRobustAbs {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card)
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1) :
    ∃ (Tnext : Finset (CvMIndex d)) (target : CvMIndex d → CvMIndex d),
      (∀ j ∈ Tnext, j.1 = c) ∧
      2 ≤ Tnext.card ∧
      (∀ j ∈ T, target j ∈ Tnext) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (target j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log (2 * T.card)) := by
  classical
  obtain ⟨target, htcorner, hbound⟩ :=
    cvmChainingLevelStepAbs hd hn c ω hω hωinj ε hε hNε T hTc hT2
  refine ⟨(Finset.image target T) ∪ {p0, p1}, target, ?_, ?_, ?_, hbound⟩
  · intro j hj
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rcases hj with ⟨j', hj'T, hj'eq⟩ | h | h
    · rw [← hj'eq]; exact htcorner j' hj'T
    · rw [h]; exact hp0c
    · rw [h]; exact hp1c
  · have hsub : ({p0, p1} : Finset (CvMIndex d)) ⊆ (Finset.image target T) ∪ {p0, p1} :=
      Finset.subset_union_right
    calc (2 : ℕ) = ({p0, p1} : Finset (CvMIndex d)).card :=
          (Finset.card_pair_eq_two_iff.mpr hp01).symm
      _ ≤ ((Finset.image target T) ∪ {p0, p1}).card := Finset.card_le_card hsub
  · intro j hj
    apply Finset.mem_union_left
    exact Finset.mem_image_of_mem target hj

end SteinGate
