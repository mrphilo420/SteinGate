/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The absolute-value chaining level step, with an explicit cardinality bound

`CvMChainingLevelStepAbs.lean`'s `cvmChainingLevelStepRobustAbs` only lower-bounds `Tnext.card`
(`2 ≤ Tnext.card`, needed to keep iterating) — it never upper-bounds it. This is a real gap:
`cvmCombinedGrid_chainingSeries_summable` (`CvMChainingSeriesConvergence.lean`) already proves
the per-level bound series `Σ_k √(ε_k+3ε_k²)·√(2 log|G_k|)` converges, using the *specific*
cardinality formula `|G_k| ≤ (⌈4d/ε_k⌉₊+⌈d/ε_k⌉₊+4)^d` — but nothing yet connects that fact to
the actual `(T k).card` the multi-level chaining construction produces, since `cvmChainingLevel
StepRobustAbs` never tracks an upper bound at all. Without this, the `K → ∞` limit needed for
the continuum extension (letting the chaining depth grow to capture every rational point) has no
guarantee the per-level `Real.log (2 * (T k).card)` factor stays controlled.

This file closes that gap: `cvmChainingLevelStepAbs'` mirrors `cvmChainingLevelStep'`'s
`Gd`-exposing variant (already in the tree, for the *signed* bound) for the abs-value bound, and
`cvmChainingLevelStepRobustAbs'` threads the resulting `Gd.card` bound through the padding step,
giving `Tnext.card ≤ Gd.card + 2 ≤ (⌈4d/ε⌉₊+⌈d/ε⌉₊+4)^d + 2` — *exactly* the cardinality formula
`cvmCombinedGrid_chainingSeries_summable` was proved against (up to the harmless `+2` padding
slack, negligible against the geometric decay).

**Honest scope.** This file only supplies the per-level cardinality-tracked step. Propagating it
through a cardinality-tracked multi-level induction (an abs-value, cardinality-bounded analog of
`cvmChainingMultiLevelAbs`) and actually taking the `K → ∞` limit against `cvmCombinedGrid_
chainingSeries_summable` are further steps, not attempted here.
-/
import SteinGate.CvM.CvMChainingLevelStepAbs

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **A single chaining step, absolute-value bound, with the target grid exposed.** Abs-value
analog of `cvmChainingLevelStep'`. -/
theorem cvmChainingLevelStepAbs' {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card) :
    ∃ (Gd : Finset (Fin d → ℝ)) (target : CvMIndex d → CvMIndex d),
      Gd.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4) ^ d ∧
      (∀ j ∈ T, (target j).1 = c) ∧
      (∀ j ∈ T, (target j).pt ∈ Gd) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (target j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log (2 * T.card)) := by
  classical
  obtain ⟨Gd, hGdcard, hcover⟩ := cornerLe_and_cornerCdf_grid hd c ω hω hωinj ε hε hn hNε
  choose g hgGd hgIcc hgdis hgcdf using
    fun j : CvMIndex d => hcover j.pt (CvMIndex.pt_mem j)
  set target : CvMIndex d → CvMIndex d := fun j => (c, fun k => ⟨g j k, hgIcc j k⟩) with htdef
  have htpt : ∀ j, (target j).pt = g j := by intro j; rfl
  have htcorner : ∀ j, (target j).1 = c := by intro j; rfl
  refine ⟨Gd, target, hGdcard, fun j _ => htcorner j, fun j _ => by rw [htpt j]; exact hgGd j, ?_⟩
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

/-- **A "safe to iterate" chaining step with cardinality control**: like
`cvmChainingLevelStepRobustAbs`, but `Tnext.card` is explicitly bounded above by `Gd.card + 2`
(the padded image of a `Gd`-valued map, plus the two padding points) — the piece needed to
connect `cvmCombinedGrid_chainingSeries_summable`'s already-proven convergence fact to the
actual cardinality growth of the multi-level construction's index sets. -/
theorem cvmChainingLevelStepRobustAbs' {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card)
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1) :
    ∃ (Tnext : Finset (CvMIndex d)) (target : CvMIndex d → CvMIndex d),
      (∀ j ∈ Tnext, j.1 = c) ∧
      2 ≤ Tnext.card ∧
      Tnext.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4) ^ d + 2 ∧
      (∀ j ∈ T, target j ∈ Tnext) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega))
          (fun j => |radCvmProcessRel j (target j) ω r|) ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log (2 * T.card)) := by
  classical
  obtain ⟨Gd, target, hGdcard, htcorner, htGd, hbound⟩ :=
    cvmChainingLevelStepAbs' hd hn c ω hω hωinj ε hε hNε T hTc hT2
  refine ⟨(Finset.image target T) ∪ {p0, p1}, target, ?_, ?_, ?_, ?_, hbound⟩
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
  · -- Cardinality upper bound: the image lands in Gd (via target's own image-in-Gd
    -- property, transported through `CvMIndex.pt`, injective on the shared-corner image),
    -- plus the two padding points.
    have himg_sub : (Finset.image target T).card ≤ Gd.card := by
      have hInjOn : Set.InjOn CvMIndex.pt (↑(Finset.image target T) : Set (CvMIndex d)) := by
        intro a ha b hb hab
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨ja, hjaT, hjaeq⟩ := ha
        obtain ⟨jb, hjbT, hjbeq⟩ := hb
        have hac : a.1 = c := hjaeq ▸ htcorner ja hjaT
        have hbc : b.1 = c := hjbeq ▸ htcorner jb hjbT
        have h2 : a.2 = b.2 := by
          funext k
          exact Subtype.ext (congrFun hab k)
        exact Prod.ext (hac.trans hbc.symm) h2
      have hsub : (Finset.image target T).image CvMIndex.pt ⊆ Gd := by
        intro x hx
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hjT, hjeq⟩ := Finset.mem_image.mp ha
        rw [← haeq, ← hjeq]
        exact htGd j hjT
      calc (Finset.image target T).card
          = ((Finset.image target T).image CvMIndex.pt).card :=
            (Finset.card_image_of_injOn hInjOn).symm
        _ ≤ Gd.card := Finset.card_le_card hsub
    calc ((Finset.image target T) ∪ {p0, p1}).card
        ≤ (Finset.image target T).card + ({p0, p1} : Finset (CvMIndex d)).card :=
          Finset.card_union_le _ _
      _ ≤ Gd.card + ({p0, p1} : Finset (CvMIndex d)).card := by gcongr
      _ ≤ (⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4) ^ d + 2 := by
          gcongr
          exact Finset.card_insert_le _ _ |>.trans (by simp)
  · intro j hj
    apply Finset.mem_union_left
    exact Finset.mem_image_of_mem target hj

end SteinGate
