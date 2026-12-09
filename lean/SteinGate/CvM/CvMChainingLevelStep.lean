/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A single chaining step: grid construction + maximal inequality, combined

`OPEN_OBLIGATIONS.md` Obligation #11's multi-resolution chain assembly needs, at each level, a
concrete function sending every "current level" index to a nearby "next level" index, together
with the maximal-inequality bound on the resulting link. This file supplies exactly that single
step, combining `CvMCombinedGrid.lean::cornerLe_and_cornerCdf_grid` (the grid's existence) with
`CvMPairChainingBound.lean::radCvmProcessRel_pair_link_bound` (the multi-base maximal inequality)
via `choose` — turning the grid's existential guarantee into an actual `target` function and
immediately discharging the maximal inequality's hypotheses from the chosen function's own
defining properties.

**What this closes.** `cvmChainingLevelStep`: for a finite set `T` of current-level indices, all
sharing a corner `c`, there is a `target : CvMIndex d → CvMIndex d` sending every `j ∈ T` to a
point still in corner `c`, such that the expected maximum (over the Rademacher signs) of
`radCvmProcessRel j (target j)` across `T` is `≤ √(ε+3ε²)·√(2 log|T|)` — a single level's
telescoping-link bound, ready to be summed across levels. `cvmChainingLevelStep'` is the same
fact with the target grid `Gd` (and `∀j∈T, (target j).pt ∈ Gd`) also exposed, needed for a
*next* level's index set — `Finset.image target T` — to inherit a cardinality bound from `Gd`
rather than only the weaker "image size ≤ domain size" bound. `cvmChainingLevelStepRobust` is
the version actually safe to *iterate*: pads the next-level index set with two fixed, distinct
corner-`c` points, unconditionally guaranteeing `2 ≤ Tnext.card` (needed for the *next* level's
own step to apply) without depending on `target`'s injectivity or on a currently-unavailable
lower bound on the combined grid's own cardinality. All three zero `sorry`.

**Honest scope, and a research finding about the remaining assembly.** Neither file iterates the
step into a genuine multi-level sequence yet. Working out precisely what that needs turned up a
simplification worth recording: `choose`, applied to `cornerLe_and_cornerCdf_grid`'s
universally-quantified covering guarantee, extracts a function `target : CvMIndex d → CvMIndex d`
that is *globally* defined (valid on all of `CvMIndex d`), even though the finite set `T` in
`cvmChainingLevelStep`'s signature only restricts which indices the *maximal-inequality bound*
covers. This means a level's `target` function does not need to be re-derived per index set —
only the bound-applying `T` needs to grow. The one genuine remaining requirement is a valid
**level-0 index set** `T_0`, covering *every* continuum point's nearest level-0 approximation
(so that later `Finset.image`-propagated index sets stay complete) — and the natural candidate is
not "lift the entire level-0 grid `Gd_0` into `CvMIndex d`" (which would need a new blanket fact,
"every element of `Gd_0` — not just per-query witnesses — lies in `[0,1]^d`," not currently
exposed by `cornerLe_and_cornerCdf_grid`) but rather **`CvMOscillationModulus.lean`'s existing
`RatCvMIndex d`** — the countable rational-corner index type that file already uses to reduce the
continuum oscillation modulus to a countable (hence exhaustible-by-finite-subsets) one via
`cvmOscillationModulus_eq_cvmRatPairSup`. Routing the multi-level construction through that
existing countable reduction, rather than building a parallel continuum-covering mechanism, is
the natural next step. Not yet started.
-/
import SteinGate.CvM.CvMPairChainingBound

open Finset SteinGate ProbabilityTheory MeasureTheory Real

namespace SteinGate

/-- **A single chaining step**: given a finite set `T` of current-level indices (all sharing a
corner `c`), choose (via `cornerLe_and_cornerCdf_grid`) a `target` function sending each `j ∈ T`
to a nearby point at tolerance `ε`, and immediately apply the multi-base chaining-link bound.
This combines the grid construction with the maximal inequality into a single reusable step. -/
theorem cvmChainingLevelStep {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card) :
    ∃ target : CvMIndex d → CvMIndex d,
      (∀ j ∈ T, (target j).1 = c) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega)) (fun j => radCvmProcessRel j (target j) ω r)
          ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log T.card) := by
  classical
  obtain ⟨Gd, _, hcover⟩ := cornerLe_and_cornerCdf_grid hd c ω hω hωinj ε hε hn hNε
  choose g hgGd hgIcc hgdis hgcdf using
    fun j : CvMIndex d => hcover j.pt (CvMIndex.pt_mem j)
  set target : CvMIndex d → CvMIndex d := fun j => (c, fun k => ⟨g j k, hgIcc j k⟩) with htdef
  have htpt : ∀ j, (target j).pt = g j := by
    intro j; rfl
  have htcorner : ∀ j, (target j).1 = c := by
    intro j; rfl
  refine ⟨target, fun j _ => htcorner j, ?_⟩
  have hbound := radCvmProcessRel_pair_link_bound ω hn (id : CvMIndex d → CvMIndex d) target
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

/-- **A single chaining step, with the target grid exposed.** Same as `cvmChainingLevelStep`,
but additionally returns the finite grid `Gd` (of the standard polynomial-in-`1/ε` size) that
`target`'s image lands in — needed so a *next* level's index set (`Finset.image target T`)
inherits a proper cardinality bound from `Gd`, not merely the weaker "image size ≤ domain size"
bound `Finset.card_image_le` would give. -/
theorem cvmChainingLevelStep' {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card) :
    ∃ (Gd : Finset (Fin d → ℝ)) (target : CvMIndex d → CvMIndex d),
      Gd.card ≤ (⌈(4 * d : ℝ) / ε⌉₊ + ⌈(d : ℝ) / ε⌉₊ + 4) ^ d ∧
      (∀ j ∈ T, (target j).1 = c) ∧
      (∀ j ∈ T, (target j).pt ∈ Gd) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega)) (fun j => radCvmProcessRel j (target j) ω r)
          ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log T.card) := by
  classical
  obtain ⟨Gd, hGdcard, hcover⟩ := cornerLe_and_cornerCdf_grid hd c ω hω hωinj ε hε hn hNε
  choose g hgGd hgIcc hgdis hgcdf using
    fun j : CvMIndex d => hcover j.pt (CvMIndex.pt_mem j)
  set target : CvMIndex d → CvMIndex d := fun j => (c, fun k => ⟨g j k, hgIcc j k⟩) with htdef
  have htpt : ∀ j, (target j).pt = g j := by
    intro j; rfl
  have htcorner : ∀ j, (target j).1 = c := by
    intro j; rfl
  refine ⟨Gd, target, hGdcard, fun j _ => htcorner j, fun j _ => by rw [htpt j]; exact hgGd j, ?_⟩
  have hbound := radCvmProcessRel_pair_link_bound ω hn (id : CvMIndex d → CvMIndex d) target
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

/-- **A "safe to iterate" chaining step**: like `cvmChainingLevelStep`, but the returned index
set `Tnext` is *padded* with two fixed, distinct corner-`c` points `p0 ≠ p1` — guaranteeing
`2 ≤ Tnext.card` unconditionally, regardless of whether `target`'s image on `T` happens to
collapse (`target` need not be injective). `Tnext` also *contains* `target`'s image on `T` by
construction (`Finset.image` is literally a subset of the union), so no completeness is lost —
this is exactly what a genuine multi-level induction (`T_{k+1} := ` this theorem's `Tnext`)
needs to stay well-formed at every level, without needing to know anything about the combined
grid's own (currently unexposed) lower-bound on cardinality. -/
theorem cvmChainingLevelStepRobust {d n : ℕ} (hd : 0 < d) (hn : (0 : ℝ) < n) (c : Corner d)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0 : ℝ) 1)
    (hωinj : ∀ k, Function.Injective (fun i => ω i k))
    (ε : ℝ) (hε : 0 < ε) (hNε : (1 : ℝ) / n ≤ ε / (4 * d))
    (T : Finset (CvMIndex d)) (hTc : ∀ j ∈ T, j.1 = c) (hT2 : 2 ≤ T.card)
    (p0 p1 : CvMIndex d) (hp0c : p0.1 = c) (hp1c : p1.1 = c) (hp01 : p0 ≠ p1) :
    ∃ (Tnext : Finset (CvMIndex d)) (target : CvMIndex d → CvMIndex d),
      (∀ j ∈ Tnext, j.1 = c) ∧
      2 ≤ Tnext.card ∧
      (∀ j ∈ T, target j ∈ Tnext) ∧
      ∫ r, T.sup' (Finset.card_pos.mp (by omega)) (fun j => radCvmProcessRel j (target j) ω r)
          ∂(radSampleMeasure n)
        ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log T.card) := by
  classical
  obtain ⟨target, htcorner, hbound⟩ := cvmChainingLevelStep hd hn c ω hω hωinj ε hε hNε T hTc hT2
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
