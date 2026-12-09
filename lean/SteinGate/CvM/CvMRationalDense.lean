/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A rational point matching every one-sided comparison against a finite threshold set

`CvMChainingAssembly.lean`'s closing note flags that extending the finite-net chaining
bound to the full uncountable `CvMIndex d` cannot go through `SltDudley.lean`'s
continuity-based measurability reduction (`sup_over_s_eq_iSup_denseSeq_pathwise`), since
`cvmInd` is a threshold indicator — one-sided (right- or left-) continuous in each
coordinate, never fully continuous, so the CvM empirical process is not sample-continuous
(it is the standard càdlàg jump structure of empirical-CDF-type processes).

This file supplies the correct replacement fact for *this* process: since `cvmInd (c,pt) a`
depends on `pt`'s coordinate `k` only through *which side* of the threshold `a k` it falls
on (given the fixed comparison direction `c k`), and since only *finitely many* thresholds
ever arise (one per sample, for a finite-`n` empirical process), **every point has a
rational point that lands on the exact same side of every threshold** — hence induces the
*exact same* value of `cvmInd`, not merely an approximation. This is a genuinely different
(and, for this piecewise-constant process, more tractable) route than the continuity-based
one: no limiting/approximation argument is needed, just an exact-matching rational
substitute.

**Main result.** `exists_rat_matching_comparisons`: for any finite `T ⊆ [0,1]`, any
`x ∈ [0,1]`, and any comparison direction, there is a rational `q ∈ [0,1]` with, for every
`t ∈ T`, `(q's side of t) = (x's side of t)`.
-/
import Mathlib

namespace SteinGate

open Set

/-- **The one-sided comparison direction, as a predicate.** `dir = false` matches
`cornerLe`'s `c k = false` branch (`a k ≤ x k`, i.e. `y ≤ t`); `dir = true` matches
`c k = true` (`x k ≤ a k`, i.e. `t ≤ y`). -/
private def cmpDir (dir : Bool) (t y : ℝ) : Prop := if dir then t ≤ y else y ≤ t

/-- **The `dir = false` case.** For a finite `T ⊆ [0,1]` and `x ∈ [0,1]`, there is a
rational `q ∈ [0,1]` with `q ≤ t ↔ x ≤ t` for every `t ∈ T`. -/
theorem exists_rat_matching_comparisons_false (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ t ∈ T, ((q:ℝ) ≤ t ↔ x ≤ t) := by
  set Tlt := T.filter (fun t => t < x) with hTltdef
  by_cases hempty : Tlt.Nonempty
  · obtain ⟨lo, hlomem, hlo_max⟩ := Tlt.exists_max_image id hempty
    have hlo_lt_x : lo < x := (Finset.mem_filter.mp hlomem).2
    have hlo_nonneg : 0 ≤ lo := (hT lo (Finset.mem_filter.mp hlomem).1).1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_x
    refine ⟨q, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
    intro t ht
    by_cases htlt : t < x
    · have htmem : t ∈ Tlt := Finset.mem_filter.mpr ⟨ht, htlt⟩
      have : t ≤ lo := hlo_max t htmem
      constructor
      · intro hqt; linarith
      · intro; linarith
    · push Not at htlt
      constructor
      · intro; linarith
      · intro; linarith [hq2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro t ht
    have hxt : x ≤ t := by
      by_contra hc
      push Not at hc
      have : t ∈ Tlt := Finset.mem_filter.mpr ⟨ht, hc⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty t)
    have ht0 : (0:ℝ) ≤ t := (hT t ht).1
    simp [ht0, hxt]

/-- **The `dir = true` case.** For a finite `T ⊆ [0,1]` and `x ∈ [0,1]`, there is a
rational `q ∈ [0,1]` with `t ≤ q ↔ t ≤ x` for every `t ∈ T`. -/
theorem exists_rat_matching_comparisons_true (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ t ∈ T, (t ≤ (q:ℝ) ↔ t ≤ x) := by
  set Tgt := T.filter (fun t => x < t) with hTgtdef
  by_cases hempty : Tgt.Nonempty
  · obtain ⟨hi, himem, hi_min⟩ := Tgt.exists_min_image id hempty
    have hx_lt_hi : x < hi := (Finset.mem_filter.mp himem).2
    have hhi_le_one : hi ≤ 1 := (hT hi (Finset.mem_filter.mp himem).1).2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx_lt_hi
    refine ⟨q, ⟨by linarith [hx.1], by linarith⟩, ?_⟩
    intro t ht
    by_cases htgt : x < t
    · have htmem : t ∈ Tgt := Finset.mem_filter.mpr ⟨ht, htgt⟩
      have : hi ≤ t := hi_min t htmem
      constructor
      · intro hqt; linarith
      · intro; linarith
    · push Not at htgt
      constructor
      · intro; linarith
      · intro; linarith [hq1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro t ht
    have htx : t ≤ x := by
      by_contra hc
      push Not at hc
      have : t ∈ Tgt := Finset.mem_filter.mpr ⟨ht, hc⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty t)
    have ht1 : t ≤ (1:ℝ) := (hT t ht).2
    simp [ht1, htx]

/-- **The unified statement, matching `cmpDir`'s two branches.** -/
theorem exists_rat_matching_comparisons (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (dir : Bool) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ t ∈ T, (cmpDir dir t (q:ℝ) ↔ cmpDir dir t x) := by
  unfold cmpDir
  cases dir with
  | false =>
    simpa using exists_rat_matching_comparisons_false T hT x hx
  | true =>
    simpa using exists_rat_matching_comparisons_true T hT x hx

/-- **The `cornerLe`-shaped version.** For a finite `T ⊆ [0,1]`, `x ∈ [0,1]`, and a
comparison orientation `cUp`, there is a rational `q ∈ [0,1]` such that, for every
`t ∈ T`, `(if cUp then q ≤ t else t ≤ q) ↔ (if cUp then x ≤ t else t ≤ x)` — exactly the
shape `cornerLe`'s per-coordinate condition takes (with `t` the sample coordinate, `x`/`q`
the corner-point coordinate). -/
theorem exists_rat_matching_cornerCoord (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (cUp : Bool) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧
      ∀ t ∈ T, ((if cUp then (q:ℝ) ≤ t else t ≤ (q:ℝ)) ↔ (if cUp then x ≤ t else t ≤ x)) := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_matching_comparisons T hT (!cUp) x hx
  refine ⟨q, hq1, ?_⟩
  intro t ht
  have := hq2 t ht
  unfold cmpDir at this
  cases cUp <;> simpa using this

end SteinGate
