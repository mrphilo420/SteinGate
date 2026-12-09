/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A close *and* matching rational point

`CvMRationalMatch.lean`'s `cvmInd_ratPoint_eq` finds a rational point matching `cvmInd`
exactly, but says nothing about how close that point is to the original — insufficient for
approximating `cornerCdf` (a genuine continuous polynomial in `pt`, not piecewise-constant
like `cvmInd`; see that file's header for why exact equality of the whole `cvmProcessRel`
therefore fails). This file strengthens the construction: for any `δ > 0`, the matching
rational point can *also* be taken within `δ` of the original — combining the exact
`cvmInd` match with `cornerCdf`'s continuity gives an `ε`-approximation of the whole
`cvmProcessRel`, the correct route to the uncountable-sup measurability fact
`SltDudley.lean`'s (inapplicable) continuity-based reduction was meant to supply.
-/
import Mathlib

namespace SteinGate

open Set

/-- **The `dir = false` case, with closeness.** For a finite `T ⊆ [0,1]`, `x ∈ [0,1]`, and
`δ > 0`, there is a rational `q ∈ [0,1]` with `q ≤ t ↔ x ≤ t` for every `t ∈ T`, and
`x - δ < q ≤ x`. -/
theorem exists_rat_matching_close_false (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧ (∀ t ∈ T, ((q:ℝ) ≤ t ↔ x ≤ t)) ∧
      x - δ < (q:ℝ) ∧ (q:ℝ) ≤ x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · -- x = 0: use q := 0 exactly.
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_, by push_cast; linarith, by push_cast; linarith [hx0]⟩
    intro t ht
    have hxt : (0:ℝ) ≤ t := (hT t ht).1
    push_cast
    constructor
    · intro; exact hx0 ▸ hxt
    · intro; exact hxt
  · -- x > 0: build lo (either Tlt's max, or 0), then pick q ∈ (max lo (x-δ), x).
    set Tlt := T.filter (fun t => t < x) with hTltdef
    obtain ⟨lo, hlo_nonneg, hlo_lt_x, hlo_matches⟩ :
        ∃ lo : ℝ, 0 ≤ lo ∧ lo < x ∧ ∀ t ∈ Tlt, t ≤ lo := by
      by_cases hempty : Tlt.Nonempty
      · obtain ⟨lo, hlomem, hlo_max⟩ := Tlt.exists_max_image id hempty
        exact ⟨lo, (hT lo (Finset.mem_filter.mp hlomem).1).1, (Finset.mem_filter.mp hlomem).2, hlo_max⟩
      · refine ⟨0, le_refl 0, hx0, fun t ht => ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at ht
        exact absurd ht (Finset.notMem_empty t)
    set lo1 := max lo (x - δ) with hlo1def
    have hlo1_nonneg : 0 ≤ lo1 := le_trans hlo_nonneg (le_max_left lo (x - δ))
    have hlo1_lt_x : lo1 < x := max_lt hlo_lt_x (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo1_lt_x
    have hq_gt_lo : lo < (q:ℝ) := lt_of_le_of_lt (le_max_left lo (x - δ)) hq1
    have hq_gt_xδ : x - δ < (q:ℝ) := lt_of_le_of_lt (le_max_right lo (x - δ)) hq1
    have hq_nonneg : (0:ℝ) ≤ (q:ℝ) := le_trans hlo1_nonneg (le_of_lt hq1)
    refine ⟨q, ⟨hq_nonneg, le_of_lt (hq2.trans_le hx.2)⟩, ?_, hq_gt_xδ, le_of_lt hq2⟩
    intro t ht
    by_cases htlt : t < x
    · have htmem : t ∈ Tlt := Finset.mem_filter.mpr ⟨ht, htlt⟩
      have hlet : t ≤ lo := hlo_matches t htmem
      constructor
      · intro hqt; linarith
      · intro; linarith
    · push Not at htlt
      constructor
      · intro; linarith
      · intro; linarith [hq2]

/-- **The `dir = true` case, with closeness.** For a finite `T ⊆ [0,1]`, `x ∈ [0,1]`, and
`δ > 0`, there is a rational `q ∈ [0,1]` with `t ≤ q ↔ t ≤ x` for every `t ∈ T`, and
`x ≤ q < x + δ`. -/
theorem exists_rat_matching_close_true (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧ (∀ t ∈ T, (t ≤ (q:ℝ) ↔ t ≤ x)) ∧
      x ≤ (q:ℝ) ∧ (q:ℝ) < x + δ := by
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · -- x = 1: use q := 1 exactly.
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_, by push_cast; linarith [hx1], by push_cast; linarith⟩
    intro t ht
    have hxt : t ≤ (1:ℝ) := (hT t ht).2
    push_cast
    constructor
    · intro _; rw [hx1]; exact hxt
    · intro _; exact hxt
  · -- x < 1: build hi (either Tgt's min, or 1), then pick q ∈ (x, min hi (x+δ)).
    set Tgt := T.filter (fun t => x < t) with hTgtdef
    obtain ⟨hi, hhi_le_one, hx_lt_hi, hhi_matches⟩ :
        ∃ hi : ℝ, hi ≤ 1 ∧ x < hi ∧ ∀ t ∈ Tgt, hi ≤ t := by
      by_cases hempty : Tgt.Nonempty
      · obtain ⟨hi, himem, hi_min⟩ := Tgt.exists_min_image id hempty
        exact ⟨hi, (hT hi (Finset.mem_filter.mp himem).1).2, (Finset.mem_filter.mp himem).2, hi_min⟩
      · refine ⟨1, le_refl 1, hx1, fun t ht => ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at ht
        exact absurd ht (Finset.notMem_empty t)
    set hi1 := min hi (x + δ) with hhi1def
    have hhi1_le_one : hi1 ≤ 1 := le_trans (min_le_left hi (x + δ)) hhi_le_one
    have hx_lt_hi1 : x < hi1 := lt_min hx_lt_hi (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx_lt_hi1
    have hq_lt_hi : (q:ℝ) < hi := lt_of_lt_of_le hq2 (min_le_left hi (x + δ))
    have hq_lt_xδ : (q:ℝ) < x + δ := lt_of_lt_of_le hq2 (min_le_right hi (x + δ))
    have hq_le_one : (q:ℝ) ≤ (1:ℝ) := le_trans (le_of_lt hq2) hhi1_le_one
    refine ⟨q, ⟨le_trans hx.1 (le_of_lt hq1), hq_le_one⟩, ?_, le_of_lt hq1, hq_lt_xδ⟩
    intro t ht
    by_cases htgt : x < t
    · have htmem : t ∈ Tgt := Finset.mem_filter.mpr ⟨ht, htgt⟩
      have hget : hi ≤ t := hhi_matches t htmem
      constructor
      · intro hqt; linarith
      · intro; linarith
    · push Not at htgt
      constructor
      · intro; linarith
      · intro; linarith [hq1]

/-- **The `cornerLe`-shaped version, with closeness.** For a finite `T ⊆ [0,1]`, `x ∈ [0,1]`,
comparison orientation `cUp`, and `δ > 0`, there is a rational `q ∈ [0,1]` matching
`cornerLe`'s per-coordinate condition exactly against every `t ∈ T`, with `|x - q| < δ`. -/
theorem exists_rat_matching_close_cornerCoord (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1)
    (cUp : Bool) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0:ℝ) 1 ∧
      (∀ t ∈ T, ((if cUp then (q:ℝ) ≤ t else t ≤ (q:ℝ)) ↔ (if cUp then x ≤ t else t ≤ x))) ∧
      |x - (q:ℝ)| < δ := by
  cases cUp with
  | true =>
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_rat_matching_close_false T hT x hx δ hδ
    exact ⟨q, hq1, by simpa using hq2, by rw [abs_lt]; constructor <;> linarith⟩
  | false =>
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_rat_matching_close_true T hT x hx δ hδ
    exact ⟨q, hq1, by simpa using hq2, by rw [abs_lt]; constructor <;> linarith⟩

end SteinGate
