/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl nested-cell oscillation: the genuine diameter-monotonicity derivation

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `BRACKET_RESIDUAL_ANDERSON.md`).
`gineNickl_thirdTerm_pointwise_le` (`GineNicklStoppingTimeConstruction.lean`) needed a nesting-
induced monotonicity fact, `ell k ≤ ell (k - 1)`, as a bare hypothesis (`hmono`) — the honest
residual flagged there was deriving it for real from `nestedCell_subset_of_le`
(`GineNicklNestedPartition.lean`) plus an actual diameter/oscillation functional's monotonicity
under `⊆`. This file closes that gap: instantiating `ell k` as the genuine metric diameter
`Metric.diam (nestedCell T j s k)` of the level-`k` nested cell — matching Giné–Nickl's own
`ℓ_k f := sup_{g,h ∈ A_{k,i}} |g - h|` (an L²-diameter, here abstracted to any pseudometric
space `α`, not committing to the L² instance) — the monotonicity follows immediately by composing
nestedness (`nestedCell T j s k ⊆ nestedCell T j s (k-1)`, from `nestedCell_subset_of_le`) with
`Metric.diam_mono` (a subset of a bounded set has no larger diameter). -/
import Mathlib
import SteinGate.GineNickl.GineNicklNestedPartition

namespace SteinGate

open Metric

/-- **The genuine nested-cell oscillation functional**: `ell T j s k := diam (nestedCell T j s k)`,
the metric diameter of the level-`k` nested cell — Giné–Nickl's own `ℓ_k f`, instantiated on the
nested-cell construction rather than left as an abstract sequence. -/
noncomputable def nestedCellOscillation {α ι : Type*} [PseudoMetricSpace α] (T : ℕ → ι → Set α)
    (j : ℕ) (s : ℕ → ι) (k : ℕ) : ℝ :=
  Metric.diam (nestedCell T j s k)

/-- **Nesting-induced oscillation monotonicity, derived for real**: for `j < k`, the level-`k`
nested cell's oscillation is at most the level-`(k-1)` nested cell's oscillation, *provided* the
level-`(k-1)` cell is metrically bounded (`hbdd` — automatic for a genuine bracket cell of finite
L²-diameter, the only case Giné–Nickl's construction ever produces; a subtlety `Metric.diam` alone
cannot discharge, since an unbounded set's diameter is junk-valued `0`). Proved by composing
`nestedCell_subset_of_le` (nestedness: the level-`k` cell is a subset of the level-`(k-1)` cell)
with `Metric.diam_mono` (diameter is monotone under `⊆` for a bounded ambient set). This is exactly
the `hmono` hypothesis `gineNickl_thirdTerm_pointwise_le`
(`GineNicklStoppingTimeConstruction.lean`) needed as a bare assumption, now discharged from the
actual nested-cell construction. -/
theorem nestedCellOscillation_le_of_lt {α ι : Type*} [PseudoMetricSpace α] (T : ℕ → ι → Set α)
    (j : ℕ) (s : ℕ → ι) {k : ℕ} (hjk : j < k)
    (hbdd : Bornology.IsBounded (nestedCell T j s (k - 1))) :
    nestedCellOscillation T j s k ≤ nestedCellOscillation T j s (k - 1) :=
  Metric.diam_mono (nestedCell_subset_of_le T j s (by omega) (by omega)) hbdd

/-- **The same-cell deviation bound, discharged for real**: two points both lying in the same
level-`k` nested cell are at distance no more than the cell's own diameter — the elementary fact
`Metric.dist_le_diam_of_mem`, restated in `nestedCellOscillation`'s vocabulary. This is exactly
the `hosc`-style hypothesis every pointwise core in this thread (`gineNickl_firstTerm_pointwise_le`,
`gineNickl_thirdTerm_pointwise_le`) has so far taken as a bare assumption. -/
theorem dist_le_nestedCellOscillation {α ι : Type*} [PseudoMetricSpace α] (T : ℕ → ι → Set α)
    (j : ℕ) (s : ℕ → ι) {k : ℕ} {x y : α} (hbdd : Bornology.IsBounded (nestedCell T j s k))
    (hx : x ∈ nestedCell T j s k) (hy : y ∈ nestedCell T j s k) :
    dist x y ≤ nestedCellOscillation T j s k :=
  Metric.dist_le_diam_of_mem hbdd hx hy

/-- **The real-valued specialization**: for a nested-cell construction on `ℝ` itself (the case
this thread's other files actually use, since `f`, `π_k f` are real-valued throughout), the
same-cell deviation bound reads as the familiar `|x - y| ≤ ell k` via `Real.dist_eq`. -/
theorem abs_sub_le_nestedCellOscillation {ι : Type*} (T : ℕ → ι → Set ℝ) (j : ℕ) (s : ℕ → ι)
    {k : ℕ} {x y : ℝ} (hbdd : Bornology.IsBounded (nestedCell T j s k))
    (hx : x ∈ nestedCell T j s k) (hy : y ∈ nestedCell T j s k) :
    |x - y| ≤ nestedCellOscillation T j s k := by
  rw [← Real.dist_eq]
  exact dist_le_nestedCellOscillation T j s hbdd hx hy

end SteinGate
