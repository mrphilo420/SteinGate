/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl term summation: the geometric-series assembly step

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklThirdTermOuterProb.lean`, `GineNicklFourthTermOuterProb.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). Both terms 3 and 4 of Giné–Nickl's decomposition are *sums* over
levels `k` (their eqs. `(3.209)`/`(3.211)`), not single terms — the per-`k` bounds this thread has
built so far (`outerProb_thirdTerm_le`, `outerProb_fourthTerm_le`) need to be summed over `k` to
match the source's own estimates, which the source itself does by "bounding the sums by integrals"
against a geometrically-decaying threshold schedule `α_{n,k}`.

**Provenance note (2026-07-15).** Directly informed by a corpus check of an external, unrelated
but structurally cognate Lean 4 project — `YuanheZ/lean-stat-learning-theory` (Zhang, Lee, Liu,
ICML 2026), a sorry-free formalization of Dudley's covering-number entropy-integral chaining
theorem. Its `dyadicRHS_real`/`dudley_chaining_bound_core` sum per-level bounds via exactly this
geometric-factoring pattern (`Σₖ εₖ · (level bound) ≤ (geometric series) · (base term)`) — not
reused as a dependency (covering entropy ≠ bracketing entropy, the semantics differ), but as the
concrete template for this file's summation lemma, the piece Route A (this project's direct
Giné–Nickl route) was missing. -/
import Mathlib

namespace SteinGate

open Finset

/-- **Geometric-series summation bound**: if a nonnegative sequence `g` is dominated by a
geometrically-decaying envelope `C * (1/2)^(k-b)` for every level `k ≥ b`, then the sum of `g`
over any finite run of consecutive levels starting at `b` is bounded by `2C` — independent of how
many levels are summed. This is the finite-analogue of `sum_geometric_two_le`
(`Σᵢ (1/2)^i ≤ 2`), reindexed to start at an arbitrary base level `b` rather than `0`, matching
the shape a caller summing Giné–Nickl's per-level term-3/4 bounds against a geometric threshold
schedule `α_{n,k}` needs. -/
theorem sum_Ico_le_two_mul_of_le_geometric (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (b n : ℕ)
    (hg : ∀ k, b ≤ k → g k ≤ C * (1 / 2 : ℝ) ^ (k - b)) :
    ∑ k ∈ Finset.Ico b (b + n), g k ≤ 2 * C := by
  calc ∑ k ∈ Finset.Ico b (b + n), g k
      = ∑ i ∈ Finset.range n, g (b + i) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp
    _ ≤ ∑ i ∈ Finset.range n, C * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have hbi : b ≤ b + i := Nat.le_add_right b i
        have := hg (b + i) hbi
        simpa using this
    _ = C * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ C * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC
    _ = 2 * C := by ring

end SteinGate
