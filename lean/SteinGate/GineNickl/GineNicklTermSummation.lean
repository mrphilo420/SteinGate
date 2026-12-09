/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl terms 3/4: summing the per-level outer-probability bound over `k`

**Continues the M4 bracket-residual chaining thread** (`GineNicklThirdTermOuterProb.lean`,
`GineNicklFourthTermOuterProb.lean`, `GineNicklGeometricSummation.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). Terms 3 and 4 of Giné–Nickl's decomposition (eqs. `(3.209)`/
`(3.211)`) are genuinely *sums* over levels `k`, not single terms: the source bounds the outer
probability that *some* level's increment exceeds its threshold by a union bound over levels,
then sums the per-level threshold-exceedance probabilities against a geometrically-decaying
schedule. This file supplies exactly that composition: `outerProb_thirdTerm_union_le`/
`outerProb_fourthTerm_union_le` lift the single-level bounds already closed in
`GineNicklThirdTermOuterProb.lean`/`GineNicklFourthTermOuterProb.lean` to a union bound over
`k ∈ Finset.Ioc j r` via Mathlib's `measure_biUnion_finset_le`, and the `_geometric` corollaries
compose that with `sum_Ico_le_two_mul_of_le_geometric` under an explicit geometric-decay
hypothesis on the per-level threshold-exceedance probability, matching how Giné–Nickl's own
proof "bounds the sums by integrals" against `α_{n,k}`.

**Provenance note (2026-07-15).** The union-bound step is the piece flagged after studying
`YuanheZ/lean-stat-learning-theory`'s chaining architecture (`external/lean-stat-learning-theory/`,
vendored this session): Dudley's own chaining proof assembles its final bound from per-level
increment bounds via exactly this union/sum pattern before invoking a geometric series. Not
reused as a dependency — only the architectural shape is borrowed, the underlying lemmas
(`outerProb_thirdTerm_le`, `sum_Ico_le_two_mul_of_le_geometric`) are this project's own. -/
import Mathlib
import SteinGate.GineNickl.GineNicklThirdTermOuterProb
import SteinGate.GineNickl.GineNicklFourthTermOuterProb
import SteinGate.GineNickl.GineNicklGeometricSummation
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory

/-- **Finite-union subadditivity, in outer-probability language.** A direct restatement of
Mathlib's `measure_biUnion_finset_le` (`outerProb` unfolds to `μ`), giving the union-bound step
every per-level-to-summed-tail argument in this file needs. -/
theorem outerProb_biUnion_le_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (I : Finset ι) (s : ι → Set Ω) :
    outerProb μ (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, outerProb μ (s i) :=
  measure_biUnion_finset_le (μ := μ) I s

/-- **Term 3, summed over levels via a union bound.** The outer probability that *some* level
`k ∈ (j, r]` sees its term-3 increment exceed threshold `t` is bounded by the sum, over those
levels, of the outer probability that the *previous*-level threshold `alpha (k-1)` is exceeded —
each summand supplied by `outerProb_thirdTerm_le`. -/
theorem outerProb_thirdTerm_union_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (t : ℝ)
    (hosc : ∀ k ω, |f ω - a k ω| ≤ ell k ω)
    (hmono : ∀ k ω, ell k ω ≤ ell (k - 1) ω) :
    outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)})
      ≤ ∑ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)} := by
  refine le_trans (outerProb_biUnion_le_sum μ (Finset.Ioc j r) _) (Finset.sum_le_sum ?_)
  intro k hk
  rw [Finset.mem_Ioc] at hk
  exact outerProb_thirdTerm_le μ f a ell alpha hk.1 hk.2 t (hosc k) (hmono k)

/-- **Term 4, summed over levels via a union bound.** The term-4 counterpart of
`outerProb_thirdTerm_union_le`: bounds the outer probability that some level's consecutive-link
increment exceeds `t` by the sum of the previous-level threshold-exceedance probabilities. -/
theorem outerProb_fourthTerm_union_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (t : ℝ)
    (hosc : ∀ k ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω) :
    outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)})
      ≤ ∑ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)} := by
  refine le_trans (outerProb_biUnion_le_sum μ (Finset.Ioc j r) _) (Finset.sum_le_sum ?_)
  intro k hk
  rw [Finset.mem_Ioc] at hk
  exact outerProb_fourthTerm_le μ a ell alpha hk.1 hk.2 t (hosc k)

/-- **Term 3, summed and closed against a geometric threshold schedule.** If the per-level
threshold-exceedance probability (`outerProb`'s real value, finite since `μ` is a probability
measure) is dominated by a geometrically-decaying envelope `C * (1/2)^(k-1-j)`, the whole union
of term-3 exceedance events over `k ∈ (j, r]` has real outer probability at most `2C` —
independent of how large `r` grows, matching Giné–Nickl's own "sum by geometric series" step. -/
theorem outerProb_thirdTerm_union_le_geometric
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (t C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ k ω, |f ω - a k ω| ≤ ell k ω)
    (hmono : ∀ k ω, ell k ω ≤ ell (k - 1) ω)
    (hgeom : ∀ k, j < k → k ≤ r →
      (outerProb μ {ω | t < alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)}).toReal
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j)) :
    (outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)})).toReal
      ≤ 2 * C := by
  have hunion := outerProb_thirdTerm_union_le μ f a ell alpha j r t hosc hmono
  have hunion_ne_top : outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |f ω - a k ω| *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)}) ≠ ⊤ :=
    (measure_lt_top μ _).ne
  have hreal : (outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |f ω - a k ω| *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)})).toReal
      ≤ (∑ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)}).toReal :=
    ENNReal.toReal_mono (by
      refine (ENNReal.sum_lt_top.mpr fun k _ => (measure_lt_top μ _)).ne) hunion
  refine hreal.trans ?_
  have hf : ∀ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)} ≠ ⊤ :=
    fun k _ => (measure_lt_top μ _).ne
  rw [ENNReal.toReal_sum hf]
  have hIoc_eq : Finset.Ioc j r = Finset.Ico (j + 1) (r + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc_eq]
  set g : ℕ → ℝ := fun k => (outerProb μ {ω | t < alpha (k - 1) *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)}).toReal with hg_def
  calc ∑ k ∈ Finset.Ico (j + 1) (r + 1), g k
      ≤ ∑ k ∈ Finset.Ico (j + 1) (r + 1), C * (1 / 2 : ℝ) ^ (k - 1 - j) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hjk : j < k := by omega
        have hkr : k ≤ r := by omega
        simpa [hg_def, Nat.sub_sub] using hgeom k hjk hkr
    _ = ∑ i ∈ Finset.range (r - j), C * (1 / 2 : ℝ) ^ i := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hcount : r + 1 - (j + 1) = r - j := by omega
        rw [hcount]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        omega
    _ = C * ∑ i ∈ Finset.range (r - j), (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (r - j)) hC
    _ = 2 * C := by ring

/-- **Term 4, summed and closed against a geometric threshold schedule.** The term-4 counterpart
of `outerProb_thirdTerm_union_le_geometric`: under the same geometric-decay hypothesis on the
per-level threshold-exceedance probability, the whole union of term-4 exceedance events over
`k ∈ (j, r]` has real outer probability at most `2C`. -/
theorem outerProb_fourthTerm_union_le_geometric
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (t C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ k ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω)
    (hgeom : ∀ k, j < k → k ≤ r →
      (outerProb μ {ω | t < alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)}).toReal
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j)) :
    (outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)})).toReal
      ≤ 2 * C := by
  have hunion := outerProb_fourthTerm_union_le μ a ell alpha j r t hosc
  have hreal : (outerProb μ (⋃ k ∈ Finset.Ioc j r, {ω | t < |a k ω - a (k - 1) ω| *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)})).toReal
      ≤ (∑ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)}).toReal :=
    ENNReal.toReal_mono (by
      refine (ENNReal.sum_lt_top.mpr fun k _ => (measure_lt_top μ _)).ne) hunion
  refine hreal.trans ?_
  have hf : ∀ k ∈ Finset.Ioc j r, outerProb μ {ω | t < alpha (k - 1) *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)} ≠ ⊤ :=
    fun k _ => (measure_lt_top μ _).ne
  rw [ENNReal.toReal_sum hf]
  have hIoc_eq : Finset.Ioc j r = Finset.Ico (j + 1) (r + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc_eq]
  set g : ℕ → ℝ := fun k => (outerProb μ {ω | t < alpha (k - 1) *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)}).toReal with hg_def
  calc ∑ k ∈ Finset.Ico (j + 1) (r + 1), g k
      ≤ ∑ k ∈ Finset.Ico (j + 1) (r + 1), C * (1 / 2 : ℝ) ^ (k - 1 - j) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hjk : j < k := by omega
        have hkr : k ≤ r := by omega
        simpa [hg_def, Nat.sub_sub] using hgeom k hjk hkr
    _ = ∑ i ∈ Finset.range (r - j), C * (1 / 2 : ℝ) ^ i := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hcount : r + 1 - (j + 1) = r - j := by omega
        rw [hcount]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        omega
    _ = C * ∑ i ∈ Finset.range (r - j), (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (r - j)) hC
    _ = 2 * C := by ring

end SteinGate
