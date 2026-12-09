/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl maximal tail bound composed with the nested-partition counting bound

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `GineNicklNestedPartition.lean`, `GineNicklBracketCountingBound.lean`,
`GineNicklStoppingTimeConstruction.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Composes the two pieces
the user asked to connect: `outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF`
(`GineNicklMaximalTail.lean`, the maximal-tail bound, `log(s.card)`-dependent) and
`nestedCellFin_range_card_le` (`GineNicklBracketCountingBound.lean`, the counting bound
`Ñ_k ≤ N_j⋯N_k`). The maximal-tail bound's `Real.log (s.card : ℝ)` term is *exactly* the quantity
Giné–Nickl's own entropy-sum estimate needs bounded by `log Ñ_k` (their inequality (a),
`Σ 2^{-k} log Ñ_k ≤ 4 ∫ log N_[](...) dτ`, `BRACKET_RESIDUAL_ANDERSON.md`'s "Recommended next
session's plan"). Substituting a cardinality *upper bound* (rather than the exact `s.card`) into
the maximal-tail bound is the natural composition point: whenever the finite index set `s` a
caller applies the maximal-tail bound to is a set of *distinct nested cells* (so `s.card ≤
N_j⋯N_k` by the counting bound), the tail bound holds with `N_j⋯N_k` substituted for `s.card`
directly — no need to know `s.card` exactly. -/
import Mathlib
import SteinGate.GineNickl.GineNicklMaximalTail

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **The maximal-tail bound, generalized to a cardinality upper bound.** Same hypotheses as
`outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF`, except the exact card `s.card` is replaced by
any upper bound `M` (e.g. the nested-partition counting bound `Ñ_k ≤ N_j⋯N_k` from
`nestedCellFin_range_card_le`) — `Real.log` is monotone, so the conclusion holds with `M`
substituted for `s.card`. This is the direct composition point: a caller with a family indexed by
*distinct nested cells* need only supply the counting bound's cardinality estimate, not the exact
(generally unknown/hard-to-track) cardinality of the specific index set in play. -/
theorem outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF_of_card_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {lam : ℝ} (hlam : 0 < lam)
    (hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ)
    (hlogsum_int : Integrable (fun ω => Real.log (∑ i ∈ s, Real.exp (lam * X i ω))) μ)
    (hsup_nonneg : 0 ≤ᵐ[μ] (fun ω => s.sup' hs (fun i => X i ω)))
    {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : s.card ≤ M) :
    outerProb μ {ω | t < s.sup' hs (fun i => X i ω)}
      ≤ ENNReal.ofReal ((Real.log (M : ℝ) + (c : ℝ) * lam ^ 2 / 2) / (lam * t)) := by
  refine (outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF hs hX hlam hsup_int hlogsum_int
    hsup_nonneg ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hlog_le : Real.log (s.card : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hcard_pos (by exact_mod_cast hM)
  have hlamt_pos : 0 < lam * t := mul_pos hlam ht
  gcongr

end SteinGate
