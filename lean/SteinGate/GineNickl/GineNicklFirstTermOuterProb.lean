/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl first term: from the pointwise core to an outer-probability comparison

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklMaximalTail.lean`, `BRACKET_RESIDUAL_ANDERSON.md`): lifts
`gineNickl_firstTerm_pointwise_le`'s deterministic pointwise inequality (eq. 3.207's core,
`|f-π_j f|·I{τf=j} ≤ 2F·I(2F>α_{n,j})`) to a genuine outer-probability comparison between the two
random quantities, via `outerProb_mono`. A pointwise `≤` between two nonnegative processes always
transfers to a `≤` between their exceedance-outer-probabilities at any common threshold — this is
the standard route from "deterministic domination" to "tail-probability domination" that the
source's own passage from the pointwise bound to `(3.207)`'s expectation bound implicitly uses
(monotonicity of the outer expectation `E*` under pointwise domination, here specialized to the
outer-probability/tail form instead of the expectation form).

**Investigation note (2026-07-15).** Before drafting this, considered whether the *previous*
`outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF` (`GineNicklMaximalTail.lean`) needed a
similar fix to work on absolute values / doubled sub-Gaussian families, worried the artificial
`0 ≤ᵐ[μ] Y` hypothesis there was a design flaw for genuinely centered/signed empirical-process
quantities. On inspection this concern doesn't apply: Giné–Nickl's actual application of the
finite-max bound is always to manifestly nonnegative quantities built from oscillations/envelopes
(`ℓ_k f`, `F`), never to a raw signed empirical-process value directly — so the earlier lemma's
scope already matches the real use case; no fix was needed, and none is attempted here. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTime
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory

/-- **First term, lifted to outer probability.** Given `gineNickl_firstTerm_pointwise_le`'s
pointwise hypotheses held at every `ω` (envelope nonnegativity, oscillation domination, the
threshold-exceeded-at-stopping fact), the exceedance outer-probability of the deviation term
`|f - a_j|·I{τ=j}` above any threshold `t` is dominated by that of the envelope-threshold term
`2F·I(alpha<2F)` — the deterministic pointwise domination transfers to the two random quantities'
tail outer-probabilities via `outerProb_mono`. -/
theorem outerProb_firstTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f a_j F alpha ell : Ω → ℝ) (τ j : ℕ) (t : ℝ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hosc : ∀ ω, |f ω - a_j ω| ≤ ell ω)
    (hell2F : ∀ ω, ell ω ≤ 2 * F ω) (hthresh : τ = j → ∀ ω, alpha ω < ell ω) :
    outerProb μ {ω | t < |f ω - a_j ω| * (if τ = j then (1 : ℝ) else 0)}
      ≤ outerProb μ {ω | t < (2 * F ω) * (if alpha ω < 2 * F ω then (1 : ℝ) else 0)} := by
  apply outerProb_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  exact gineNickl_firstTerm_pointwise_le (f ω) (a_j ω) (F ω) (alpha ω) (ell ω) τ j
    (hF0 ω) (hosc ω) (hell2F ω) (fun h => hthresh h ω)

end SteinGate
