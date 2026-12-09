/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl first term: the genuine expectation estimate (3.207)

**Continues the M4 bracket-residual chaining thread** (`GineNicklFirstTermOuterProb.lean`,
`GineNicklDyadicIntervalCover.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Every prior lift of the
first term's pointwise core (`gineNickl_firstTerm_pointwise_le`) stayed at the level of a single
threshold comparison (`outerProb_firstTerm_le`) — a *tail* bound, not yet the actual **expectation**
estimate `(3.207)` the source states (`E[|f-π_j f|·I{τf=j}] ≤ 2·E[F·I(α_{n,j}<2F)]`). This file
closes that gap directly: the pointwise domination, lifted over `ω`, transfers to an inequality
between integrals via `integral_mono_of_nonneg` — no tail-probability/Markov detour needed, since
the source's own passage from the pointwise bound to `(3.207)` is exactly monotonicity of the
integral under a pointwise inequality between nonnegative integrands.

**What this closes.** `integral_firstTerm_le` — the genuine expectation form of `(3.207)`: given
the same pointwise hypotheses `outerProb_firstTerm_le` needs, plus integrability of the two
(nonnegative) sides, `∫|f-a_j|·I{τ=j} dμ ≤ ∫2F·I(alpha<2F) dμ`. Composed with
`GineNicklDyadicIntervalCover.lean`'s concrete `dyadicOscillation`, this is a genuine,
compilable instance of `(3.207)`'s content — not just its tail-probability shadow.

**Honest scope note.** This closes term 1's expectation estimate in the shape the pointwise core
already supports. The source's own `(3.207)` carries an explicit constant (`4√n`) coming from a
Markov/Cauchy–Schwarz step specific to the empirical-process normalization `√n(P_n-P)f`, which
this file's abstract `f`/`a_j` don't yet instantiate — that normalization, and the analogous
expectation forms of terms 2/3/4 (`(3.208)`–`(3.211)`), remain the next concrete steps. -/
import Mathlib
import SteinGate.GineNickl.GineNicklFirstTermOuterProb
import SteinGate.GineNickl.GineNicklDyadicIntervalCover

namespace SteinGate

open MeasureTheory

/-- **Term 1's genuine expectation estimate**, the integral form of `(3.207)`: given
`gineNickl_firstTerm_pointwise_le`'s pointwise hypotheses at every `ω`, plus integrability of both
(nonnegative) sides, the expectation of the deviation term is dominated by the expectation of the
envelope-threshold term. Proved by lifting the pointwise inequality over `ω` and applying
`integral_mono_of_nonneg`. -/
theorem integral_firstTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f a_j F alpha ell : Ω → ℝ) (τ j : ℕ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hosc : ∀ ω, |f ω - a_j ω| ≤ ell ω)
    (hell2F : ∀ ω, ell ω ≤ 2 * F ω) (hthresh : τ = j → ∀ ω, alpha ω < ell ω)
    (hint_lhs : Integrable (fun ω => |f ω - a_j ω| * (if τ = j then (1 : ℝ) else 0)) μ)
    (hint_rhs : Integrable (fun ω => (2 * F ω) * (if alpha ω < 2 * F ω then (1 : ℝ) else 0)) μ) :
    ∫ ω, |f ω - a_j ω| * (if τ = j then (1 : ℝ) else 0) ∂μ
      ≤ ∫ ω, (2 * F ω) * (if alpha ω < 2 * F ω then (1 : ℝ) else 0) ∂μ := by
  apply integral_mono_ae hint_lhs hint_rhs
  filter_upwards with ω
  exact gineNickl_firstTerm_pointwise_le (f ω) (a_j ω) (F ω) (alpha ω) (ell ω) τ j
    (hF0 ω) (hosc ω) (hell2F ω) (fun h => hthresh h ω)

/-- **Instantiated against the concrete dyadic cover.** Choosing `ell k x := dyadicOscillation k
x` (the concrete bracket-diameter oscillation) as the base level's oscillation `ell j`, term 1's
expectation estimate holds for the genuine dyadic cover, given the same integrability and
envelope-domination hypotheses. -/
theorem integral_firstTerm_le_dyadic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f a_j F alpha : Ω → ℝ) (x : Ω → ℝ) (τ j : ℕ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hosc : ∀ ω, |f ω - a_j ω| ≤ dyadicOscillation j (x ω))
    (hell2F : ∀ ω, dyadicOscillation j (x ω) ≤ 2 * F ω)
    (hthresh : τ = j → ∀ ω, alpha ω < dyadicOscillation j (x ω))
    (hint_lhs : Integrable (fun ω => |f ω - a_j ω| * (if τ = j then (1 : ℝ) else 0)) μ)
    (hint_rhs : Integrable (fun ω => (2 * F ω) * (if alpha ω < 2 * F ω then (1 : ℝ) else 0)) μ) :
    ∫ ω, |f ω - a_j ω| * (if τ = j then (1 : ℝ) else 0) ∂μ
      ≤ ∫ ω, (2 * F ω) * (if alpha ω < 2 * F ω then (1 : ℝ) else 0) ∂μ :=
  integral_firstTerm_le μ f a_j F alpha (fun ω => dyadicOscillation j (x ω)) τ j
    hF0 hosc hell2F hthresh hint_lhs hint_rhs

end SteinGate
