/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl second term: pointwise core and eventual (in `r`) vanishing

**Continues the M4 bracket-residual chaining thread** (`GineNicklStoppingTime.lean`,
`GineNicklStoppingTimeConstruction.lean`, `GineNicklTermSummation.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). The second term of Giné–Nickl's decomposition (eq. `(3.206)`),
`(f - a_r)·I{r ≤ τf}` — the "never stopped by `r`" contribution — is the one term whose control is
genuinely asymptotic, not a per-level threshold bound like terms 1/3/4: the source's argument is
that as the horizon `r → ∞`, the stopping time is a.s. finite (the process's oscillation
eventually exceeds any fixed threshold, under the entropy condition), so the event `{r ≤ τf}`
eventually stops happening at all, and the term vanishes.

**What this file closes.** The genuinely algebraic core of that asymptotic argument:
`stoppingTimeUpTo`'s definition (`GineNicklStoppingTimeConstruction.lean`) means that once *any*
witness level `k₀` where the threshold is exceeded is found within the search horizon, every
larger horizon `r` reports a stopping time `≤ k₀` — so for `r > k₀`, `r ≤ τ_r` is simply false.
Composed with an a.e.-finiteness hypothesis on the witness (`hfin`, this file's one assumption —
the a.e. counterpart of the source's a.s.-finite stopping time, itself resting on the entropy
condition), this gives a clean, sorry-free fact: **for a.e. `ω`, the second term's defining event
`{r ≤ τ_r(ω)}` eventually (as `r → ∞`) never holds.**

**What this does not yet close (the honest residual).** Turning "a.e. eventually empty" into "the
*outer probability* of the event tends to `0`" is not a free step for outer probability the way it
would be for an ordinary measure on measurable sets: continuity of a measure from above along a
decreasing family of sets is a genuine theorem requiring those sets (or at least a
finite-measure member of the family) to be measurable — for arbitrary, possibly non-measurable
outer-probability events, naive continuity-from-above is false in general (this is exactly why
Hoffmann-Jørgensen's theory needs measurable envelopes, `lean/SteinGate/MeasurableEnvelope.lean`, rather
than treating `outerProb` as an ordinary measure). Composing this file's a.e. pointwise fact with
the measurable-envelope machinery to get a genuine `Filter.Tendsto (fun r => (outerProb μ
(secondTermEvent r)).toReal) Filter.atTop (nhds 0)` statement is the next concrete step, not
attempted here to avoid a shortcut that would either be unsound or need an unjustified `sorry`. -/
import Mathlib
import SteinGate.GineNickl.GineNicklStoppingTimeConstruction

namespace SteinGate

open MeasureTheory Filter

/-- **Witness stabilization**: if the threshold is exceeded at some level `k₀ ≥ j` within the
search horizon (`k₀ ≤ r`), the stopping time reports a value `≤ k₀` — increasing the horizon past
`k₀` can only ever find an *earlier or equal* witness, never force a later one, since `k₀` itself
remains a valid candidate for every larger horizon. -/
theorem stoppingTimeUpTo_le_of_witness (ell alpha : ℕ → ℝ) {j k₀ r : ℕ}
    (hjk₀ : j ≤ k₀) (hk₀r : k₀ ≤ r) (hwit : alpha k₀ < ell k₀) :
    stoppingTimeUpTo ell alpha j r ≤ k₀ := by
  unfold stoppingTimeUpTo
  have h : ∃ k, j ≤ k ∧ k ≤ r ∧ alpha k < ell k := ⟨k₀, hjk₀, hk₀r, hwit⟩
  rw [dite_eq_left h]
  exact Nat.find_min' h ⟨hjk₀, hk₀r, hwit⟩

/-- **The second term's defining event is eventually false, once the horizon passes any
witness level.** Direct corollary of `stoppingTimeUpTo_le_of_witness`: once `r` strictly exceeds a
witness `k₀`, the reported stopping time is `≤ k₀ < r`, so `r ≤ τ_r` fails. -/
theorem not_le_stoppingTimeUpTo_of_witness (ell alpha : ℕ → ℝ) {j k₀ r : ℕ}
    (hjk₀ : j ≤ k₀) (hwit : alpha k₀ < ell k₀) (hr : k₀ < r) :
    ¬ (r ≤ stoppingTimeUpTo ell alpha j r) := by
  have hle : stoppingTimeUpTo ell alpha j r ≤ k₀ :=
    stoppingTimeUpTo_le_of_witness ell alpha hjk₀ hr.le hwit
  omega

/-- **Second term, deterministic pointwise core** (matching the source's envelope bound preceding
`(3.208)`: `|f − π_r f|·I{τf ≥ r} ≤ 2F`). Mirrors `gineNickl_firstTerm_pointwise_le`'s domination
shape exactly, with no threshold-exceedance hypothesis needed — unlike terms 1/3/4, the second
term's bound is a plain envelope domination, not a threshold comparison. -/
theorem gineNickl_secondTerm_pointwise_le
    (f a_r F ell : ℝ) (τ r : ℕ) (hF0 : 0 ≤ F) (hosc : |f - a_r| ≤ ell) (hell2F : ell ≤ 2 * F) :
    |f - a_r| * (if r ≤ τ then (1 : ℝ) else 0) ≤ (2 * F) * (if r ≤ τ then (1 : ℝ) else 0) := by
  by_cases h : r ≤ τ
  · rw [ite_eq_left h, mul_one, mul_one]; exact hosc.trans hell2F
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- **A.e. eventual vanishing of the second term's event, as `r → ∞`.** Given `hfin` — the a.e.
counterpart of the source's a.s.-finite stopping time: for a.e. `ω`, *some* level `k ≥ j` has the
threshold exceeded by the (genuinely `ω`-dependent) oscillation `ell l ω` — the event `{r ≤
τ_r(ω)}` eventually (in `r`) never holds, for a.e. `ω`. This is the a.e. pointwise fact the
measurable-envelope route (see this file's header) would need to conclude the outer-probability
limit is `0`. -/
theorem ae_eventually_not_le_stoppingTimeUpTo
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j : ℕ)
    (hfin : ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < ell k ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, ¬ (r ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r) := by
  filter_upwards [hfin] with ω hω
  obtain ⟨k₀, hjk₀, hwit⟩ := hω
  rw [eventually_atTop]
  exact ⟨k₀ + 1, fun r hr =>
    not_le_stoppingTimeUpTo_of_witness (fun l => ell l ω) alpha hjk₀ hwit (by omega)⟩

end SteinGate
