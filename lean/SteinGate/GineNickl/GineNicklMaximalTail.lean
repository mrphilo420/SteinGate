/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl maximal tail bound: Markov's inequality applied to the finite-max expectation bound

**Continues the M4 bracket-residual chaining thread** (`JensenLog.lean`, `Ossiander.lean`,
`GineNicklStoppingTime.lean`, `BRACKET_RESIDUAL_ANDERSON.md`): converts the finite-max
*expectation* bound (`integral_finset_sup'_le_of_hasSubgaussianMGF`, Giné–Nickl Lemma 3.5.12's
analogue) into an outer-probability *tail* bound via Markov's inequality, the natural next link
toward a statement shaped like `BracketResidualHypothesis`'s own conclusion
(`lean/SteinGate/Ossiander.lean`), which is stated as an `outerProb` tail bound rather than an
expectation.

**A genuine sign subtlety, caught before formalizing.** Markov's inequality
(`mul_meas_ge_le_integral_of_nonneg`) needs the integrand to be *pointwise nonnegative*, not just
integrable. `s.sup' hs X` need not be — if the underlying `X i`'s are, say, centered empirical-
process values, the max over a finite family can still be negative on some outcomes. Naively
applying Markov to `E[s.sup' hs X] ≤ B` and `s.sup' hs X` itself is **unsound** in general: since
Markov's proof splits `∫ f = ∫_{f≥t} f + ∫_{f<t} f` and needs the second piece nonnegative to drop
it, a very negative `f` off the tail event can make `t · μ{f≥t}` exceed `∫ f` outright. The fix
used here is the direct one — carry an explicit `0 ≤ᵐ[μ] (s.sup' hs X)` hypothesis rather than
silently assuming it or working around it with a `max(·,0)` wrapper (which would need `E[max(Y,0)]`,
a *different, generally larger* quantity than the already-bounded `E[Y]`, and so isn't actually a
fix at all). This matches Giné–Nickl's own actual usage: the finite-max bound is always applied to
manifestly nonnegative quantities (local oscillations `ℓ_k f`, sup-norms), never to a raw
signed empirical-process value directly. -/
import Mathlib
import SteinGate.GineNickl.JensenLog
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **Giné–Nickl maximal tail bound.** For a nonempty finite index set `s`, sub-Gaussian
(constant `c`) functions `X i`, chaining scale `lam > 0`, and a **nonnegative** finite max
`Y := s.sup' hs (fun i => X i ·)` (`hsup_nonneg`), the outer-probability tail of `Y` above any
`t > 0` is bounded by `(Real.log s.card + c·lam²/2) / (lam·t)` — Markov's inequality
(`mul_meas_ge_le_integral_of_nonneg`) applied to the expectation bound
`integral_finset_sup'_le_of_hasSubgaussianMGF` already gives for `E[Y]`. -/
theorem outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {c : ℝ≥0}
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {lam : ℝ} (hlam : 0 < lam)
    (hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ)
    (hlogsum_int : Integrable (fun ω => Real.log (∑ i ∈ s, Real.exp (lam * X i ω))) μ)
    (hsup_nonneg : 0 ≤ᵐ[μ] (fun ω => s.sup' hs (fun i => X i ω)))
    {t : ℝ} (ht : 0 < t) :
    outerProb μ {ω | t < s.sup' hs (fun i => X i ω)}
      ≤ ENNReal.ofReal ((Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) / (lam * t)) := by
  set Y : Ω → ℝ := fun ω => s.sup' hs (fun i => X i ω) with hYdef
  set B : ℝ := (Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) / lam with hBdef
  have hEY : ∫ ω, Y ω ∂μ ≤ B :=
    integral_finset_sup'_le_of_hasSubgaussianMGF hs hX hlam hsup_int hlogsum_int
  have hmarkov : t * μ.real {ω | t ≤ Y ω} ≤ ∫ ω, Y ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hsup_nonneg hsup_int t
  have hmarkov' : μ.real {ω | t ≤ Y ω} ≤ B / t := by
    rw [le_div_iff₀ ht]
    calc μ.real {ω | t ≤ Y ω} * t = t * μ.real {ω | t ≤ Y ω} := by ring
      _ ≤ ∫ ω, Y ω ∂μ := hmarkov
      _ ≤ B := hEY
  have hsub : {ω | t < Y ω} ⊆ {ω | t ≤ Y ω} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have hmono : μ.real {ω | t < Y ω} ≤ μ.real {ω | t ≤ Y ω} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hfinal : μ.real {ω | t < Y ω} ≤ B / t := hmono.trans hmarkov'
  have hne_top : μ {ω | t < Y ω} ≠ ⊤ := measure_ne_top μ _
  calc outerProb μ {ω | t < Y ω} = μ {ω | t < Y ω} := rfl
    _ = ENNReal.ofReal (μ.real {ω | t < Y ω}) := (ENNReal.ofReal_toReal hne_top).symm
    _ ≤ ENNReal.ofReal (B / t) := ENNReal.ofReal_le_ofReal hfinal
    _ = ENNReal.ofReal ((Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) / (lam * t)) := by
        rw [hBdef, div_div]

end SteinGate
