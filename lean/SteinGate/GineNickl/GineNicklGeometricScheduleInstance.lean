/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Instantiating the apparatus: discharging `hgeom`/`hfin` from a geometric threshold schedule

**Continues the M4 bracket-residual chaining thread** (`GineNicklTermSummation.lean`,
`GineNicklSecondTermVanishing.lean`, `GineNicklSecondTermOuterProbLimit.lean`,
`BRACKET_RESIDUAL_ANDERSON.md`). The last two closed theorems, `outerProb_thirdTerm_union_le_geometric`
/`outerProb_fourthTerm_union_le_geometric` (`GineNicklTermSummation.lean`) and
`tendsto_outerProb_secondTermEvent`(`GineNicklSecondTermOuterProbLimit.lean`), each carry one bare
assumed hypothesis (`hgeom`, `hfin`) rather than a derivation from more primitive data. This file
is the first slice of "instantiate the whole apparatus": rather than building a full concrete
i.i.d. empirical process with a genuine L²-bracketing cover (the large, genuinely multi-session
remainder — see `BRACKET_RESIDUAL_ANDERSON.md`'s plan), it connects `hgeom` and `hfin` to a single,
standard, checkable choice — a **geometric threshold schedule** `α_{n,k} := α₀ · 2^{-k}` — which is
exactly what an entropy-integral condition of the usual `∫√(log N_{[]}(ε,F,L²)) dε < ∞` shape
reduces to once the bracket counts `N_k` and the threshold schedule are both chosen at the
standard geometric/dyadic rate (Giné–Nickl's own `α_{n,k}` is precisely a scale of this form).

**What this closes.**
- `outerProb_le_of_alpha_eventually_le_t` — a fully general derivation of `hgeom`'s exact shape:
  given *any* threshold sequence `alpha` that is eventually `≤ t` from some level `K₀` onward
  (the geometric schedule's defining property, `alpha k = alpha₀ · 2⁻ᵏ → 0`), the per-level
  event `{t < alpha(k-1)·indicator}` is bounded by a geometric envelope `C·(1/2)^(k-1-j)` for an
  explicit, **`r`-independent** constant `C` — the key point being that `C` must not depend on
  `r`, or the resulting bound (`outerProb_thirdTerm_union_le_geometric` et al.) would blow up as
  `r → ∞` rather than staying bounded by `2C`; a naive "trivial" choice of `C` scaled to the
  current `r` would satisfy `hgeom` syntactically but produce a useless, diverging final bound.
  Fully generic in the underlying set family, so it instantiates both
  `outerProb_thirdTerm_union_le_geometric`'s and `outerProb_fourthTerm_union_le_geometric`'s
  identically-shaped `hgeom` hypotheses.
- `hfin_of_base_level_exceedance` — a one-line derivation of `hfin` (the a.e.-finiteness
  hypothesis `tendsto_outerProb_secondTermEvent` needs) from the mildest possible non-degeneracy
  condition: the *coarsest* level's oscillation exceeds *its own* threshold a.e. (`alpha j <
  ell j ω`) — a witness at `k = j` itself. This matches the applied intuition directly: at the
  coarsest dyadic level the bracket cell is largest, so its oscillation is generically bounded
  away from zero, while `alpha_j` (the top of a schedule *decreasing* in `k`) is the schedule's
  largest value — so the base case is exactly where the exceedance condition is easiest to
  satisfy, not a special-case workaround. -/
import Mathlib
import SteinGate.GineNickl.GineNicklSecondTermVanishing
import SteinGate.GineNickl.OuterProbability

namespace SteinGate

open MeasureTheory Filter
open scoped ENNReal

open Classical in
/-- **Geometric-schedule discharge of `hgeom`'s exact shape.** Given a threshold sequence
`alpha` that is eventually (past level `K₀`) `≤ t`, there is an `r`-independent constant `C ≥ 0`
bounding the per-level threshold-exceedance probability by a geometric envelope, for *any*
underlying event family `s`. Two regimes: past `K₀` the event is provably empty (since
`alpha(k-1) ≤ t` forces `alpha(k-1) * indicator ≤ t` regardless of the indicator, using `0 ≤ t`),
contributing `0`; at or before `K₀` the trivial bound `outerProb ≤ 1` (probability measure)
suffices, since `C := 2^(K₀+1)` dominates `2^(k-1-j)` for every `k - 1 ≤ K₀`. -/
theorem outerProb_le_of_alpha_eventually_le_t
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alpha : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (K₀ : ℕ) (hK₀ : ∀ k, K₀ < k → alpha k ≤ t)
    (s : ℕ → Set Ω) (j r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, j < k → k ≤ r →
      (outerProb μ {ω | t < alpha (k - 1) * (if ω ∈ s k then (1 : ℝ) else 0)}).toReal
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j) := by
  refine ⟨(2 : ℝ) ^ (K₀ + 1), by positivity, fun k _ _ => ?_⟩
  by_cases hk : K₀ < k - 1
  · -- Past the schedule's crossover: the event is empty.
    have halpha_le : alpha (k - 1) ≤ t := hK₀ (k - 1) hk
    have hempty : {ω | t < alpha (k - 1) * (if ω ∈ s k then (1 : ℝ) else 0)} = (∅ : Set Ω) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      by_cases hω : ω ∈ s k
      · simp only [ite_eq_left hω, mul_one]; exact halpha_le
      · simp only [ite_eq_right hω, mul_zero]; exact ht
    rw [hempty]
    simp only [outerProb, measure_empty, ENNReal.toReal_zero]
    positivity
  · -- At or before the crossover: the trivial probability bound suffices.
    push Not at hk
    have hprob_le_one : (outerProb μ {ω | t < alpha (k - 1) *
        (if ω ∈ s k then (1 : ℝ) else 0)}).toReal ≤ 1 := by
      have hle1 : outerProb μ {ω | t < alpha (k - 1) *
          (if ω ∈ s k then (1 : ℝ) else 0)} ≤ 1 := prob_le_one
      have hne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      have := ENNReal.toReal_mono hne hle1
      simpa using this
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) * (1 / 2 : ℝ) ^ (k - 1 - j) := by
      have hexp_le : k - 1 - j ≤ K₀ + 1 := by omega
      have hle : (2 : ℝ) ^ (k - 1 - j) ≤ (2 : ℝ) ^ (K₀ + 1) :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      calc (1 : ℝ) = (2 : ℝ) ^ (k - 1 - j) * (1 / 2 : ℝ) ^ (k - 1 - j) := by
            rw [← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ (K₀ + 1) * (1 / 2 : ℝ) ^ (k - 1 - j) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    exact hprob_le_one.trans hpow_ge

/-- **Base-level non-degeneracy discharges `hfin`.** If the coarsest level's oscillation exceeds
its own threshold a.e. — the mildest possible non-degeneracy assumption on a genuine (not
identically-collapsed) function class — the a.e.-finiteness hypothesis
`tendsto_outerProb_secondTermEvent` needs holds immediately, with `k := j` itself as the witness. -/
theorem hfin_of_base_level_exceedance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j : ℕ)
    (hbase : ∀ᵐ ω ∂μ, alpha j < ell j ω) :
    ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < ell k ω := by
  filter_upwards [hbase] with ω hω
  exact ⟨j, le_refl j, hω⟩

end SteinGate
