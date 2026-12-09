/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Giné–Nickl terms 2/3/4: the genuine expectation estimates (3.208)/(3.209)/(3.211)

**Continues the M4 bracket-residual chaining thread** (`GineNicklFirstTermExpectation.lean`,
`GineNicklSecondTermVanishing.lean`, `GineNicklThirdTermOuterProb.lean`,
`GineNicklFourthTermOuterProb.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Mirrors
`integral_firstTerm_le`'s "lift the deterministic pointwise core over `ω`, integrate via
monotonicity" pattern for the remaining three terms — closing the genuine expectation forms of
`(3.208)` (term 2), `(3.209)` (term 3, summed over `k`), and `(3.211)` (term 4, summed over `k`).

**What this closes.**
- `integral_secondTerm_le` — the integral form of `(3.208)`: `∫|f-a_r|·I{r≤τ} dμ ≤ 2∫F·I{r≤τ} dμ`,
  directly from `gineNickl_secondTerm_pointwise_le` via `integral_mono_ae`.
- `integral_thirdTerm_le`/`integral_fourthTerm_le` — the *per-level* expectation bound (each `k`
  individually): `∫|f-a k|·I{τ=k} dμ ≤ alpha(k-1)·μ{τ=k}` (term 3) and the fourth term's
  consecutive-link analogue, both from the respective pointwise cores.
- `integral_thirdTerm_sum_le`/`integral_fourthTerm_sum_le` — the genuinely **summed** expectation
  bound matching `(3.209)`/`(3.211)`'s own shape (a sum over `k`, not a single term):
  `∫ Σ_{k∈(j,r]} |f-a k|·I{τ=k} dμ = Σ_k ∫|f-a k|·I{τ=k} dμ ≤ Σ_k alpha(k-1)·μ{τ=k}`, via
  linearity of the integral over a finite sum (`integral_finsetSum`) composed with the per-level
  bound above.

**What else this closes.** `integral_thirdTerm_sum_le_geometric` and
`integral_fourthTerm_sum_le_geometric`: composing the summed expectation bounds with the
geometric-decay lemma `sum_Ico_le_two_mul_of_le_geometric` gives an *r-independent* bound `2C` on
both summed terms. **Honest scope note**: the source's own explicit numerical constants (which
come from the `√n(P_n-P)f` normalization, not yet instantiated) are still not attached; that
requires the concrete function class and the variance/Chebyshev inputs. -/
import Mathlib
import SteinGate.GineNickl.GineNicklSecondTermVanishing
import SteinGate.GineNickl.GineNicklThirdTermOuterProb
import SteinGate.GineNickl.GineNicklFourthTermOuterProb
import SteinGate.GineNickl.GineNicklGeometricSummation

namespace SteinGate

open MeasureTheory

/-! ## Term 2: the integral form of (3.208) -/

/-- **Term 2's genuine expectation estimate**, the integral form of `(3.208)`. -/
theorem integral_secondTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f a_r F ell : Ω → ℝ) (τ r : ℕ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hosc : ∀ ω, |f ω - a_r ω| ≤ ell ω) (hell2F : ∀ ω, ell ω ≤ 2 * F ω)
    (hint_lhs : Integrable (fun ω => |f ω - a_r ω| * (if r ≤ τ then (1 : ℝ) else 0)) μ)
    (hint_rhs : Integrable (fun ω => (2 * F ω) * (if r ≤ τ then (1 : ℝ) else 0)) μ) :
    ∫ ω, |f ω - a_r ω| * (if r ≤ τ then (1 : ℝ) else 0) ∂μ
      ≤ ∫ ω, (2 * F ω) * (if r ≤ τ then (1 : ℝ) else 0) ∂μ := by
  apply integral_mono_ae hint_lhs hint_rhs
  filter_upwards with ω
  exact gineNickl_secondTerm_pointwise_le (f ω) (a_r ω) (F ω) (ell ω) τ r
    (hF0 ω) (hosc ω) (hell2F ω)

/-! ## Term 3: the per-level bound and its sum, (3.209) -/

/-- **Term 3's per-level expectation bound.** Lifting `gineNickl_thirdTerm_pointwise_le` over `ω`
and integrating: the expectation of the deviation term at level `k` is dominated by
`alpha(k-1)` times the ordinary probability of the "stopped exactly at `k`" event. -/
theorem integral_thirdTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hosc : ∀ ω, |f ω - a k ω| ≤ ell k ω) (hmono : ∀ ω, ell k ω ≤ ell (k - 1) ω)
    (hint_lhs : Integrable (fun ω => |f ω - a k ω| *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ)
    (hint_rhs : Integrable (fun ω => alpha (k - 1) *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ) :
    ∫ ω, |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ
      ≤ ∫ ω, alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ := by
  apply integral_mono_ae hint_lhs hint_rhs
  filter_upwards with ω
  exact gineNickl_thirdTerm_pointwise_le (f ω) (fun l => a l ω) (fun l => ell l ω) alpha
    hjk hkr (hosc ω) (hmono ω)

/-- **Term 3's summed expectation bound**, the genuine integral form of `(3.209)`: the
expectation of the *sum* over `k ∈ (j,r]` of the deviation terms is dominated by the
corresponding sum of `alpha(k-1)`-weighted probabilities — linearity of the integral
(`integral_finsetSum`) composed with the per-level bound above. -/
theorem integral_thirdTerm_sum_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ)
    (hosc : ∀ k ω, |f ω - a k ω| ≤ ell k ω)
    (hmono : ∀ k ω, ell k ω ≤ ell (k - 1) ω)
    (hint_lhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => |f ω - a k ω| *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ)
    (hint_rhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => alpha (k - 1) *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ) :
    ∫ ω, ∑ k ∈ Finset.Ioc j r, |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ
      ≤ ∑ k ∈ Finset.Ioc j r, ∫ ω, alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ := by
  rw [integral_finsetSum _ hint_lhs]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Ioc] at hk
  exact integral_thirdTerm_le μ f a ell alpha hk.1 hk.2 (hosc k) (hmono k)
    (hint_lhs k (Finset.mem_Ioc.mpr hk)) (hint_rhs k (Finset.mem_Ioc.mpr hk))

/-! ## Term 4: the per-level bound and its sum, (3.211) -/

/-- **Term 4's per-level expectation bound.** The term-4 counterpart of
`integral_thirdTerm_le`. -/
theorem integral_fourthTerm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) {j r k : ℕ} (hjk : j < k) (hkr : k ≤ r)
    (hosc : ∀ ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω)
    (hint_lhs : Integrable (fun ω => |a k ω - a (k - 1) ω| *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ)
    (hint_rhs : Integrable (fun ω => alpha (k - 1) *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ) :
    ∫ ω, |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ
      ≤ ∫ ω, alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ := by
  apply integral_mono_ae hint_lhs hint_rhs
  filter_upwards with ω
  exact gineNickl_fourthTerm_pointwise_le (fun l => a l ω) (fun l => ell l ω) alpha hjk hkr
    (hosc ω)

/-- **Term 4's summed expectation bound**, the genuine integral form of `(3.211)`. -/
theorem integral_fourthTerm_sum_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ)
    (hosc : ∀ k ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω)
    (hint_lhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => |a k ω - a (k - 1) ω| *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ)
    (hint_rhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => alpha (k - 1) *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ) :
    ∫ ω, ∑ k ∈ Finset.Ioc j r, |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ
      ≤ ∑ k ∈ Finset.Ioc j r, ∫ ω, alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ := by
  rw [integral_finsetSum _ hint_lhs]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Ioc] at hk
  exact integral_fourthTerm_le μ a ell alpha hk.1 hk.2 (hosc k)
    (hint_lhs k (Finset.mem_Ioc.mpr hk)) (hint_rhs k (Finset.mem_Ioc.mpr hk))

set_option maxHeartbeats 800000 in
/-- **Term 3, summed against a geometric schedule.** If each per-level expectation bound is dominated by `C * (1/2)^(k-1-j)`, then the whole summed term-3 expectation is at most `2C`, independent of `r`. -/
theorem integral_thirdTerm_sum_le_geometric
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (hjr : j ≤ r) (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ k ω, |f ω - a k ω| ≤ ell k ω)
    (hmono : ∀ k ω, ell k ω ≤ ell (k - 1) ω)
    (hint_lhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => |f ω - a k ω| *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ)
    (hint_rhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => alpha (k - 1) *
      (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0)) μ)
    (hgeom : ∀ k, j < k → k ≤ r →
      ∫ ω, alpha (k - 1) *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j)) :
    ∫ ω, ∑ k ∈ Finset.Ioc j r, |f ω - a k ω| *
        (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ
      ≤ 2 * C := by
  have hbase := integral_thirdTerm_sum_le μ f a ell alpha j r hosc hmono hint_lhs hint_rhs
  refine hbase.trans ?_
  let g : ℕ → ℝ := fun k => ∫ ω, alpha (k - 1) *
    (if stoppingTimeUpTo (fun l => ell l ω) alpha j r = k then (1 : ℝ) else 0) ∂μ
  have hIoc : Finset.Ioc j r = Finset.Ico (j + 1) (r + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc]
  have hsum := sum_Ico_le_two_mul_of_le_geometric
    (fun k => if k ≤ r then g k else 0) C hC (j + 1) (r - j) ?_
  · have hleft : ∑ k ∈ Finset.Ico (j + 1) (r + 1), g k =
        ∑ k ∈ Finset.Ico (j + 1) (j + 1 + (r - j)), (if k ≤ r then g k else 0) := by
      rw [show j + 1 + (r - j) = r + 1 by omega]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [if_pos (by omega)]
    rw [hleft]
    exact hsum
  · intro k hk
    by_cases hkr : k ≤ r
    · rw [if_pos hkr]
      have h := hgeom k (by omega) hkr
      simpa [g, show k - (j + 1) = k - 1 - j by omega] using h
    · rw [if_neg hkr]
      positivity

set_option maxHeartbeats 800000 in
/-- **Term 4, summed against a geometric schedule.** The term-4 counterpart of `integral_thirdTerm_sum_le_geometric`. -/
theorem integral_fourthTerm_sum_le_geometric
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a ell : ℕ → Ω → ℝ) (alpha : ℕ → ℝ) (j r : ℕ) (hjr : j ≤ r) (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ k ω, |a k ω - a (k - 1) ω| ≤ ell (k - 1) ω)
    (hint_lhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => |a k ω - a (k - 1) ω| *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ)
    (hint_rhs : ∀ k ∈ Finset.Ioc j r, Integrable (fun ω => alpha (k - 1) *
      (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0)) μ)
    (hgeom : ∀ k, j < k → k ≤ r →
      ∫ ω, alpha (k - 1) *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j)) :
    ∫ ω, ∑ k ∈ Finset.Ioc j r, |a k ω - a (k - 1) ω| *
        (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ
      ≤ 2 * C := by
  have hbase := integral_fourthTerm_sum_le μ a ell alpha j r hosc hint_lhs hint_rhs
  refine hbase.trans ?_
  let g : ℕ → ℝ := fun k => ∫ ω, alpha (k - 1) *
    (if k ≤ stoppingTimeUpTo (fun l => ell l ω) alpha j r then (1 : ℝ) else 0) ∂μ
  have hIoc : Finset.Ioc j r = Finset.Ico (j + 1) (r + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc]
  have hsum := sum_Ico_le_two_mul_of_le_geometric
    (fun k => if k ≤ r then g k else 0) C hC (j + 1) (r - j) ?_
  · have hleft : ∑ k ∈ Finset.Ico (j + 1) (r + 1), g k =
        ∑ k ∈ Finset.Ico (j + 1) (j + 1 + (r - j)), (if k ≤ r then g k else 0) := by
      rw [show j + 1 + (r - j) = r + 1 by omega]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [if_pos (by omega)]
    rw [hleft]
    exact hsum
  · intro k hk
    by_cases hkr : k ≤ r
    · rw [if_pos hkr]
      have h := hgeom k (by omega) hkr
      simpa [g, show k - (j + 1) = k - 1 - j by omega] using h
    · rw [if_neg hkr]
      positivity

end SteinGate
