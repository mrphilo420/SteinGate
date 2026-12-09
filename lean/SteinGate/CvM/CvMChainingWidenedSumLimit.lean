/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The widened chaining sum converges to a finite limit at chaining depth `K(n)`

`CvMChainingFiniteSumVanishes.lean` closed the *linear*-term half of the widened per-level
chaining sum (`CvMChainingPerLevelBound.lean::cvmChainingLevelBound_ownCard_widened`),
summed to the coupled chaining depth `K(n) := chainingDepth n`: `4·(√n)⁻¹·∑_{k<K(n)} log
netCard(k+1) → 0`. `CvMChainingSqrtTermSummable.lean` closed the other half: the *sqrt*
term `∑_k 2·dyadicScale(D,k)·√(log netCard(k+1))` is `Summable`, so its partial sums to
depth `K(n) → ∞` converge to the (finite) full series total.

This file combines the two into the analytic capstone the `K(n)`-coupling plan was built
for: **the full widened per-level chaining bound, summed to depth `K(n)`, converges** —
```
  ∑_{k<K(n)} [2·dyadicScale(D,k)·√(log netCard(k+1)) + 4·(√n)⁻¹·log netCard(k+1)]
    ⟶  ∑'_k 2·dyadicScale(D,k)·√(log netCard(k+1))   as n → ∞.
```
The linear (log-cardinality) half washes out entirely as `n → ∞`; only the geometric
sqrt-series survives, converging to a fixed finite constant `S`. This certifies that the
widened chaining bound is *asymptotically finite* — bounded uniformly in `n` for large
`n` (`cvmChainingWidenedSum_eventually_bounded`), the analytic core of the "uniform-in-`n`
expected-sup" ingredient tightness needs.

**Honest scope — what this does NOT do.** This is a statement about the explicit *upper
bound* sequence, not about the process itself. It does not sum the per-level
`cvmChainingLevelBound_ownCard_widened` *inequalities* into a single process-level bound
(that needs the per-level positivity/cardinality hypotheses threaded through every level,
and relates `∑_k E[sup_u link_k]` — a sum of per-level sups — rather than the expected sup
of a single telescoping chain), and it is not itself a tightness or weak-convergence
theorem. The remaining Obligation #11 gaps (uniform-in-`j` residual-sup → 0, continuum
lifting, Prokhorov + Arzelà–Ascoli assembly) are unchanged; see `OPEN_OBLIGATIONS.md`.
-/
import Mathlib
import SteinGate.CvM.CvMChainingFiniteSumVanishes
import SteinGate.CvM.CvMChainingSqrtTermSummable

namespace SteinGate

open Filter Topology

/-- **The widened chaining sum converges to the finite sqrt-series total at depth `K(n)`.**
Combines `cvmChainingSqrtTerm_summable` (partial sqrt-sums to depth `K(n) → ∞` converge to
the series total `S := ∑'_k 2·dyadicScale(D,k)·√(log netCard(k+1))`) with
`cvmChainingFiniteSum_linear_term_tendsto_zero` (the `4·(√n)⁻¹`-scaled log half → `0`). -/
theorem cvmChainingWidenedSum_tendsto {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (chainingDepth n),
          (2 * dyadicScale D k
              * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))
            + 4 * (n : ℝ).sqrt⁻¹
              * Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)))
      atTop (𝓝 (∑' k : ℕ, 2 * dyadicScale D k
          * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)))) := by
  set f : ℕ → ℝ := fun k => 2 * dyadicScale D k
      * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)) with hf
  -- The sqrt term: partial sums to depth `K(n)` converge to the series total `∑' f`.
  have hsummable : Summable f := cvmChainingSqrtTerm_summable hd hD
  have hpartial : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (chainingDepth n), f k)
      atTop (𝓝 (∑' k, f k)) :=
    hsummable.hasSum.tendsto_sum_nat.comp chainingDepth_tendsto_atTop
  -- The linear term → 0.
  have hlin := cvmChainingFiniteSum_linear_term_tendsto_zero hd hD
  -- Split each summand and pull the `4·(√n)⁻¹` constant out of the log sum.
  have hdecomp : ∀ n : ℕ,
      ∑ k ∈ Finset.range (chainingDepth n),
        (f k + 4 * (n : ℝ).sqrt⁻¹
          * Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))
      = (∑ k ∈ Finset.range (chainingDepth n), f k)
        + 4 * (n : ℝ).sqrt⁻¹
          * ∑ k ∈ Finset.range (chainingDepth n),
              Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ) := by
    intro n
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hcombined := hpartial.add hlin
  rw [add_zero] at hcombined
  exact Tendsto.congr (fun n => (hdecomp n).symm) hcombined

/-- **The widened chaining sum is eventually bounded.** An immediate corollary: since the
sum converges (`cvmChainingWidenedSum_tendsto`), it is `≤ S + 1` for all large `n`, where
`S` is the finite sqrt-series total — the "uniform-in-`n`" boundedness statement in the
`K(n)`-coupled regime. -/
theorem cvmChainingWidenedSum_eventually_bounded {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.range (chainingDepth n),
        (2 * dyadicScale D k
            * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))
          + 4 * (n : ℝ).sqrt⁻¹
            * Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))
      ≤ (∑' k : ℕ, 2 * dyadicScale D k
          * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ))) + 1 := by
  set S : ℝ := ∑' k : ℕ, 2 * dyadicScale D k
      * Real.sqrt (Real.log (((cvmExplicitDyadicNets hD d).nets (k + 1)).card : ℝ)) with hS
  have hlt : Tendsto _ atTop (𝓝 S) := cvmChainingWidenedSum_tendsto hd hD
  have hlt' := hlt.eventually (eventually_lt_nhds (show S < S + 1 by linarith))
  filter_upwards [hlt'] with n hn
  exact hn.le

end SteinGate
