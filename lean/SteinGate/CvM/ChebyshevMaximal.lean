/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A second-moment (Chebyshev/Boole) maximal inequality over a finite index set

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s 2026-07-18 update records that every route to
Gap B's tightness touching cgf/MGF machinery (the SLT `IsSubGaussianProcess` route, and this
project's own local-cgf route via `BennettLocalCgf.lean`/`BernsteinMaximal.lean`'s
`expected_max_bernstein`) is confirmed dead under this project's polynomial-mixing
hypothesis: both need a range bound that either fails to exist globally (SLT) or grows with
the window size in a way that cancels the benefit under block combination (this project's
own `normalizedWindowSum_local_cgf_bound`). The one genuinely untried route is a classical
Billingsley/Kolmogorov–Chentsov-style **moment-condition** tightness criterion, using
*only* second moments (Chebyshev's inequality) and a deterministic union bound (Boole's
inequality) — no exponential moments anywhere, matching how variances (not cgfs) already
add correctly under this project's covariance-summation machinery
(`GapAWindowSumVariance.lean`).

This file supplies the first, purely elementary building block that route needs: a maximal
inequality bounding the probability that *some* member of a finite indexed family of random
variables exceeds a threshold, in terms of the *sum* of their second moments — the
Chebyshev/Boole analogue of `BernsteinMaximal.lean`'s `expected_max_bernstein` (which plays
the same "maximal inequality over a finite net" role for the now-dead cgf-based route). No
mixing-specific content at all: this is generic probability, reusable for any process, the
same way `sum_min_alpha_deltaF_le` (`GapAWindowSumVariance.lean`) is a generic
combinatorial/real-analysis core reused across probability-specific wirings.

**Derivation.** `{ω | ∃ i ∈ s, r ≤ |Y i ω|} = ⋃ i ∈ s, {ω | r ≤ |Y i ω|}`, so
`MeasureTheory.measureReal_biUnion_finset_le` (Boole's inequality, finite case) gives
`μ.real (⋃ i ∈ s, ...) ≤ ∑ i ∈ s, μ.real {ω | r ≤ |Y i ω|}`; each summand is bounded via
Markov's inequality (`mul_meas_ge_le_integral_of_nonneg`, this project's own
`RemainderNegligibility.lean` already uses the same lemma) applied to `(Y i)² ≥ 0` at
threshold `r²` (using `r ≤ |Y i ω| ↔ r² ≤ (Y i ω)²` for `r > 0`), giving
`μ.real{r ≤ |Y i|} ≤ (∫ (Y i)²)/r²` — no centering of `Y i` needed (unlike a genuine
"variance" bound, this uses the raw second moment `∫(Y i)²`, which is what this project's
variance bounds — e.g. `normalizedWindowSum_variance_le` — already control for the
*centered* increments this route will apply it to; `∫(Y i)² = Var(Y i)` there since
`E[Y i] = 0`).

## What this still does not do

This is the elementary maximal-inequality primitive only, analogous to
`BernsteinMaximal.lean`'s role for the (now dead) cgf-based route. Not done here: (1)
instantiating `Y` to the actual dyadic-net increments of `D_n` (or its linearized/normalized
piece `T_s := normalizedWindowSumDiff`) at a fixed resolution, feeding
`normalizedWindowSum_variance_le`'s bound in as the second-moment input; (2) assembling
finitely many resolutions into a genuine chaining/tightness argument via the deterministic
net-projection scaffolding (`external/lean-stat-learning-theory/SLT/Chaining.lean`'s
`DyadicNets`/`transitiveProj`, confirmed metric/combinatorial-only and not
sub-Gaussian-specific in the 2026-07-18 audit) — both remain substantial, not-yet-attempted
work.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Second-moment (Chebyshev/Boole) maximal inequality.** *For a finite indexed family
`Y : ι → Ω → ℝ` over `s : Finset ι`, and any `r > 0`,*
$$\mu\Bigl(\bigl\{\omega : \exists i \in s,\ r \le |Y_i(\omega)|\bigr\}\Bigr)
  \le \frac{\sum_{i \in s} \int (Y_i)^2\,d\mu}{r^2}.$$
No mixing content, no centering hypothesis on `Y` — a purely generic Boole + Markov
combination, the Chebyshev-based analogue of `BernsteinMaximal.lean`'s
`expected_max_bernstein` for the cgf-based route this project's Gap B abandoned. -/
theorem measureReal_exists_ge_le_sum_secondMoment_div_sq
    {ι : Type*} {Y : ι → Ω → ℝ} {s : Finset ι} {r : ℝ} (hr : 0 < r)
    (hY_sqint : ∀ i ∈ s, Integrable (fun ω => (Y i ω) ^ 2) μ) :
    μ.real {ω | ∃ i ∈ s, r ≤ |Y i ω|}
      ≤ (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ) / r ^ 2 := by
  have hset_eq : {ω | ∃ i ∈ s, r ≤ |Y i ω|} = ⋃ i ∈ s, {ω | r ≤ |Y i ω|} := by
    ext ω; simp
  rw [hset_eq]
  calc μ.real (⋃ i ∈ s, {ω | r ≤ |Y i ω|})
      ≤ ∑ i ∈ s, μ.real {ω | r ≤ |Y i ω|} := measureReal_biUnion_finset_le s _
    _ ≤ ∑ i ∈ s, (∫ ω, (Y i ω) ^ 2 ∂μ) / r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hnonneg : 0 ≤ᵐ[μ] (fun ω => (Y i ω) ^ 2) := Filter.Eventually.of_forall
          (fun ω => sq_nonneg _)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg (hY_sqint i hi) (r ^ 2)
        have hset_sq : {ω | r ≤ |Y i ω|} = {ω | r ^ 2 ≤ (Y i ω) ^ 2} := by
          ext ω
          simp only [mem_ofPred_eq]
          constructor
          · intro h
            rw [← sq_abs (Y i ω)]
            exact pow_le_pow_left₀ hr.le h 2
          · intro h
            by_contra hcon
            push Not at hcon
            have : (Y i ω) ^ 2 < r ^ 2 := by
              rw [← sq_abs (Y i ω)]
              exact pow_lt_pow_left₀ hcon (abs_nonneg _) (by norm_num)
            linarith
        rw [hset_sq, le_div_iff₀ (by positivity : (0:ℝ) < r ^ 2)]
        linarith [hmarkov]
    _ = (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ) / r ^ 2 := by rw [Finset.sum_div]

end SteinGate
