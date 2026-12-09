/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Bernstein maximal bound, restated in terms of `cvmDist` radius

`CvMIndexMetric.lean`'s closing scope note flags an unfinished reconciliation: "this file
[does not] connect `cvmDist` back to `CvMBernsteinIncrement.lean`'s `CvMCov`-based variance
bookkeeping ... since `cvmDistSq`'s uncentered second moment and `cvmIncrement_sq_mean`'s
centered variance differ by `(cornerCdf j.pt − cornerCdf l.pt)²`". This file supplies that
reconciliation — as an *inequality*, not an equality (the two really do differ, so no exact
identity holds; but the variance is always at most the raw second moment, which is all a
chaining bound needs) — and uses it to restate `CvMBernsteinIncrement.lean`'s
`cvmProcessRel_max_bernstein` in purely geometric terms: given a finite set of indices all
within `cvmDist`-radius `r` of a base point, the expected maximum of the (finite-`n`,
normalized) empirical-process differences is at most `2r·√(log|S|) + 4·log|S|`.

**Why this matters for chaining.** `CvMIndexDyadicNets.lean` supplies, for any `ε > 0`, a
finite `ε`-net of `CvMIndex d` under `cvmDist` (component (b) of the tightness gap); a
multi-level chaining assembly (component (c), still open) needs to apply a per-level
maximal-inequality bound to sets of points known to lie within a *given metric radius* of
each other — exactly the `dyadicScale D k` radii the `DyadicNets` structure produces. This
file is the bridge that lets such a per-level bound be stated purely in terms of that
radius, without re-deriving the exact `CvMCov`-sup value at every level. The multi-level
telescoping sum itself (assembling per-level bounds like this one across
`nonempty_dyadicNets_cvmIndex`'s net hierarchy into a single finite-K, then asymptotic,
bound) is not attempted here — this file supplies one reusable building block, not the
full assembly.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMIndexDyadicNets

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

/-! ## The reconciliation: centered variance is at most the raw `cvmDistSq` second moment -/

/-- **`CvMCov`'s "variance of the difference" quantity is bounded by `cvmDistSq`.**
`CvMCov j j − 2·CvMCov j l + CvMCov l l = Var(cvmInd j − cvmInd l)` (`cvmIncrement_sq_mean`'s
proof chain), while `cvmDistSq j l = E[(cvmInd j − cvmInd l)²]` is the same difference's raw,
uncentered second moment — always an upper bound for the variance
(`ProbabilityTheory.variance_le_expectation_sq`), with equality only when
`E[cvmInd j − cvmInd l] = 0`. -/
theorem CvMCov_diff_le_cvmDistSq {d : ℕ} (j l : CvMIndex d) :
    CvMCov j j - 2 * CvMCov j l + CvMCov l l ≤ cvmDistSq j l := by
  have hvar : Var[cvmInd j - cvmInd l; cvmP d] = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
    rw [variance_sub (cvmInd_memLp j) (cvmInd_memLp l), cvmInd_cov j l]
    have hVarjj : Var[cvmInd j; cvmP d] = CvMCov j j := by
      rw [← covariance_self (cvmInd_meas j).aemeasurable]; exact cvmInd_cov j j
    have hVarll : Var[cvmInd l; cvmP d] = CvMCov l l := by
      rw [← covariance_self (cvmInd_meas l).aemeasurable]; exact cvmInd_cov l l
    rw [hVarjj, hVarll]
  have hle : Var[cvmInd j - cvmInd l; cvmP d] ≤ (cvmP d)[(cvmInd j - cvmInd l) ^ 2] :=
    variance_le_expectation_sq
      (((cvmInd_meas j).sub (cvmInd_meas l)).aestronglyMeasurable)
  rw [hvar] at hle
  refine hle.trans_eq ?_
  unfold cvmDistSq
  rfl

/-- **The same fact, at the level of `cvmDist` itself**: `CvMCov j j − 2·CvMCov j l +
CvMCov l l ≤ cvmDist j l ^ 2`. -/
theorem CvMCov_diff_le_cvmDist_sq {d : ℕ} (j l : CvMIndex d) :
    CvMCov j j - 2 * CvMCov j l + CvMCov l l ≤ cvmDist j l ^ 2 := by
  rw [show cvmDist j l ^ 2 = cvmDistSq j l from Real.sq_sqrt (cvmDistSq_nonneg j l)]
  exact CvMCov_diff_le_cvmDistSq j l

/-! ## The maximal bound, restated in terms of `cvmDist` radius -/

/-- **`cvmProcessRel_max_bernstein`, restated purely in terms of the `cvmDist` radius of
`S` around `l0`.** If every index in a finite set `S` (with `|S| ≥ 2`) is within
`cvmDist`-distance `r` of a base point `l0`, the expected maximum of the (finite-`n`,
normalized) empirical-process differences over `S` is at most `2r·√(log|S|) + 4·log|S|`.
The genericity hypothesis `hv_pos` (the exact `CvMCov`-sup is positive) is inherited
unchanged from `cvmProcessRel_max_bernstein`, and `r > 0` alone does not imply it: `hv_pos`
is **false as stated** (`CvMBernsteinNondegeneracy.lean`'s `hv_pos_false`: two constant
indicators at `pt = 0` give `S.card = 2` and zero centred variance). The corrected
sufficient condition is `hv_pos_of_exists_variance_pos`. -/
theorem cvmProcessRel_max_bernstein_radius {d : ℕ} (l0 : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (CvMIndex d)} (hS : S.Nonempty) (hS_card : 2 ≤ S.card)
    (hv_pos : 0 < S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0))
    {r : ℝ} (hr : ∀ j ∈ S, cvmDist j l0 ≤ r) :
    ∫ ω, S.sup' hS (fun j => cvmProcessRel l0 n j ω) ∂(cvmSampleMeasure d n) ≤
      2 * r * Real.sqrt (Real.log S.card) + 4 * Real.log S.card := by
  set vmax : ℝ := S.sup' hS (fun j => CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) with hvmax_def
  have hex := hS
  obtain ⟨j0, hj0S⟩ := hex
  have hr_nonneg : 0 ≤ r := (cvmDist_nonneg j0 l0).trans (hr j0 hj0S)
  have hvmax_le : vmax ≤ r ^ 2 := by
    rw [hvmax_def]
    apply Finset.sup'_le
    intro j hj
    exact (CvMCov_diff_le_cvmDist_sq j l0).trans (by nlinarith [hr j hj, cvmDist_nonneg j l0])
  have hlog_nonneg : (0:ℝ) ≤ Real.log S.card :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (by omega : 1 < S.card))
  have hbase := cvmProcessRel_max_bernstein l0 hn hS hS_card hv_pos
  refine hbase.trans ?_
  have hsqrt_mono : Real.sqrt (vmax * Real.log S.card) ≤ Real.sqrt (r ^ 2 * Real.log S.card) :=
    Real.sqrt_le_sqrt (by nlinarith [hlog_nonneg])
  have hrw : Real.sqrt (r ^ 2 * Real.log S.card) = r * Real.sqrt (Real.log S.card) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg]
  linarith [hsqrt_mono, hrw ▸ hsqrt_mono]

end SteinGate
