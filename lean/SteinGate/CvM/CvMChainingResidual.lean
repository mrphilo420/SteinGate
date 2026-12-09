/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining residual vanishes in mean square as `K → ∞`

`CvMChainingTelescope.lean`'s main decomposition splits `cvmProcessRel l0 n j` into a
level-`0` term, a telescoping sum of chaining-level increments, and a level-`K` residual
`cvmProcessRel (cvmProj dn K j) n j`. For that decomposition to be useful for tightness,
the residual must shrink as `K → ∞`. This file proves exactly that, in mean square,
**uniformly in the sample size `n`**: `E[(cvmProcessRel (cvmProj dn K j) n j)²] ≤
dyadicScale D K ² → 0`.

**The key identity.** `cvmProcessRel l0 n j` is a normalized sum of `n` iid centered
terms, so — independently of `n` — its variance equals the *single*-sample second moment
`cvmIncrement_sq_mean` computes: `Var[cvmProcessRel l0 n j] = CvMCov j j − 2·CvMCov j l0 +
CvMCov l0 l0`. Since the mean is `0` (`cvmIncrement_mean`), this is also
`E[(cvmProcessRel l0 n j)²]`. Combined with `CvMBernsteinRadius.lean`'s
`CvMCov_diff_le_cvmDist_sq`, this gives `E[(cvmProcessRel l0 n j)²] ≤ cvmDist j l0 ²` for
*any* `n ≥ 1` — the `√n` normalization exactly cancels the `n`-iid-terms' variance growth,
so this bound does not degrade as the sample size grows. Specializing `l0 := cvmProj dn K
j` and using `cvmProj_dist_le` (`cvmDist j (cvmProj dn K j) ≤ dyadicScale D K`) gives the
result; `dyadicScale D K = D·2⁻ᴷ → 0` closes it.

**What this does NOT do.** This is convergence of a single point's residual, for a fixed
`j`; it says nothing about uniformity over `j` (needed for an actual `sup`-over-the-index-
set tightness statement) or about a.s./`Lᵖ` (`p ≠ 2`) convergence.
-/
import Mathlib
import SteinGate.CvM.CvMChainingTelescope

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## The exact variance identity, uniform in `n` -/

/-- `cvmIncrement j l` is bounded, hence in `L²(cvmP d)`. -/
theorem cvmIncrement_memLp {d : ℕ} (j l : CvMIndex d) : MemLp (cvmIncrement j l) 2 (cvmP d) := by
  apply MemLp.of_bound (C := 2) (cvmIncrement_meas j l).aestronglyMeasurable
  filter_upwards with a
  simpa [Real.norm_eq_abs] using cvmIncrement_bounded j l a

/-- **`Var[cvmIncrement j l; cvmP d] = CvMCov j j − 2·CvMCov j l + CvMCov l l`.** -/
theorem cvmIncrement_variance {d : ℕ} (j l : CvMIndex d) :
    Var[cvmIncrement j l; cvmP d] = CvMCov j j - 2 * CvMCov j l + CvMCov l l := by
  rw [variance_eq_integral (cvmIncrement_meas j l).aemeasurable, cvmIncrement_mean j l]
  simp only [sub_zero]
  exact cvmIncrement_sq_mean j l

/-- **`cvmProcessRel` has mean `0`.** -/
theorem cvmProcessRel_mean {d : ℕ} (l0 j : CvMIndex d) (n : ℕ) :
    (cvmSampleMeasure d n)[cvmProcessRel l0 n j] = 0 := by
  unfold cvmProcessRel
  rw [integral_const_mul]
  have hterm : ∀ i : Fin n,
      (cvmSampleMeasure d n)[fun ω : Fin n → (Fin d → ℝ) => cvmIncrement j l0 (ω i)]
        = (cvmP d)[cvmIncrement j l0] := by
    intro i
    have hmp : MeasurePreserving (fun ω : Fin n → (Fin d → ℝ) => ω i)
        (cvmSampleMeasure d n) (cvmP d) := by
      unfold cvmSampleMeasure
      exact MeasureTheory.measurePreserving_eval _ i
    have heq := integral_map (μ := cvmSampleMeasure d n) hmp.measurable.aemeasurable
      (cvmIncrement_meas j l0).aestronglyMeasurable
    rw [hmp.map_eq] at heq
    exact heq.symm
  have hsum : (cvmSampleMeasure d n)[fun ω : Fin n → (Fin d → ℝ) => ∑ i, cvmIncrement j l0 (ω i)]
      = ∑ i : Fin n, (cvmSampleMeasure d n)[fun ω : Fin n → (Fin d → ℝ) => cvmIncrement j l0 (ω i)] := by
    apply integral_finsetSum
    intro i _
    refine Integrable.of_bound
      ((cvmIncrement_meas j l0).comp (measurable_pi_apply i)).aestronglyMeasurable 2 ?_
    exact Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using cvmIncrement_bounded j l0 (ω i)
  rw [hsum, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, cvmIncrement_mean j l0, mul_zero, mul_zero]

/-- **`E[(cvmProcessRel l0 n j)²]` equals the single-sample second moment, independently
of `n ≥ 1`.** The normalization `n⁻¹ᐟ²` exactly cancels the variance growth of the
`n`-fold iid sum. -/
theorem cvmProcessRel_sq_mean {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n) :
    (cvmSampleMeasure d n)[fun ω => (cvmProcessRel l0 n j ω) ^ 2] =
      CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0 := by
  have hmean : (cvmSampleMeasure d n)[cvmProcessRel l0 n j] = 0 := cvmProcessRel_mean l0 j n
  have hVarEq : Var[cvmProcessRel l0 n j; cvmSampleMeasure d n]
      = (cvmSampleMeasure d n)[fun ω => (cvmProcessRel l0 n j ω) ^ 2] := by
    rw [variance_eq_integral (cvmProcessRel_meas l0 n j).aemeasurable, hmean]
    simp
  rw [← hVarEq]
  set S : (Fin n → (Fin d → ℝ)) → ℝ := fun ω => ∑ i, cvmIncrement j l0 (ω i) with hSdef
  have hSeq : S = ∑ i : Fin n, (fun ω : Fin n → (Fin d → ℝ) => cvmIncrement j l0 (ω i)) := by
    funext ω
    simp [hSdef, Finset.sum_apply]
  have hVarS : Var[S; cvmSampleMeasure d n] = (n : ℝ) * (CvMCov j j - 2 * CvMCov j l0 + CvMCov l0 l0) := by
    rw [hSeq]
    have := variance_sum_pi (μ := fun _ : Fin n => cvmP d) (X := fun _ : Fin n => cvmIncrement j l0)
      (fun _ => cvmIncrement_memLp j l0)
    rw [show cvmSampleMeasure d n = Measure.pi (fun _ : Fin n => cvmP d) from rfl, this,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cvmIncrement_variance j l0]
  have hVarProcessRel : Var[cvmProcessRel l0 n j; cvmSampleMeasure d n]
      = ((n : ℝ)⁻¹.sqrt) ^ 2 * Var[S; cvmSampleMeasure d n] := by
    have hfe : (fun ω : Fin n → (Fin d → ℝ) => cvmProcessRel l0 n j ω)
        = (fun ω : Fin n → (Fin d → ℝ) => (n : ℝ)⁻¹.sqrt * S ω) := by
      funext ω; unfold cvmProcessRel; rw [hSdef]
    rw [show cvmProcessRel l0 n j = fun ω => (n:ℝ)⁻¹.sqrt * S ω from hfe]
    exact variance_const_mul _ _ _
  rw [hVarProcessRel, hVarS, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-! ## The uniform-in-`n` residual bound and its convergence -/

/-- **The `L²` residual bound, uniform in `n`.** For any `n ≥ 1`, `l0`, `j`,
`E[(cvmProcessRel l0 n j)²] ≤ cvmDist j l0 ²`. -/
theorem cvmProcessRel_sq_mean_le {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n) :
    (cvmSampleMeasure d n)[fun ω => (cvmProcessRel l0 n j ω) ^ 2] ≤ cvmDist j l0 ^ 2 := by
  rw [cvmProcessRel_sq_mean l0 j hn]
  exact CvMCov_diff_le_cvmDist_sq j l0

/-- **The `K`-level chaining residual's `L²` bound, uniform in `n`.** -/
theorem cvmProcessRel_residual_sq_mean_le {d : ℕ} {D : ℝ}
    (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D) (j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    (K : ℕ) :
    (cvmSampleMeasure d n)[fun ω => (cvmProcessRel (cvmProj dn K j) n j ω) ^ 2]
      ≤ dyadicScale D K ^ 2 := by
  refine (cvmProcessRel_sq_mean_le (cvmProj dn K j) j hn).trans ?_
  gcongr
  · exact cvmDist_nonneg j (cvmProj dn K j)
  · exact cvmProj_dist_le dn K j

/-- **The chaining residual vanishes in mean square as `K → ∞`, uniformly in `n`.** -/
theorem cvmProcessRel_residual_tendsto {d : ℕ} {D : ℝ}
    (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D) (j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun K => (cvmSampleMeasure d n)[fun ω => (cvmProcessRel (cvmProj dn K j) n j ω) ^ 2])
      atTop (nhds 0) := by
  have hbase : Tendsto (fun K : ℕ => dyadicScale D K) atTop (nhds 0) := by
    have h2 : Tendsto (fun K : ℕ => ((2:ℝ)⁻¹) ^ K) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun K : ℕ => dyadicScale D K) = fun K => D * ((2:ℝ)⁻¹) ^ K := by
      funext K
      unfold dyadicScale
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [heq]
    simpa using h2.const_mul D
  have hDscale : Tendsto (fun K => dyadicScale D K ^ 2) atTop (nhds 0) := by
    have := hbase.pow 2
    simpa using this
  refine squeeze_zero (fun K => integral_nonneg (fun _ => sq_nonneg _))
    (fun K => cvmProcessRel_residual_sq_mean_le dn j hn K) hDscale

end SteinGate
