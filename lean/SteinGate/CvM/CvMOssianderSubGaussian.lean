/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cvmProcessRel` is `empiricalProcess`, and hence sub-Gaussian via crude Hoeffding

`lean/SteinGate/GineNickl/OssianderMultiLevelInstance.lean` proves a genuine, `K`-independent
chaining tightness bound (Ossiander 1987 Theorem 3.3) for a 1-D empirical CDF process, via a
technique this project's earlier attempts at continuum-lifting for the CvM process missed: the
*crude*, range-based (unrestricted-`t`) Hoeffding sub-Gaussian bound, compensating for growing
net cardinality with **growing per-level thresholds** `η_k = a·√(k+1)` rather than a fixed `ε`.
That construction needs only that indicator-type differences are bounded *regardless of
distance* — exactly what `CvMBernsteinIncrement.lean::cvmIncrement_bounded` already gives for
`cvmIncrement`. This file establishes the bridge: `cvmProcessRel` is literally an instance of
`SteinGate.GineNickl`'s `empiricalProcess`, so `hasSubgaussianMGF_empiricalProcess`
(`GineNicklEmpiricalProcessSubGaussian.lean`) applies directly, giving a genuine
(mathlib-standard, unrestricted-`t`) `HasSubgaussianMGF` instance for `cvmProcessRel` — the
missing ingredient `OPEN_OBLIGATIONS.md`'s continuum-lifting obstruction was blocked on.

**Why this doesn't contradict the earlier "dudley is inapplicable" finding.** That finding (a
concrete MGF counterexample) ruled out a *sharp*, true-variance-scaled sub-Gaussian bound for
`cvmIncrement` — correctly, that bound is false. This file uses the *crude* range-based bound
instead (valid unconditionally, by Hoeffding's lemma, for any bounded centered random variable)
— a strictly weaker, looser bound, but one that doesn't need the true variance to shrink. The
earlier "naive per-level Bennett chaining diverges" finding was for a *different* construction
(bounding an expectation-style quantity with a *fixed* threshold per level); Ossiander's actual
technique bounds a *tail probability* with a *growing* threshold, which is a different (and
here, working) bookkeeping.
-/
import Mathlib
import SteinGate.CvM.CvMChainingResidual
import SteinGate.GineNickl.GineNicklEmpiricalProcessSubGaussian

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The CvM sample is a genuine i.i.d. sample from `cvmP d`**, in `SteinGate.GineNickl`'s
`IsIIDSample` sense — the bridge needed to invoke `hasSubgaussianMGF_empiricalProcess`. -/
theorem cvmSampleMeasure_isIIDSample {d n : ℕ} :
    SteinGate.IsIIDSample (cvmSampleMeasure d n) n
      (fun i (ω : Fin n → (Fin d → ℝ)) => ω i) (cvmP d) where
  measurable := fun i => measurable_pi_apply i
  identDistrib := fun i => by
    have hmp : MeasurePreserving (fun ω : Fin n → (Fin d → ℝ) => ω i)
        (cvmSampleMeasure d n) (cvmP d) := by
      unfold cvmSampleMeasure
      exact MeasureTheory.measurePreserving_eval _ i
    exact hmp.map_eq
  indep := by
    unfold cvmSampleMeasure
    exact iIndepFun_pi (μ := fun _ : Fin n => cvmP d)
      (X := fun i (ω : Fin d → ℝ) => ω) (fun _ => measurable_id.aemeasurable)

/-- **`cvmProcessRel` is literally `empiricalProcess`** applied to `cvmIncrement j l0` — the
identity that lets `SteinGate.GineNickl`'s general `empiricalProcess` infrastructure apply
directly to the CvM process. -/
theorem cvmProcessRel_eq_empiricalProcess {d : ℕ} (l0 j : CvMIndex d) (n : ℕ) :
    cvmProcessRel l0 n j = SteinGate.empiricalProcess n
      (fun i (ω : Fin n → (Fin d → ℝ)) => ω i) (cvmP d) (cvmIncrement j l0) := by
  funext ω
  unfold cvmProcessRel SteinGate.empiricalProcess
  rw [cvmIncrement_mean j l0, sub_zero, one_div]
  have hkey : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = ((n : ℝ)⁻¹).sqrt := by
    rw [Real.sqrt_inv]
    rcases eq_or_ne (n : ℝ) 0 with h0 | h0
    · simp [h0]
    · have hsq : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      rw [show (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ from by
        rw [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ))]]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  rw [← hkey]
  ring

/-- **`cvmProcessRel` is sub-Gaussian, via crude Hoeffding on the bounded `cvmIncrement`.**
Sub-Gaussian parameter `4` (from `|cvmIncrement| ≤ 2`, so `‖2-(-2)‖₊/2 = 2`, squared `4`),
uniform in `n`, `l0`, and `j` — no distance-scaling, unlike the earlier (correctly-ruled-out)
sharp bound attempt. This is a genuine, mathlib-standard `HasSubgaussianMGF` instance, valid for
*all* `t ∈ ℝ` (unrestricted), unlike `cvmIncrement_local_cgf_bound`'s `|t| ≤ 1/2`-restricted
bound. -/
theorem hasSubgaussianMGF_cvmProcessRel {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (hn : 0 < n) :
    HasSubgaussianMGF (cvmProcessRel l0 n j) (4 : ℝ≥0) (cvmSampleMeasure d n) := by
  rw [cvmProcessRel_eq_empiricalProcess]
  have hbase := hasSubgaussianMGF_empiricalProcess hn cvmSampleMeasure_isIIDSample
    (cvmIncrement_meas j l0) (a := -2) (b := 2)
    (fun a => abs_le.mp (cvmIncrement_bounded j l0 a))
  have hcoef : ((‖(2:ℝ) - (-2)‖₊ / 2 : ℝ≥0)) ^ 2 = (4 : ℝ≥0) := by
    apply NNReal.coe_injective
    have hval : ((2:ℝ) - (-2)) = 4 := by norm_num
    rw [hval]; push_cast; norm_num
  rwa [hcoef] at hbase

end SteinGate
