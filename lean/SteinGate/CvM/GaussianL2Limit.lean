/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# A reusable scalar lemma: an `L¹`-limit of centered Gaussians with convergent variance is Gaussian

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
Gaussian-KL-coordinates step (item 6). This file supplies the generic probabilistic
closure fact flagged as missing in `CvMLimitHatKLCoord.lean`'s header: "an a.e./`L¹` limit
of real Gaussian random variables, whose variances converge, is itself Gaussian." It will
be applied direction-by-direction to the finite-`K` KL-coordinate approximants
(`CvMKLCoordCovariance.lean`) to get joint Gaussianity of the limit coordinates via the
Cramér–Wold device (`lean/SteinGate/LatticeCLT/CramerWold.lean`).

## Route

Reuses the elementary characteristic-function perturbation bound already proved in
`SteinGate.RomanoWolf` (`lean/SteinGate/MassartDudley/RomanoWolf.lean`) —
`norm_charFun_map_sub_le : ‖φ_S(t) − φ_T(t)‖ ≤ |t|·E|S − T|` — rather than re-deriving it.
The rest is the same 3-line char-fn argument `tendsto_gaussian_of_truncation_scheme` uses,
but *without* that theorem's degenerate double-index (`τ, n`) bookkeeping and *without* its
hard-coded target variance `1`, since here there is only a single approximating sequence
and the target variance is the general limit `σ'` of the eigen-KL-coordinate variances:

* fix `t`; `charFun (μ.map (X n)) t → charFun (μ.map Y) t` by the perturbation bound
  applied to the `L¹` hypothesis `∫|Y − X n| → 0`;
* `charFun (μ.map (X n)) t = charFun (gaussianReal 0 (σ n)) t → charFun (gaussianReal 0
  σ') t`, by continuity of the Gaussian characteristic function in its variance
  (`charFun_gaussianReal`);
* uniqueness of limits gives `charFun (μ.map Y) t = charFun (gaussianReal 0 σ') t` for
  every `t`, hence `μ.map Y = gaussianReal 0 σ'` by `Measure.ext_of_charFun`.

## What this closes

* **`gaussianReal_of_tendsto_L1`** — the headline lemma: given a sequence `X : ℕ → Ω → ℝ`
  of real random variables with `μ.map (X n) = gaussianReal 0 (σ n)`, a target `Y : Ω → ℝ`
  with `∫ |Y − X n| ∂μ → 0`, and `σ n → σ'`, conclude `μ.map Y = gaussianReal 0 σ'`.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.MassartDudley.RomanoWolf

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **A scalar `L¹`-limit of centered Gaussians, with convergent variance, is Gaussian.**
Given `X n ~ gaussianReal 0 (σ n)` for every `n`, a target `Y` with `E|Y − X n| → 0`, and
`σ n → σ'`, the law of `Y` is `gaussianReal 0 σ'`. -/
theorem gaussianReal_of_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hXm : ∀ n, AEMeasurable (X n) μ) (hYm : AEMeasurable Y μ)
    (hint : ∀ n, Integrable (fun ω => Y ω - X n ω) μ)
    (σ : ℕ → NNReal) (σ' : NNReal) (hσ : Tendsto σ atTop (𝓝 σ'))
    (hXlaw : ∀ n, μ.map (X n) = gaussianReal 0 (σ n))
    (hL1 : Tendsto (fun n => ∫ ω, |Y ω - X n ω| ∂μ) atTop (𝓝 0)) :
    μ.map Y = gaussianReal 0 σ' := by
  have hYprob : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hYm
  have hchar : ∀ t : ℝ, charFun (μ.map Y) t = charFun (gaussianReal 0 σ') t := by
    intro t
    have hpert : Tendsto (fun n => charFun (μ.map (X n)) t) atTop (𝓝 (charFun (μ.map Y) t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hL1' := Metric.tendsto_atTop.mp hL1 (ε / (|t| + 1))
        (by positivity)
      obtain ⟨N, hN⟩ := hL1'
      refine ⟨N, fun n hn => ?_⟩
      have hb := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun ω => abs_nonneg _))] at hb
      have hintdiff : Integrable (fun ω => X n ω - Y ω) μ := by
        have heq : (fun ω => -(Y ω - X n ω)) = (fun ω => X n ω - Y ω) := by
          funext ω; ring
        rw [← heq]
        exact (hint n).neg
      have hintcongr : ∫ ω, |X n ω - Y ω| ∂μ = ∫ ω, |Y ω - X n ω| ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        show |X n ω - Y ω| = |Y ω - X n ω|
        rw [abs_sub_comm]
      have hpb : dist (charFun (μ.map (X n)) t) (charFun (μ.map Y) t) ≤
          |t| * ∫ ω, |Y ω - X n ω| ∂μ := by
        rw [dist_eq_norm, ← hintcongr]
        exact norm_charFun_map_sub_le μ (hXm n) hYm hintdiff t
      have hlt : |t| * ∫ ω, |Y ω - X n ω| ∂μ < ε := by
        have hpos : (0:ℝ) < |t| + 1 := by positivity
        have hstep1 : |t| * ∫ ω, |Y ω - X n ω| ∂μ ≤ (|t| + 1) * ∫ ω, |Y ω - X n ω| ∂μ :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t])
            (integral_nonneg (fun ω => abs_nonneg _))
        have hstep2 : (|t| + 1) * ∫ ω, |Y ω - X n ω| ∂μ < (|t| + 1) * (ε / (|t| + 1)) :=
          mul_lt_mul_of_pos_left hb hpos
        have hcancel : (|t| + 1) * (ε / (|t| + 1)) = ε := by field_simp
        calc |t| * ∫ ω, |Y ω - X n ω| ∂μ
            ≤ (|t| + 1) * ∫ ω, |Y ω - X n ω| ∂μ := hstep1
          _ < (|t| + 1) * (ε / (|t| + 1)) := hstep2
          _ = ε := hcancel
      exact hpb.trans_lt hlt
    have hG : Tendsto (fun n => charFun (μ.map (X n)) t) atTop
        (𝓝 (charFun (gaussianReal 0 σ') t)) := by
      simp_rw [hXlaw, charFun_gaussianReal]
      refine (Complex.continuous_exp.tendsto _).comp ?_
      refine Tendsto.sub tendsto_const_nhds (Tendsto.div_const ?_ _)
      refine Tendsto.mul_const _ ?_
      have hcoe : Continuous fun v : NNReal => ((v : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp NNReal.continuous_coe
      exact (hcoe.tendsto σ').comp hσ
    exact tendsto_nhds_unique hpert hG
  exact Measure.ext_of_charFun (funext hchar)

end SteinGate
