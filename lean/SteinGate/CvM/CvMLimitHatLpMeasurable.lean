/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# `cvmLimitHatLp` is `AEStronglyMeasurable` — the `K → ∞` limit transfer

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
Hilbert-valued-measurability step (item 5 of the recommended-implementation-order table,
`GeneralDCvMLedgerPlan.tex`). This file finishes the "hybrid route" started in
`CvMLimitApproxLp.lean`: transfer the `AEStronglyMeasurable`-ness of the finite-`K`
approximants `cvmLimitApproxLp K` across the `K → ∞` limit to `cvmLimitHatLp`
(`CvMLimitHatLp.lean`) itself, via `aestronglyMeasurable_of_tendsto_ae`.

## Route

`aestronglyMeasurable_of_tendsto_ae` needs `cvmLimitApproxLp K → cvmLimitHatLp` a.e. `G`,
in the `Lp ℝ 2 μ` norm topology. Since `μ` is a probability measure, an a.e.-uniform
(sup-norm) pointwise bound gives an `L²`-norm bound directly: `eLpNorm_le_of_ae_bound`
turns `∀ᵐ j, |δ(j)| ≤ C` into `eLpNorm δ 2 μ ≤ (μ univ)^{1/2} · ofReal C = ofReal C`. The
uniform bound itself is already closed: `cvmLimitHat_dist_le` (`CvMLimitHatDistBound.lean`)
gives, a.e. `G`, a tail-sum bound on `dist (G (fixedRound (4^K) j)) (cvmLimitHat G j)`
*uniform in `j`* (not just a.e. `j`), and this tail (of the already-summable chaining
threshold series) tends to `0` unconditionally
(`tendsto_sum_nat_add` needs no summability hypothesis, since a non-summable tail is
already interpreted as the vacuous `0`). Matching this against the `Lp`-coercion identities
from both packaging files (`cvmLimitApproxLp_coeFn_ae`, `cvmLimitHatLp_coeFn_ae`) and
`cvmLimitHatMeas_eq_cvmLimitHat` turns the pointwise bound into an `Lp`-norm bound on
`cvmLimitApproxLp K G - cvmLimitHatLp G`, which squeezes to `0`.

## What this closes

* **`cvmLimitApproxLp_tendsto_cvmLimitHatLp`** — a.e. `G`, `cvmLimitApproxLp K G →
  cvmLimitHatLp G` as `K → ∞`, in the `Lp ℝ 2 μ` norm.
* **`aestronglyMeasurable_cvmLimitHatLp`** — **the Hilbert-valued-measurability
  milestone**: `AEStronglyMeasurable (cvmLimitHatLp μ) (cvmLimitProcess d)`. Combined with
  `aestronglyMeasurable_cvmLimitApproxLp` (`CvMLimitApproxLp.lean`) via
  `aestronglyMeasurable_of_tendsto_ae`.

## What remains open

Work Package 6's next items: the Gaussian KL coordinates
(`Z_m = λ_m^{-1/2}⟨G, e_m⟩`) and the weighted chi-square identity
`cvm_limitQuadratic_eq_weighted_chiSquare`.
-/
import Mathlib
import SteinGate.CvM.CvMLimitApproxLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **The `K → ∞` limit, in the `Lp ℝ 2 μ` norm.** A.e. `G`, the finite-`K` approximants
`cvmLimitApproxLp K G` converge to `cvmLimitHatLp G`. -/
theorem cvmLimitApproxLp_tendsto_cvmLimitHatLp {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d),
      Tendsto (fun K => cvmLimitApproxLp μ K G) atTop (𝓝 (cvmLimitHatLp μ G)) := by
  filter_upwards [cvmLimitHat_dist_le hd, cvmLimitHatMeas_eq_cvmLimitHat (hd := hd),
    cvmLimitHatLp_coeFn_ae μ (hd := hd)] with G hdist heqhat heqlp
  obtain ⟨N, hN⟩ := hdist
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun K => ∑' m : ℕ, cvmLimitChainThreshold d (m + K))
  · filter_upwards [eventually_ge_atTop N] with K hK
    have hcoe : (⇑(cvmLimitApproxLp μ K G - cvmLimitHatLp μ G) : CvMIndex d → ℝ) =ᵐ[μ]
        fun j => cvmLimitApprox K G j - cvmLimitHatMeas G j := by
      filter_upwards [Lp.coeFn_sub (cvmLimitApproxLp μ K G) (cvmLimitHatLp μ G),
        cvmLimitApproxLp_coeFn_ae μ K G, heqlp] with j h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hCnonneg : (0:ℝ) ≤ ∑' m : ℕ, cvmLimitChainThreshold d (m + K) :=
      tsum_nonneg (fun m => (cvmLimitChainThreshold_pos hd (m + K)).le)
    have hbound : ∀ᵐ j ∂μ, ‖cvmLimitApprox K G j - cvmLimitHatMeas G j‖ ≤
        ∑' m : ℕ, cvmLimitChainThreshold d (m + K) := by
      filter_upwards with j
      rw [heqhat j, Real.norm_eq_abs, ← Real.dist_eq]
      exact hN j K hK
    have hle : eLpNorm (fun j => cvmLimitApprox K G j - cvmLimitHatMeas G j) 2 μ ≤
        ENNReal.ofReal (∑' m : ℕ, cvmLimitChainThreshold d (m + K)) := by
      refine (eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable _).congr hcoe) hbound).trans_eq ?_
      simp [measure_univ]
    calc ‖cvmLimitApproxLp μ K G - cvmLimitHatLp μ G‖
        = ENNReal.toReal (eLpNorm (⇑(cvmLimitApproxLp μ K G - cvmLimitHatLp μ G)) 2 μ) :=
          Lp.norm_def _
      _ = ENNReal.toReal (eLpNorm (fun j => cvmLimitApprox K G j - cvmLimitHatMeas G j) 2 μ) := by
          rw [eLpNorm_congr_ae hcoe]
      _ ≤ ENNReal.toReal (ENNReal.ofReal (∑' m : ℕ, cvmLimitChainThreshold d (m + K))) :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ∑' m : ℕ, cvmLimitChainThreshold d (m + K) := ENNReal.toReal_ofReal hCnonneg
  · exact tendsto_sum_nat_add (cvmLimitChainThreshold d)

/-- **The Hilbert-valued-measurability milestone.** `cvmLimitHatLp` is
`AEStronglyMeasurable` as a map into the Hilbert space `Lp ℝ 2 μ`. -/
theorem aestronglyMeasurable_cvmLimitHatLp {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    AEStronglyMeasurable (cvmLimitHatLp μ) (cvmLimitProcess d) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun K => aestronglyMeasurable_cvmLimitApproxLp μ K)
    (cvmLimitApproxLp_tendsto_cvmLimitHatLp μ (hd := hd))

end SteinGate
