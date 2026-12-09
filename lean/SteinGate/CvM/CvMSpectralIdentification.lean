/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The spectral identification layer: `n·ω̄²_{n,d} ⇒ Σ_p λ_p Z_p²`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger. Closes the final
identification step connecting `CvMQuadraticLimit.lean`'s headline convergence to the
weighted chi-square series, using the already-closed WP6 Gaussian-KL machinery
(`CvMKLWeightedChiSquare.lean`'s `cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae`, `Y_p² = λ_p
Z_p²` a.e.) plus `CvMLimitQuadraticConvergence.lean`'s `cvmLimitQ`/`‖·‖²` identification.

## Route

1. **`cvmLimitQ_eq_weighted_chiSquare_ae`** — chains `cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae`
   with `cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae` (both already closed) to get
   `cvmLimitQ(ν_d, Ĝ) = Σ'_p λ_p Z_p(Ĝ)²` a.e., where `Z_p := cvmLimitHatKLStdCoord (ν_d) p`
   and `λ_p := eigVal (ν_d) p`.
2. **`cvm_normStat_tendsto_weightedChiSquare`** — transports
   `cvm_normStat_tendsto_limitQuadratic`'s limit-side integral along this a.e. identity via
   `integral_congr_ae`, giving the headline in terms of the weighted chi-square series
   directly.
-/
import Mathlib
import SteinGate.CvM.CvMQuadraticLimit
import SteinGate.CvM.CvMKLWeightedChiSquare
import SteinGate.CvM.CvMKLIndependence

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ}

/-- **`cvmLimitQ(ν_d, Ĝ) = Σ'_p λ_p Z_p(Ĝ)²` almost surely.** Chains the already-closed
`cvmLimitQ`/`‖·‖²` identification with the WP6 weighted chi-square identity. -/
theorem cvmLimitQ_eq_weighted_chiSquare_ae (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      cvmLimitQ (cvmIndexMeasure d) G
        = ∑' p : CvMKLIndex (cvmIndexMeasure d),
            eigVal (cvmIndexMeasure d) p
              * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2 := by
  filter_upwards [cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd,
    cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae (cvmIndexMeasure d) (hd := hd)] with G hG1 hG2
  rw [hG1, hG2]

/-- **The full quadratic null limit, in weighted-chi-square form**:
`n·ω̄²_{n,d} ⇒ Σ_p λ_p Z_p²`. Immediate corollary of
`cvm_normStat_tendsto_limitQuadratic`, transporting the limit-side integral along
`cvmLimitQ_eq_weighted_chiSquare_ae`. -/
theorem cvm_normStat_tendsto_weightedChiSquare (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun X => g ((n : ℝ) * omegaBarSqD X)) C)
      atTop (𝓝 (∫ G, g (∑' p : CvMKLIndex (cvmIndexMeasure d),
          eigVal (cvmIndexMeasure d) p * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
        ∂(cvmLimitProcess d))) := by
  have hbase := cvm_normStat_tendsto_limitQuadratic hd g C hC hg_bdd hg_uc
  have heq : (∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d))
      = ∫ G, g (∑' p : CvMKLIndex (cvmIndexMeasure d),
          eigVal (cvmIndexMeasure d) p * cvmLimitHatKLStdCoord (cvmIndexMeasure d) (hd := hd) p G ^ 2)
        ∂(cvmLimitProcess d) := by
    refine integral_congr_ae ?_
    filter_upwards [cvmLimitQ_eq_weighted_chiSquare_ae hd] with G hG
    rw [hG]
  rwa [heq] at hbase

end SteinGate
