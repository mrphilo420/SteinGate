/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The second moment identity: `E[cvmLimitHatMeas(G,j)²] = CvMCov(j,j)`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file closes item 2 of the finer step-5 packaging plan (per review): the second moment of
the measurable modification `cvmLimitHatMeas` (`CvMLimitHatJointMeasurable.lean`) at a
fixed coordinate `j` equals the covariance kernel on the diagonal, `CvMCov(j,j)`.

## Route

Genuinely free once items 1 and 3–4 of the earlier work are in hand, exactly as
anticipated: chain the two existing a.e. identities —

* `cvmLimitHatMeas_eq_cvmLimitHat` (`CvMLimitHatJointMeasurable.lean`, step 3): a.e. `G`,
  `cvmLimitHatMeas G j = cvmLimitHat G j` for every `j`;
* `cvmLimitHat_eq_eval` (`CvMLimitHatCoordinateModification.lean`, item 1): a.e. `G`,
  `cvmLimitHat G j = G j`,

to get `cvmLimitHatMeas G j = G j` a.e., hence `(cvmLimitHatMeas G j)² = (G j)²` a.e., so
the two integrals agree (`integral_congr_ae`). The remaining `∫ (G j)² dP = CvMCov(j,j)` is
then read straight off `cvmLimitProcess_covariance_eval j j`
(`CvMLimitHatCoordinateModification.lean`) — `Var[G j] = Cov[G j, G j] = CvMCov(j,j)` — via
`variance_eq_sub` and the mean-zero fact `cvmLimitProcess_integral_eval`.

## What this closes

* **`cvmLimitHatMeas_sq_integral`** —
  `∫ G, (cvmLimitHatMeas G j)² ∂(cvmLimitProcess d) = CvMCov(j,j)`.

## What remains open

Items 3–5 of the finer plan: the Tonelli identity `E[Q(G)] = ∫ CvMCov(j,j) dμ(j) ≤ 1` (via
an `ℝ≥0∞`-valued functional to sidestep any prior integrability assumption); the
consequent `∀ᵐ G, MemLp (cvmLimitHatMeas G) 2 μ`; and the total `cvmLimitHatLp` packaging.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMLimitHatCoordinateModification

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ} [Nonempty (CvMIndex d)]

/-- **Item 2: the second moment identity.** `E[cvmLimitHatMeas(G,j)²] = CvMCov(j,j)` —
chaining the two a.e. identities `cvmLimitHatMeas_eq_cvmLimitHat` and `cvmLimitHat_eq_eval`
to reduce to `cvmLimitProcess_covariance_eval j j`. -/
theorem cvmLimitHatMeas_sq_integral {hd : 1 ≤ d} (j : CvMIndex d) :
    ∫ G : CvMIndex d → ℝ, (cvmLimitHatMeas G j) ^ 2 ∂(cvmLimitProcess d) = CvMCov j j := by
  have hae : ∀ᵐ G ∂(cvmLimitProcess d), (cvmLimitHatMeas G j) ^ 2 = (G j) ^ 2 := by
    filter_upwards [cvmLimitHatMeas_eq_cvmLimitHat (hd := hd), cvmLimitHat_eq_eval (hd := hd) j]
      with G h1 h2
    rw [h1 j, h2]
  rw [integral_congr_ae hae]
  have hcov := cvmLimitProcess_covariance_eval j j
  rw [covariance_self (measurable_pi_apply j).aemeasurable,
    variance_eq_sub (cvmLimitProcess_memLp_eval j), cvmLimitProcess_integral_eval] at hcov
  simpa using hcov

end SteinGate
