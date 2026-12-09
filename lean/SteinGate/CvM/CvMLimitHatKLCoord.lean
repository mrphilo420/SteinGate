/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Gaussian KL coordinates: definition, measurability, and the cross second-moment identity

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
Gaussian-KL-coordinates step (item 6 of the recommended-implementation-order table,
`GeneralDCvMLedgerPlan.tex`). This file starts that item: it defines the (unnormalized) KL
coordinate `Z_m := ⟪cvmLimitHatLp G, eigVec μ m⟫`, proves it is measurable in `G`, and
proves the general cross second-moment identity of the process's raw coordinates that any
later covariance computation for `Z_m` will need.

## What this closes

* **`cvmLimitHatMeas_cross_integral`** — the general (not just diagonal) cross
  second-moment identity: `E[cvmLimitHatMeas(G,j)·cvmLimitHatMeas(G,l)] = CvMCov(j,l)`,
  generalizing `cvmLimitHatMeas_sq_integral` (`CvMLimitHatSecondMoment.lean`, the `j = l`
  case) via `covariance_eq_sub` and the already-general
  `cvmLimitProcess_covariance_eval j l` (`CvMLimitHatCoordinateModification.lean`).
* **`cvmLimitHatKLCoord`** — the raw (unnormalized) KL coordinate
  `fun p G => ⟪cvmLimitHatLp μ G, eigVec μ p⟫_ℝ`, for `p : CvMKLIndex μ`.
* **`aestronglyMeasurable_cvmLimitHatKLCoord`** — it is `AEStronglyMeasurable` (indeed
  `Measurable`, via `Continuous.comp_aestronglyMeasurable` on
  `aestronglyMeasurable_cvmLimitHatLp`, `CvMLimitHatLpMeasurable.lean`).

## What remains open (the rest of item 6)

Two substantial pieces, deliberately not attempted here to keep this file a single
well-scoped closure:

1. **The covariance identity** `E[Z_m·Z_n] = eigVal μ m · δ_{mn}` (equivalently, for the
   normalized coordinate `(eigVal μ m)^{-1/2}·Z_m`, identity covariance). The natural route
   is *not* a direct Fubini argument against the abstract eigenvectors `eigVec μ m` (which,
   being `stdOrthonormalBasis` elements of an abstract eigenspace, have no explicit
   pointwise formula to integrate against) — instead, transfer through the already-closed
   finite-`K` approximants (`CvMLimitApproxLp.lean`, `CvMLimitHatLpMeasurable.lean`):
   for finite `K`, `E[⟪cvmLimitApproxLp K G, e_m⟫·⟪cvmLimitApproxLp K G, e_n⟫]` is a
   *finite* double sum of `cvmLimitHatMeas_cross_integral`-type terms (no integrability
   subtlety, since `cvmLimitApproxLp K` only ever evaluates `G` at the finitely many
   level-`K` net points), which should converge to `⟪cvmCovOperator μ e_m, e_n⟫` as
   `K → ∞` (matching `cvmIntegralOperator`'s own kernel-approximation route,
   `CvMCovOperatorContinuous.lean`) on one side, and to `E[Z_m·Z_n]` on the other (via
   `Lp`-norm convergence, `cvmLimitApproxLp_tendsto_cvmLimitHatLp`, plus a standard
   "`L²`-convergent sequences have `L¹`-convergent products" fact). Combined with the
   eigen-relation `eigVec_eigenvector_eq` and orthonormality `eigVec_orthonormal`
   (`CvMKLEnumeration.lean`), this gives `⟪cvmCovOperator μ e_m, e_n⟫ = eigVal μ m·δ_{mn}`.
2. **Joint Gaussianity** of `(Z_m)_m`. `cvmLimitProcess d`'s finite-dimensional marginals
   are already known to be genuinely Gaussian (`isProjectiveLimit_cvmLimitProcess`,
   `multivariateGaussian`/`IsGaussian` machinery, used throughout
   `CvMLimitHatCoordinateModification.lean`), and for finite `K`,
   `⟪cvmLimitApproxLp K G, e_m⟫` is a genuine *finite* linear combination of the process's
   raw coordinates, hence real Gaussian by mapping through `multivariateGaussian` and
   `IsGaussian.map_eq_gaussianReal`. What is missing is a general closure fact — "an a.e.
   (or `L²`) limit of real Gaussian random variables, whose means and variances converge,
   is itself Gaussian" — which does not currently exist in Mathlib's
   `Mathlib/Probability/Distributions/Gaussian/` hierarchy (checked: no `tendsto`-indexed
   closure lemma for `IsGaussian`/`HasGaussianLaw`) and would need to be proved from
   scratch, most likely via characteristic-function convergence
   (`Mathlib/Probability/Distributions/Gaussian/CharFun.lean`) and a Lévy-continuity-style
   uniqueness argument. This is a genuinely new, self-contained probabilistic lemma, not a
   routine composition of what is already in the repository.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatSecondMoment
import SteinGate.CvM.CvMLimitHatCoordinateModification
import SteinGate.CvM.CvMLimitHatLpMeasurable
import SteinGate.CvM.CvMKLEnumeration

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **The general cross second-moment identity.** `E[cvmLimitHatMeas(G,j)·
cvmLimitHatMeas(G,l)] = CvMCov(j,l)`, for every pair `j, l` (not just `j = l`, the case
`cvmLimitHatMeas_sq_integral` already closes). -/
theorem cvmLimitHatMeas_cross_integral {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (j l : CvMIndex d) :
    ∫ G : CvMIndex d → ℝ, cvmLimitHatMeas G j * cvmLimitHatMeas G l ∂(cvmLimitProcess d)
      = CvMCov j l := by
  have hae : ∀ᵐ G ∂(cvmLimitProcess d),
      cvmLimitHatMeas G j * cvmLimitHatMeas G l = G j * G l := by
    filter_upwards [cvmLimitHatMeas_eq_cvmLimitHat (hd := hd), cvmLimitHat_eq_eval (hd := hd) j,
      cvmLimitHat_eq_eval (hd := hd) l] with G h1 h2 h3
    rw [h1 j, h1 l, h2, h3]
  rw [integral_congr_ae hae]
  have hcov := cvmLimitProcess_covariance_eval j l
  rw [covariance_eq_sub (cvmLimitProcess_memLp_eval j) (cvmLimitProcess_memLp_eval l),
    cvmLimitProcess_integral_eval, cvmLimitProcess_integral_eval] at hcov
  simpa using hcov

/-- **The raw (unnormalized) Gaussian KL coordinate.** `Z_p(G) := ⟪cvmLimitHatLp μ G,
eigVec μ p⟫`, for `p` a flattened eigenbasis index. -/
noncomputable def cvmLimitHatKLCoord (p : CvMKLIndex μ) (G : CvMIndex d → ℝ) : ℝ :=
  ⟪cvmLimitHatLp μ G, eigVec μ p⟫_ℝ

/-- **`cvmLimitHatKLCoord p` is measurable in `G`.** Continuous linear functional
(inner product with the fixed vector `eigVec μ p`) composed with the `AEStronglyMeasurable`
`Lp`-valued map `cvmLimitHatLp` (`CvMLimitHatLpMeasurable.lean`). -/
theorem aestronglyMeasurable_cvmLimitHatKLCoord {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) :
    AEStronglyMeasurable (cvmLimitHatKLCoord μ p) (cvmLimitProcess d) :=
  (continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => eigVec μ p)).comp_aestronglyMeasurable
    (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))

end SteinGate
