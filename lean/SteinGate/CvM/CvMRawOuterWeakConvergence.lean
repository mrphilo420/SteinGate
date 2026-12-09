/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Raw outer weak convergence, via the boundary-anchor shortcut

**Plan-id:** general-*d* origin-invariant CvM dependency ledger. Transfers
`cvmOuterWeakConvergence` (`CvMOuterWeakConvergence.lean`'s Step 8, proved generically in an
arbitrary anchor `l0`) to the *raw* (unrelativized) empirical process, by specializing at
`l0 := lStar d` (`CvMRawProcess.lean`'s boundary anchor) and discharging the two resulting
side conditions:

* **Pre-limit side**: `cvmPath (lStar d) n =ᵐ cvmRawPath n` under `cvmSampleMeasure d n`
  (`cvmPath_lStar_eq_cvmRawPath_ae`, already closed in `CvMRawProcess.lean`) — no new
  raw-process construction needed here.
* **Limit side**: `cvmLimitHatRel (lStar d) G =ᵐ cvmLimitHatMeas G` under `cvmLimitProcess d`.
  This is new: the anchor coordinate `G (lStar d)` has covariance `CvMCov_lStar_self_eq_zero`
  (algebraic, no probability needed: `crossPairProb (c0 d) (c0 d) (1,…,1) (1,…,1) = 1 =
  cornerCdf (c0 d) (1,…,1)²`), hence zero variance under the (mean-zero) limit process, so
  `G (lStar d) = 0` almost surely (`ae_eq_integral_of_variance_eq_zero`). Combined with
  `cvmLimitHat_eq_eval (lStar d)` this gives `cvmLimitHat_lStar_eq_zero_ae`; combined with
  `cvmLimitHatMeas_eq_cvmLimitHat` (the already-closed jointly-measurable modification) it
  gives `cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae`.

The final assembly (`cvmRawOuterWeakConvergence`) only needs a genuine a.e.-congruence
principle for `outerExpectationReal` (`outerExpectationReal_congr_ae`, new here — outer
expectation is an infimum over *everywhere*-pointwise measurable majorants, so a.e. equality
needs a null-set patching argument via `exists_measurable_superset_of_null`, not merely
`lintegral_congr_ae`), applied on both the pre-limit and limit sides, then a direct rewrite
of `cvmOuterWeakConvergence` instantiated at `l0 := lStar d`.
-/
import Mathlib
import SteinGate.CvM.CvMRawProcess
import SteinGate.CvM.CvMOuterWeakConvergence
import SteinGate.CvM.CvMLimitQuadraticFunctional
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMLimitHatCoordinateModification

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ## A genuine a.e.-congruence principle for outer expectation -/

/-- **`outerExpectation` only depends on `f` up to `μ`-a.e. equality.** Outer expectation is
an infimum over *everywhere*-pointwise measurable majorants, so this needs a null-set patching
argument (`exists_measurable_superset_of_null`), not merely `lintegral_congr_ae`: given a
majorant `H ≥ g` everywhere, patch it to `⊤` on a measurable null superset of `{f ≠ g}` to get
a majorant of `f` with the same `lintegral`. -/
theorem outerExpectation_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hfg : ∀ᵐ ω ∂μ, f ω = g ω) :
    outerExpectation μ f = outerExpectation μ g := by
  have hone : ∀ f g : Ω → ℝ≥0∞, (∀ᵐ ω ∂μ, f ω = g ω) →
      outerExpectation μ f ≤ outerExpectation μ g := by
    intro f g hfg
    classical
    rw [le_outerExpectation_iff]
    intro H hHmeas hgH
    have hN : μ {ω | f ω ≠ g ω} = 0 := ae_iff.mp hfg
    obtain ⟨N', hsub, hNmeas, hN'0⟩ := exists_measurable_superset_of_null hN
    set H' : Ω → ℝ≥0∞ := fun ω => if ω ∈ N' then ⊤ else H ω with hH'def
    have hH'meas : Measurable H' := Measurable.ite hNmeas measurable_const hHmeas
    have hfH' : f ≤ H' := by
      intro ω
      by_cases hω : ω ∈ N'
      · simp [hH'def, hω]
      · have hωN : f ω = g ω := by
          by_contra hne
          exact hω (hsub hne)
        simp only [hH'def, hω, ite_false]
        rw [hωN]
        exact hgH ω
    have hle : outerExpectation μ f ≤ ∫⁻ ω, H' ω ∂μ :=
      outerExpectation_le_lintegral_of_measurable_ge μ hH'meas hfH'
    have heq : ∫⁻ ω, H' ω ∂μ = ∫⁻ ω, H ω ∂μ := by
      apply lintegral_congr_ae
      have hNa : ∀ᵐ ω ∂μ, ω ∉ N' := by rw [ae_iff]; simpa using hN'0
      filter_upwards [hNa] with ω hω
      simp [hH'def, hω]
    rwa [heq] at hle
  exact le_antisymm (hone f g hfg) (hone g f (hfg.mono (fun _ h => h.symm)))

/-- **The real-valued version.** -/
theorem outerExpectationReal_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hfg : ∀ᵐ ω ∂μ, f ω = g ω) (C : ℝ) :
    outerExpectationReal μ f C = outerExpectationReal μ g C := by
  unfold outerExpectationReal
  have hshift : ∀ᵐ ω ∂μ, ENNReal.ofReal (f ω + C) = ENNReal.ofReal (g ω + C) := by
    filter_upwards [hfg] with ω hω; rw [hω]
  rw [outerExpectation_congr_ae hshift]

/-! ## The limit-side degenerate-anchor audit -/

/-- **The anchor's covariance is deterministically zero**: `crossPairProb (c0 d) (c0 d)
(1,…,1) (1,…,1) = 1 = cornerCdf (c0 d) (1,…,1)²`, purely algebraic, no probability needed. -/
theorem CvMCov_lStar_self_eq_zero {d : ℕ} : CvMCov (lStar d) (lStar d) = 0 := by
  unfold CvMCov
  rw [lStar_fst, cornerCdf_c0_lStar_pt, lStar_pt_eq_one]
  have hcross : crossPairProb (c0 d) (c0 d) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = 1 := by
    simp [crossPairProb, crossFactorPair, c0]
  rw [hcross]
  ring

/-- **The limit-side degenerate-anchor audit**: the anchor coordinate `G (lStar d)` is `0`
almost surely under `cvmLimitProcess d` — zero variance (`CvMCov_lStar_self_eq_zero` via
`cvmLimitProcess_variance`) plus zero mean (`expected_cvmLimitProcess_eval_zero`) force a
Gaussian coordinate to vanish a.e. (`ae_eq_integral_of_variance_eq_zero`). -/
theorem cvmLimitHat_lStar_eq_zero_ae {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), cvmLimitHat G (lStar d) = 0 := by
  have hvar : Var[fun G : CvMIndex d → ℝ => G (lStar d); cvmLimitProcess d] = 0 := by
    rw [cvmLimitProcess_variance (lStar d), CvMCov_lStar_self_eq_zero]
  have hmean : (cvmLimitProcess d)[fun G : CvMIndex d → ℝ => G (lStar d)] = 0 :=
    expected_cvmLimitProcess_eval_zero (lStar d)
  have heval0 : ∀ᵐ G ∂(cvmLimitProcess d), G (lStar d) = 0 := by
    have h0 := ae_eq_integral_of_variance_eq_zero (cvmLimitProcess_memLp_eval (lStar d)) hvar
    rwa [hmean] at h0
  filter_upwards [cvmLimitHat_eq_eval (hd := hd) (lStar d), heval0] with G hG hG0
  rw [hG, hG0]

/-- **The limit-side bridge**: `cvmLimitHatRel (lStar d)` is exactly `cvmLimitHatMeas`,
`cvmLimitProcess d`-almost surely — the anchor's `cvmLimitHat` value vanishes a.e.
(`cvmLimitHat_lStar_eq_zero_ae`), so the relativization is a no-op, and
`cvmLimitHatMeas_eq_cvmLimitHat` identifies the raw and measurable representatives. -/
theorem cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), ∀ j : CvMIndex d,
      cvmLimitHatRel (lStar d) G j = cvmLimitHatMeas G j := by
  filter_upwards [cvmLimitHat_lStar_eq_zero_ae hd, cvmLimitHatMeas_eq_cvmLimitHat (hd := hd)]
    with G hG0 hGmeas j
  unfold cvmLimitHatRel
  rw [hG0, sub_zero, hGmeas j]

/-! ## The final assembly -/

/-- **Raw outer weak convergence**: van der Vaart–Wellner (1996) §1.9-style outer-probability
weak convergence for the *raw* (unrelativized) general-`d` CvM process, transferred from the
`l0`-relativized combinator (`cvmOuterWeakConvergence`) by instantiating `l0 := lStar d` and
rewriting along the pre-limit bridge (`cvmPath_lStar_eq_cvmRawPath_ae`) and the limit-side
bridge (`cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae`). No parallel raw-process weak-convergence
construction is required. -/
theorem cvmRawOuterWeakConvergence {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmRawPath n ω)) C)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatMeas G)) C)) := by
  have hbase := cvmOuterWeakConvergence hd (lStar d) (lStar_mem_fixedNet d) h C hC hh_bdd hh_uc
  have hpre : (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun ω => h (cvmPath (lStar d) n ω)) C)
      = fun n => outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmRawPath n ω)) C := by
    funext n
    apply outerExpectationReal_congr_ae
    filter_upwards [cvmPath_lStar_eq_cvmRawPath_ae (d := d) (n := n)] with ω hω
    rw [hω]
  have hlim : outerExpectationReal (cvmLimitProcess d)
        (fun G => h (cvmLimitHatRel (lStar d) G)) C
      = outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatMeas G)) C := by
    apply outerExpectationReal_congr_ae
    filter_upwards [cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae hd] with G hG
    exact congrArg h (funext hG)
  rw [hpre, hlim] at hbase
  exact hbase

end SteinGate
