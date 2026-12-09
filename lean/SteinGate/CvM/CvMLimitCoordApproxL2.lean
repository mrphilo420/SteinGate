/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# `L²`/`L¹` convergence of the finite-`K` approximants to `cvmLimitHatLp`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
remaining prerequisite for joint Gaussianity of the KL coordinates (item 6,
`CvMKLJointGaussian.lean`'s "what remains open"). This file closes it via the
**mean-square route**, not the good/bad-event sup-norm bound
`CvMLimitHatLpMeasurable.lean` used for the earlier (measurability) purpose:

\[ \mathbb E\|A_K - \hat G\|_{L^2(\mu)}^2 \le \frac{d}{4^K}, \]

where `A_K := cvmLimitApproxLp K` and `\hat G := cvmLimitHatLp`.

## Route

After Tonelli, the integrand at a fixed index `j` is `E|G(fixedRound(4^K,j)) − G(j)|²` — the
second moment of a *centered* coordinate difference (`cvmLimitProcess d`'s marginals are
mean zero), hence exactly its variance. `cvmLimitProcess_variance_diff_le_cvmDistSq`
(`CvMLimitHatCoordinateModification.lean`) and the mesh bound `fixedRound_cvmDistSq_le`
(`CvMFixedDyadicNet.lean`) already bound that variance by `d/4^K` — this is literally the
inline computation `cvmLimitProcess_tendstoInMeasure_eval`'s proof performs for a different
purpose (convergence in measure via Chebyshev), extracted here as a standalone bound and
pushed through Tonelli instead of Chebyshev. No kernel continuity, Riemann sums, or
good/bad-event chaining bookkeeping is needed.

Work stays with the raw representatives (`cvmLimitApprox`, `cvmLimitHatMeas`) through the
Tonelli argument — mirroring `CvMLimitQENNRealFiniteness.lean`'s `ℝ≥0∞`-valued unconditional
Tonelli idiom exactly, since no deterministic pointwise bound is available here either
(`cvmLimitHatMeas` is an unbounded Gaussian value) — and only transfers to the packaged
`Lp` inner products at the very end, via the coefficient identities
`cvmLimitApproxLp_coeFn_ae` / `cvmLimitHatLp_coeFn_ae`.

## What this closes

* **`cvmLimitApproxLp_sub_hat_sq_integral_le`** — the headline bound:
  `E‖A_K − Ĝ‖²_{L²(μ)} ≤ d/4^K`.
* **`cvmLimitCoordApprox_tendsto_L2`** — for every `f : Lp ℝ 2 μ`,
  `E|⟪A_K − Ĝ, f⟫|² ≤ ‖f‖²·d/4^K` (Cauchy–Schwarz applied pointwise, then integrated).
* **`cvmLimitCoordApprox_tendsto_L1`** — `E|⟪A_K − Ĝ, f⟫| → 0` as `K → ∞`, the projected
  `L¹` convergence `CvMKLJointGaussian.lean` was missing.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatLpMeasurable
import SteinGate.CvM.CvMLimitApproxLp
import SteinGate.CvM.CvMKLCoordCovariance

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **The raw variance bound, extracted from `cvmLimitProcess_tendstoInMeasure_eval`'s own
proof.** `Var[G(fixedRound(4^K,j)) − G(j)] ≤ d/4^K`. -/
theorem cvmLimitProcess_variance_diff_fixedRound_le [Nonempty (CvMIndex d)] (K : ℕ)
    (j : CvMIndex d) :
    Var[fun ω : CvMIndex d → ℝ => ω (fixedRound (4 ^ K) j) - ω j; cvmLimitProcess d]
      ≤ (d : ℝ) / 4 ^ K := by
  calc Var[fun ω : CvMIndex d → ℝ => ω (fixedRound (4 ^ K) j) - ω j; cvmLimitProcess d]
      ≤ cvmDistSq (fixedRound (4 ^ K) j) j :=
        cvmLimitProcess_variance_diff_le_cvmDistSq (fixedRound (4 ^ K) j) j
    _ = cvmDistSq j (fixedRound (4 ^ K) j) := cvmDistSq_comm _ _
    _ ≤ (d : ℝ) / 4 ^ K := by
        have := fixedRound_cvmDistSq_le (d := d) (by positivity : (0:ℕ) < 4 ^ K) j
        push_cast at this
        exact this

/-- **The raw second-moment bound**: since `cvmLimitProcess d`'s coordinates are mean zero,
the variance bound above is exactly the second moment of the coordinate difference. -/
theorem integral_sq_diff_fixedRound_le [Nonempty (CvMIndex d)] (K : ℕ) (j : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, (ω (fixedRound (4 ^ K) j) - ω j) ^ 2 ∂(cvmLimitProcess d)
      ≤ (d : ℝ) / 4 ^ K := by
  have hmean0 : (cvmLimitProcess d)[fun ω : CvMIndex d → ℝ => ω (fixedRound (4 ^ K) j) - ω j]
      = 0 := by
    rw [integral_sub ((cvmLimitProcess_memLp_eval _).integrable (by norm_num))
      ((cvmLimitProcess_memLp_eval _).integrable (by norm_num)), cvmLimitProcess_integral_eval,
      cvmLimitProcess_integral_eval]
    ring
  have hvar := cvmLimitProcess_variance_diff_fixedRound_le K j
  have hMemLp : MemLp (fun ω : CvMIndex d → ℝ => ω (fixedRound (4 ^ K) j) - ω j) 2
      (cvmLimitProcess d) :=
    (cvmLimitProcess_memLp_eval (fixedRound (4 ^ K) j)).sub (cvmLimitProcess_memLp_eval j)
  rw [variance_eq_sub hMemLp, hmean0] at hvar
  simpa using hvar

/-- **The raw second-moment bound, at the `cvmLimitHatMeas` modification level.** A.e.
identity transport: `cvmLimitApprox K G j = G(fixedRound(4^K,j))` (definitional) and
`cvmLimitHatMeas G j = G j` (a.e. `G`). -/
theorem integral_sq_cvmLimitApprox_sub_cvmLimitHatMeas_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (j : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2
      ∂(cvmLimitProcess d) ≤ (d : ℝ) / 4 ^ K := by
  have hae : (fun ω : CvMIndex d → ℝ => (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
      =ᵐ[cvmLimitProcess d] fun ω => (ω (fixedRound (4 ^ K) j) - ω j) ^ 2 := by
    filter_upwards [cvmLimitHatMeas_eq_cvmLimitHat (hd := hd), cvmLimitHat_eq_eval (hd := hd) j]
      with ω h1 h2
    show (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 = (ω (fixedRound (4 ^ K) j) - ω j) ^ 2
    rw [h1 j, h2]
    rfl
  rw [integral_congr_ae hae]
  exact integral_sq_diff_fixedRound_le K j

/-- Fixed-`(j)` integrability of the squared difference in `ω`: dominated by
`2(cvmLimitApprox K ω j)² + 2(cvmLimitHatMeas ω j)²`, both integrable (`cvmLimitApprox K ·
j` is a genuine coordinate evaluation, `cvmLimitHatMeas_memLp_eval` for the other term). -/
theorem integrable_sq_cvmLimitApprox_sub_cvmLimitHatMeas {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (j : CvMIndex d) :
    Integrable (fun ω : CvMIndex d → ℝ => (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
      (cvmLimitProcess d) := by
  have h1 : Integrable (fun ω : CvMIndex d → ℝ => (cvmLimitApprox K ω j) ^ 2)
      (cvmLimitProcess d) :=
    (cvmLimitProcess_memLp_eval (fixedRound (4 ^ K) j)).integrable_sq
  have h2 : Integrable (fun ω : CvMIndex d → ℝ => (cvmLimitHatMeas ω j) ^ 2)
      (cvmLimitProcess d) := (cvmLimitHatMeas_memLp_eval (hd := hd) j).integrable_sq
  have hmeas : AEStronglyMeasurable
      (fun ω : CvMIndex d → ℝ => (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
      (cvmLimitProcess d) := by
    have hm1 : Measurable (fun ω : CvMIndex d → ℝ => cvmLimitApprox K ω j) :=
      measurable_pi_apply (fixedRound (4 ^ K) j)
    have hm2 : Measurable (fun ω : CvMIndex d → ℝ => cvmLimitHatMeas ω j) :=
      measurable_eval_cvmLimitHatMeas j
    exact ((hm1.sub hm2).pow_const 2).aestronglyMeasurable
  refine (((h1.add h2).const_mul (2 : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun ω => ?_))
  have hbound : (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ≤
      2 * ((cvmLimitApprox K ω j) ^ 2 + (cvmLimitHatMeas ω j) ^ 2) := by
    nlinarith [sq_nonneg (cvmLimitApprox K ω j + cvmLimitHatMeas ω j)]
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

/-- **Fixed-`j` measurability in `ω`.** Needed alongside `measurable_eval_cvmLimitHatMeas`
for the joint-measurability argument below: `ω ↦ cvmLimitApprox K ω j` is literally a
single coordinate evaluation, `measurable_pi_apply (fixedRound (4^K) j)`. -/
theorem measurable_eval_cvmLimitApprox (K : ℕ) (j : CvMIndex d) :
    Measurable (fun ω : CvMIndex d → ℝ => cvmLimitApprox K ω j) :=
  measurable_pi_apply (fixedRound (4 ^ K) j)

/-- **The `ℝ≥0∞`-valued squared-difference functional**, mirroring
`CvMLimitQENNRealFiniteness.lean`'s `cvmLimitQENNReal` exactly, for the difference
`cvmLimitApprox K ω − cvmLimitHatMeas ω` instead of `cvmLimitHatMeas ω`. -/
noncomputable def cvmLimitApproxDiffENNReal (K : ℕ) (μ : Measure (CvMIndex d))
    (ω : CvMIndex d → ℝ) : ℝ≥0∞ :=
  ∫⁻ j, ENNReal.ofReal ((cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2) ∂μ

/-- The plain (non-`ENNReal`) joint measurability of the squared difference — needed
separately from the `ofReal`-wrapped version below for `AEStronglyMeasurable.
integral_prod_right'` on the genuine Bochner parameter integral. -/
theorem measurable_cvmLimitApproxDiff_sq_uncurry' (K : ℕ) :
    Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d =>
      (cvmLimitApprox K p.1 p.2 - cvmLimitHatMeas p.1 p.2) ^ 2) :=
  ((measurable_cvmLimitApprox_uncurry K).sub measurable_cvmLimitHatMeas_uncurry).pow_const 2

theorem measurable_cvmLimitApproxDiff_sq_uncurry (K : ℕ) :
    Measurable (fun p : (CvMIndex d → ℝ) × CvMIndex d =>
      ENNReal.ofReal ((cvmLimitApprox K p.1 p.2 - cvmLimitHatMeas p.1 p.2) ^ 2)) :=
  (measurable_cvmLimitApproxDiff_sq_uncurry' K).ennreal_ofReal

theorem measurable_cvmLimitApproxDiffENNReal (K : ℕ) [SFinite μ] :
    Measurable (cvmLimitApproxDiffENNReal K μ) :=
  Measurable.lintegral_prod_right (measurable_cvmLimitApproxDiff_sq_uncurry K)

/-- The fixed-`j` inner lintegral: matches the real-valued second-moment bound via
`ofReal_integral_eq_lintegral_ofReal`. -/
theorem cvmLimitApproxDiff_sq_lintegral {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (j : CvMIndex d) :
    ∫⁻ ω : CvMIndex d → ℝ, ENNReal.ofReal ((cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
      ∂(cvmLimitProcess d) =
      ENNReal.ofReal
        (∫ ω, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂(cvmLimitProcess d)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_sq_cvmLimitApprox_sub_cvmLimitHatMeas
    (hd := hd) K j) (Filter.Eventually.of_forall (fun ω => sq_nonneg _))).symm

theorem cvmLimitApproxDiff_sq_lintegral_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (j : CvMIndex d) :
    ∫⁻ ω : CvMIndex d → ℝ, ENNReal.ofReal ((cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
      ∂(cvmLimitProcess d) ≤ ENNReal.ofReal ((d : ℝ) / 4 ^ K) := by
  rw [cvmLimitApproxDiff_sq_lintegral (hd := hd) K j]
  exact ENNReal.ofReal_le_ofReal (integral_sq_cvmLimitApprox_sub_cvmLimitHatMeas_le
    (hd := hd) K j)

/-- **Tonelli**: unconditional swap of `E[cvmLimitApproxDiffENNReal K μ ω]`. -/
theorem cvmLimitApproxDiffENNReal_lintegral {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    ∫⁻ ω, cvmLimitApproxDiffENNReal K μ ω ∂(cvmLimitProcess d) =
      ∫⁻ j, ∫⁻ ω : CvMIndex d → ℝ,
        ENNReal.ofReal ((cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
          ∂(cvmLimitProcess d) ∂μ := by
  unfold cvmLimitApproxDiffENNReal
  exact lintegral_lintegral_swap (measurable_cvmLimitApproxDiff_sq_uncurry K).aemeasurable

/-- **The headline `ℝ≥0∞` bound.** -/
theorem cvmLimitApproxDiffENNReal_lintegral_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    ∫⁻ ω, cvmLimitApproxDiffENNReal K μ ω ∂(cvmLimitProcess d) ≤
      ENNReal.ofReal ((d : ℝ) / 4 ^ K) := by
  rw [cvmLimitApproxDiffENNReal_lintegral μ (hd := hd) K]
  calc ∫⁻ j, ∫⁻ ω : CvMIndex d → ℝ,
        ENNReal.ofReal ((cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2)
          ∂(cvmLimitProcess d) ∂μ
      ≤ ∫⁻ _j : CvMIndex d, ENNReal.ofReal ((d : ℝ) / 4 ^ K) ∂μ :=
        lintegral_mono (fun j => cvmLimitApproxDiff_sq_lintegral_le (hd := hd) K j)
    _ = ENNReal.ofReal ((d : ℝ) / 4 ^ K) := by simp [measure_univ]

/-- **Fixed-`ω` `MemLp` of `cvmLimitApprox K ω`, as a function of `j`.** `cvmLimitApprox K
ω` only ever takes the finitely many values `ω(a)` for `a` in the level-`K` net (or `0`),
so it is bounded — unconditionally, no a.e. qualifier needed. -/
theorem memLp_cvmLimitApprox_fixedG (K : ℕ) (ω : CvMIndex d → ℝ) :
    MemLp (fun j => cvmLimitApprox K ω j) 2 μ := by
  refine MemLp.of_bound (cvmLimitApprox_measurable_fixedG K ω).aestronglyMeasurable
    (∑ a ∈ fixedNet d (4 ^ K), |ω a|) (Filter.Eventually.of_forall fun j => ?_)
  rw [Real.norm_eq_abs, cvmLimitApprox_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split_ifs
  · exact le_refl _
  · rw [abs_zero]; exact abs_nonneg _

/-- **Fixed-`ω` integrability of the squared difference, in `j`** (a.e. `ω`): dominated by
`memLp_cvmLimitApprox_fixedG` and `cvmLimitHatMeas_memLp_two`'s difference. -/
theorem integrable_sq_diff_fixedω {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    ∀ᵐ ω ∂(cvmLimitProcess d),
      Integrable (fun j => (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2) μ := by
  filter_upwards [cvmLimitHatMeas_memLp_two μ (hd := hd)] with ω hω
  exact ((memLp_cvmLimitApprox_fixedG μ K ω).sub hω).integrable_sq

/-- **The a.e. identification of the `Lp` norm-squared with the raw double integral.** -/
theorem cvmLimitApproxLp_sub_hat_ae_eq_raw {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    (fun ω : CvMIndex d → ℝ => ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2)
      =ᵐ[cvmLimitProcess d]
        (fun ω => ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) := by
  filter_upwards [cvmLimitHatLp_coeFn_ae μ (hd := hd)] with ω hω
  have hcoedecomp : (⇑(cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω) : CvMIndex d → ℝ)
      =ᵐ[μ] fun j => cvmLimitApprox K ω j - cvmLimitHatMeas ω j := by
    filter_upwards [Lp.coeFn_sub (cvmLimitApproxLp μ K ω) (cvmLimitHatLp μ ω),
      cvmLimitApproxLp_coeFn_ae μ K ω, hω] with j h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcoedecomp] with j hj
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hj]
  ring

/-- **Integrability of the raw double integral, as a function of `ω`.** Established via
the `ℝ≥0∞`-valued Tonelli bound `cvmLimitApproxDiffENNReal_lintegral_le`, converted to a
genuine `Integrable` fact via `hasFiniteIntegral_iff_ofReal`. -/
theorem integrable_raw_diff_sq {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    Integrable (fun ω : CvMIndex d → ℝ =>
      ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) (cvmLimitProcess d) := by
  have hraw_nn : ∀ᵐ ω ∂(cvmLimitProcess d), 0 ≤
      ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ :=
    Filter.Eventually.of_forall fun ω => integral_nonneg (fun j => sq_nonneg _)
  have hmeas : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ =>
      ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) (cvmLimitProcess d) :=
    ((measurable_cvmLimitApproxDiff_sq_uncurry' K).aestronglyMeasurable :
      AEStronglyMeasurable _ ((cvmLimitProcess d).prod μ)).integral_prod_right'
  have hENN_eq : ∀ᵐ ω ∂(cvmLimitProcess d),
      ENNReal.ofReal (∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) =
        cvmLimitApproxDiffENNReal K μ ω := by
    filter_upwards [integrable_sq_diff_fixedω μ (hd := hd) K] with ω hωint
    unfold cvmLimitApproxDiffENNReal
    exact ofReal_integral_eq_lintegral_ofReal hωint
      (Filter.Eventually.of_forall fun j => sq_nonneg _)
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal
      (∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) ∂(cvmLimitProcess d)
      ≤ ENNReal.ofReal ((d : ℝ) / 4 ^ K) := by
    rw [lintegral_congr_ae hENN_eq]
    exact cvmLimitApproxDiffENNReal_lintegral_le μ (hd := hd) K
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hraw_nn).mpr
    (lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top)⟩

/-- **Integrability of `‖A_K − Ĝ‖²` itself, as a function of `ω`.** Transported from
`integrable_raw_diff_sq` along the a.e. identity `cvmLimitApproxLp_sub_hat_ae_eq_raw`. -/
theorem integrable_sq_norm_cvmLimitApproxLp_sub_hat {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) :
    Integrable (fun ω : CvMIndex d → ℝ => ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2)
      (cvmLimitProcess d) :=
  (integrable_raw_diff_sq μ (hd := hd) K).congr
    (cvmLimitApproxLp_sub_hat_ae_eq_raw μ (hd := hd) K).symm

/-- **The headline `L²` bound, in the packaged `Lp` inner-product norm.**
`E‖A_K − Ĝ‖²_{L²(μ)} ≤ d/4^K`. -/
theorem cvmLimitApproxLp_sub_hat_sq_integral_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    ∫ ω : CvMIndex d → ℝ, ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2
      ∂(cvmLimitProcess d) ≤ (d : ℝ) / 4 ^ K := by
  rw [integral_congr_ae (cvmLimitApproxLp_sub_hat_ae_eq_raw μ (hd := hd) K)]
  have hraw_nn : ∀ᵐ ω ∂(cvmLimitProcess d), 0 ≤
      ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ :=
    Filter.Eventually.of_forall fun ω => integral_nonneg (fun j => sq_nonneg _)
  have hint := integrable_raw_diff_sq μ (hd := hd) K
  have hENN_eq : ∀ᵐ ω ∂(cvmLimitProcess d),
      ENNReal.ofReal (∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) =
        cvmLimitApproxDiffENNReal K μ ω := by
    filter_upwards [integrable_sq_diff_fixedω μ (hd := hd) K] with ω hωint
    unfold cvmLimitApproxDiffENNReal
    exact ofReal_integral_eq_lintegral_ofReal hωint
      (Filter.Eventually.of_forall fun j => sq_nonneg _)
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal
      (∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ) ∂(cvmLimitProcess d)
      ≤ ENNReal.ofReal ((d : ℝ) / 4 ^ K) := by
    rw [lintegral_congr_ae hENN_eq]
    exact cvmLimitApproxDiffENNReal_lintegral_le μ (hd := hd) K
  have hofReal_eq := ofReal_integral_eq_lintegral_ofReal hint hraw_nn
  have hfinal : ENNReal.ofReal (∫ ω, ∫ j, (cvmLimitApprox K ω j - cvmLimitHatMeas ω j) ^ 2 ∂μ
      ∂(cvmLimitProcess d)) ≤ ENNReal.ofReal ((d : ℝ) / 4 ^ K) := hofReal_eq ▸ hlintegral_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal

/-- **`AEStronglyMeasurable` of the projected difference.** -/
theorem aestronglyMeasurable_cvmLimitCoordApprox_diff {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable
      (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ)
      (cvmLimitProcess d) := by
  have hdiff : AEStronglyMeasurable
      (fun ω : CvMIndex d → ℝ => cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω)
      (cvmLimitProcess d) :=
    (aestronglyMeasurable_cvmLimitApproxLp μ K).sub
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => f)).comp_aestronglyMeasurable hdiff

/-- **The pointwise Cauchy–Schwarz bound.** -/
theorem cvmLimitCoordApprox_sq_le_pointwise (K : ℕ) (f : Lp ℝ 2 μ) (ω : CvMIndex d → ℝ) :
    ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ ^ 2 ≤
      ‖f‖ ^ 2 * ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm (cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω) f
  calc ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ ^ 2
      = |⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ * ‖f‖) ^ 2 := by gcongr
    _ = ‖f‖ ^ 2 * ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2 := by ring

/-- **Integrability of the squared projected difference**, via domination against
`integrable_sq_norm_cvmLimitApproxLp_sub_hat` and the pointwise Cauchy–Schwarz bound. -/
theorem integrable_sq_cvmLimitCoordApprox_diff {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (f : Lp ℝ 2 μ) :
    Integrable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ ^ 2)
      (cvmLimitProcess d) := by
  refine Integrable.mono' ((integrable_sq_norm_cvmLimitApproxLp_sub_hat μ (hd := hd) K).const_mul
    (‖f‖ ^ 2)) ((aestronglyMeasurable_cvmLimitCoordApprox_diff μ (hd := hd) K f).pow 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [mul_comm] using cvmLimitCoordApprox_sq_le_pointwise μ K f ω

/-- **The `L²`-projected bound.** For every `f : Lp ℝ 2 μ`,
`E|⟪A_K − Ĝ, f⟫|² ≤ ‖f‖²·d/4^K`, via Cauchy–Schwarz applied pointwise in `ω` then
integrated using the headline `L²` bound. -/
theorem cvmLimitCoordApprox_tendsto_L2 {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ)
    (f : Lp ℝ 2 μ) :
    ∫ ω : CvMIndex d → ℝ, ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ ^ 2
      ∂(cvmLimitProcess d) ≤ ‖f‖ ^ 2 * ((d : ℝ) / 4 ^ K) := by
  calc ∫ ω, ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ ^ 2 ∂(cvmLimitProcess d)
      ≤ ∫ ω, ‖f‖ ^ 2 * ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2
          ∂(cvmLimitProcess d) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
          ((integrable_sq_norm_cvmLimitApproxLp_sub_hat μ (hd := hd) K).const_mul _)
        exact Filter.Eventually.of_forall (cvmLimitCoordApprox_sq_le_pointwise μ K f)
    _ = ‖f‖ ^ 2 * ∫ ω, ‖cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω‖ ^ 2
          ∂(cvmLimitProcess d) := integral_const_mul _ _
    _ ≤ ‖f‖ ^ 2 * ((d : ℝ) / 4 ^ K) := by
        gcongr
        exact cvmLimitApproxLp_sub_hat_sq_integral_le μ (hd := hd) K

/-- **The projected `L¹` convergence.** `E|⟪A_K − Ĝ, f⟫| → 0` as `K → ∞`, via
Cauchy–Schwarz on `Ω` (`E|X| ≤ √(E[X²])`, via `abs_integral_mul_le_sqrt_mul_sqrt` with the
constant function `1`) applied to `cvmLimitCoordApprox_tendsto_L2`. -/
theorem cvmLimitCoordApprox_tendsto_L1 {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (f : Lp ℝ 2 μ) :
    Tendsto (fun K => ∫ ω : CvMIndex d → ℝ,
        |⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ| ∂(cvmLimitProcess d))
      atTop (𝓝 0) := by
  have hbound : ∀ K : ℕ, (∫ ω : CvMIndex d → ℝ,
      |⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ| ∂(cvmLimitProcess d)) ≤
      ‖f‖ * Real.sqrt ((d : ℝ) / 4 ^ K) := by
    intro K
    set X : (CvMIndex d → ℝ) → ℝ :=
      fun ω => ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ with hXdef
    have hX2 : Integrable (fun ω => X ω ^ 2) (cvmLimitProcess d) :=
      integrable_sq_cvmLimitCoordApprox_diff μ (hd := hd) K f
    have hXmem : MemLp X 2 (cvmLimitProcess d) :=
      (memLp_two_iff_integrable_sq (aestronglyMeasurable_cvmLimitCoordApprox_diff μ
        (hd := hd) K f)).mpr hX2
    have hXint : Integrable X (cvmLimitProcess d) := hXmem.integrable (by norm_num)
    have hXY : Integrable (fun ω => X ω * (1:ℝ)) (cvmLimitProcess d) := by simpa using hXint
    have hY2 : Integrable (fun _ω : CvMIndex d → ℝ => (1:ℝ) ^ 2) (cvmLimitProcess d) := by
      simpa using integrable_const (1:ℝ)
    have habsX2 : Integrable (fun ω => |X ω| ^ 2) (cvmLimitProcess d) := by
      simpa [sq_abs] using hX2
    have habsXY : Integrable (fun ω => |X ω| * (1:ℝ)) (cvmLimitProcess d) := by
      simpa [abs_mul] using hXY.abs
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := cvmLimitProcess d)
      (X := fun ω => |X ω|) (Y := fun _ => (1:ℝ)) habsX2 hY2 habsXY
    have hlhs_nonneg : 0 ≤ ∫ ω, |X ω| * (1:ℝ) ∂(cvmLimitProcess d) :=
      integral_nonneg (fun ω => mul_nonneg (abs_nonneg _) zero_le_one)
    rw [abs_of_nonneg hlhs_nonneg] at hcs
    simp only [mul_one] at hcs
    have hrhs_eq : Real.sqrt (∫ ω, |X ω| ^ 2 ∂(cvmLimitProcess d)) *
        Real.sqrt (∫ _ω : CvMIndex d → ℝ, (1:ℝ) ^ 2 ∂(cvmLimitProcess d)) =
        Real.sqrt (∫ ω, X ω ^ 2 ∂(cvmLimitProcess d)) := by
      simp [sq_abs, measure_univ]
    rw [hrhs_eq] at hcs
    refine hcs.trans ?_
    calc Real.sqrt (∫ ω, X ω ^ 2 ∂(cvmLimitProcess d))
        ≤ Real.sqrt (‖f‖ ^ 2 * ((d : ℝ) / 4 ^ K)) :=
          Real.sqrt_le_sqrt (cvmLimitCoordApprox_tendsto_L2 μ (hd := hd) K f)
      _ = ‖f‖ * Real.sqrt ((d : ℝ) / 4 ^ K) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg f)]
  exact squeeze_zero (fun K => integral_nonneg (fun ω => abs_nonneg _)) hbound
    (by
      have h4 : Tendsto (fun K : ℕ => (4 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsqrt : Tendsto (fun K : ℕ => Real.sqrt ((d : ℝ) / 4 ^ K)) atTop (𝓝 0) := by
        have heq : ∀ K : ℕ, (d : ℝ) / 4 ^ K = (d : ℝ) * (4 : ℝ)⁻¹ ^ K := by
          intro K; rw [inv_pow]; field_simp
        simp_rw [heq]
        have hlim := h4.const_mul (d : ℝ)
        rw [mul_zero] at hlim
        have hsq := (Real.continuous_sqrt.tendsto 0).comp hlim
        simpa only [Function.comp_def, Real.sqrt_zero] using hsq
      simpa using hsqrt.const_mul ‖f‖)

end SteinGate
