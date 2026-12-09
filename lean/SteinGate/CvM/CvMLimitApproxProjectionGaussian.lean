/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The arbitrary-`f` scalar projection is Gaussian, and its variance converges

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, joint
Gaussianity of the KL coordinates via Cramér–Wold. This file closes the scalar-projection
step for an *arbitrary* `f : Lp ℝ 2 μ` (not yet specialized to a finite linear combination
of eigenvectors — that assembly is deferred to a follow-up file), completing the two
remaining ingredients `CvMKLJointGaussian.lean`'s docstring identifies: (i) each finite-`K`
approximant's projection is *exactly* Gaussian, and (ii) its variance converges to the
target `⟪T_d f, f⟫`.

## Route

**Exact Gaussianity of `⟪A_K, f⟫`.** `cvmLimitApproxLp K G` is *by definition*
(`CvMLimitApproxLp.lean`'s `cvmLimitApproxCombine`) the finite sum `∑ a ∈ fixedNet d
(4^K), G(a) • ψ_{K,a}` of step functions `ψ_{K,a} := indicatorConstLp 2 … 1`. Taking the
inner product with `f` and using bilinearity turns `⟪A_K(G), f⟫` into the finite linear
combination `∑ a, c_{K,f}(a) · G(a)` with `c_{K,f}(a) := ⟪ψ_{K,a}, f⟫` — an *`L²`-level*
identity, entirely free of the raw-integral/Fubini bookkeeping `CvMKLCoordCovariance.lean`
needed for the covariance identity. `CvMLimitProcessLinearGaussian.
cvmLimitProcess_map_linear_combination_eq_gaussianReal` then applies immediately.

**Variance convergence.** Since `⟪A_K, f⟫` is exactly Gaussian with variance
`c_{K,f} ⬝ᵥ covMatrix (fixedNet d (4^K)) *ᵥ c_{K,f}`, and `mathlib`'s
`variance_id_gaussianReal`/`integral_id_gaussianReal` identify this variance with
`∫ (⟪A_K,f⟫)²` (mean zero), it suffices to show `∫(⟪A_K,f⟫)² → ∫(⟪Ĝ,f⟫)²` — which is a
generic consequence of `L²` convergence (`tendsto_integral_sq_of_tendsto_L2`, proved here
via a Cauchy–Schwarz expansion, no Riemann sums) applied to
`CvMLimitCoordApproxL2.cvmLimitCoordApprox_tendsto_L2`. The limit `∫(⟪Ĝ,f⟫)²` is exactly
`⟪cvmCovOperator μ f, f⟫` by `CvMKLCoordCovariance.cvmLimitHatCoord_cov_eq_inner` (`u = v =
f`), the already-closed covariance identity.

## What this closes

* **`cvmLimitApproxLp_eq_sum`**, **`cvmLimitApproxCoord_eq_linearCombination`** — the
  `L²`-level linear-combination identity for `⟪A_K, f⟫`.
* **`cvmLimitApproxCoord_map_eq_gaussianReal`** — `⟪A_K, f⟫` is exactly Gaussian, for every
  `K` and `f`.
* **`tendsto_integral_sq_of_tendsto_L2`** — a reusable `L²`-continuity-of-second-moment
  lemma.
* **`cvmLimitApproxCoord_variance_tendsto`** — the variance of `⟪A_K, f⟫` converges to
  `⟪cvmCovOperator μ f, f⟫`.
* **`cvmLimitHatCoord_map_eq_gaussianReal`** — **the headline result**: `⟪Ĝ, f⟫` is
  exactly Gaussian, `gaussianReal 0 ⟪cvmCovOperator μ f, f⟫.toNNReal`, for every
  `f : Lp ℝ 2 μ`, via `GaussianL2Limit.gaussianReal_of_tendsto_L1`.

## What remains open

Specializing `f` to a finite linear combination `∑ᵢ tᵢeᵢ` of KL eigenvectors, simplifying
the variance via the eigenvalue equation and orthonormality, and assembling the joint law
of a finite tuple of KL coordinates via the static Cramér–Wold device
(`CvMKLJointGaussian.law_eq_multivariateGaussian_of_forall_map_inner`) is deferred to
`CvMKLJointGaussianFinal.lean` (not started in this file).
-/
import Mathlib
import SteinGate.CvM.CvMLimitCoordApproxL2
import SteinGate.CvM.CvMLimitProcessLinearGaussian
import SteinGate.CvM.GaussianL2Limit

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace Matrix

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **The finite-range expansion, restated for direct reuse.** `cvmLimitApproxLp K G` is
literally the finite sum of step functions its definition (`cvmLimitApproxCombine`)
builds. -/
theorem cvmLimitApproxLp_eq_sum (K : ℕ) (G : CvMIndex d → ℝ) :
    cvmLimitApproxLp μ K G =
      ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
        G (a : CvMIndex d) •
          indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
            (measure_ne_top μ _) (1 : ℝ) :=
  rfl

/-- **The `K`-level projection coefficients**: `c_{K,f}(a) = ⟪ψ_{K,a}, f⟫` for the
level-`K` net's step functions `ψ_{K,a}`. -/
noncomputable def cvmApproxCoeff (K : ℕ) (f : Lp ℝ 2 μ) :
    (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ :=
  fun a => ⟪indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
    (measure_ne_top μ _) (1 : ℝ), f⟫_ℝ

/-- **The `L²`-level linear-combination identity.** `⟪A_K(G), f⟫ = ∑ a, c_{K,f}(a)·G(a)`,
by bilinearity of the inner product applied to `cvmLimitApproxLp_eq_sum` — no raw
integrals or Fubini bookkeeping. -/
theorem cvmLimitApproxCoord_eq_linearCombination (K : ℕ) (f : Lp ℝ 2 μ)
    (G : CvMIndex d → ℝ) :
    ⟪cvmLimitApproxLp μ K G, f⟫_ℝ =
      ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
        cvmApproxCoeff μ K f a * G (a : CvMIndex d) := by
  rw [cvmLimitApproxLp_eq_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, cvmApproxCoeff]
  ring

/-- **Measurability of `ω ↦ ⟪A_K(ω), f⟫` in `ω`.** Via the linear-combination identity,
this is a finite sum of coordinate evaluations. -/
theorem measurable_cvmLimitApproxCoord (K : ℕ) (f : Lp ℝ 2 μ) :
    Measurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) := by
  have heq : (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) =
      fun ω => ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
        cvmApproxCoeff μ K f a * ω (a : CvMIndex d) :=
    funext (cvmLimitApproxCoord_eq_linearCombination μ K f)
  rw [heq]
  fun_prop

/-- **`⟪A_K, f⟫` is exactly Gaussian.** Immediate from
`cvmLimitProcess_map_linear_combination_eq_gaussianReal` once `⟪A_K,f⟫` is identified as
the finite linear combination with coefficients `cvmApproxCoeff μ K f`. -/
theorem cvmLimitApproxCoord_map_eq_gaussianReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (f : Lp ℝ 2 μ) :
    (cvmLimitProcess d).map (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) =
      gaussianReal 0 (cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
        cvmApproxCoeff μ K f).toNNReal := by
  rw [funext (cvmLimitApproxCoord_eq_linearCombination μ K f)]
  exact cvmLimitProcess_map_linear_combination_eq_gaussianReal
    (fixedNet d (4 ^ K)) (cvmApproxCoeff μ K f)

/-- **`⟪A_K, f⟫` is `MemLp 2`**, transported from `gaussianReal`'s own second moment via
`cvmLimitApproxCoord_map_eq_gaussianReal` — the same technique
`cvmLimitProcess_memLp_eval` uses for a single coordinate. -/
theorem memLp_cvmLimitApproxCoord {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) (f : Lp ℝ 2 μ) :
    MemLp (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) 2 (cvmLimitProcess d) := by
  have hiff := memLp_map_measure_iff (p := 2) (μ := cvmLimitProcess d)
    (f := fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) (g := id)
    aestronglyMeasurable_id (measurable_cvmLimitApproxCoord μ K f).aemeasurable
  rw [show (id ∘ (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ)) =
    (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) from rfl] at hiff
  apply hiff.mp
  rw [cvmLimitApproxCoord_map_eq_gaussianReal μ (hd := hd) K f]
  exact IsGaussian.memLp_two_id

/-- **The second-moment identity.** `∫(⟪A_K,f⟫)² = c_{K,f} ⬝ᵥ covMatrix (fixedNet …) *ᵥ
c_{K,f}` — mean zero (`gaussianReal`'s own mean) forces the second moment to equal the
Gaussian variance. -/
theorem integral_sq_cvmLimitApproxCoord_eq_coeff {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (f : Lp ℝ 2 μ) :
    ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d) =
      cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ cvmApproxCoeff μ K f := by
  have hnonneg : (0 : ℝ) ≤ cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
      cvmApproxCoeff μ K f := by
    have := (covMatrix_posSemidef (fixedNet d (4 ^ K))).dotProduct_mulVec_nonneg
      (cvmApproxCoeff μ K f)
    simpa using this
  set v : ℝ≥0 := (cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
    cvmApproxCoeff μ K f).toNNReal with hvdef
  have hcast : (v : ℝ) = cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
      cvmApproxCoeff μ K f := by rw [hvdef]; exact Real.coe_toNNReal _ hnonneg
  have hmap := cvmLimitApproxCoord_map_eq_gaussianReal μ (hd := hd) K f
  have hmeas := measurable_cvmLimitApproxCoord μ K f
  have hgmeas : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
      ((cvmLimitProcess d).map (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ)) := by
    fun_prop
  have hstep : ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d) =
      ∫ x : ℝ, x ^ 2 ∂((cvmLimitProcess d).map (fun ω => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ)) :=
    (integral_map hmeas.aemeasurable hgmeas).symm
  rw [hstep, hmap, ← hcast, Real.toNNReal_coe]
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  have hmean : ∫ x, x ∂(gaussianReal 0 v) = (0 : ℝ) := integral_id_gaussianReal
  rw [variance_eq_sub IsGaussian.memLp_two_id] at hvar
  simp only [Pi.pow_apply, id_eq] at hvar hmean
  rw [hmean] at hvar
  nlinarith [hvar]

/-- **A reusable `L²`-continuity-of-second-moment lemma.** If `Y n → Yinf` in `L²`
(`∫(Y n - Yinf)² → 0`), and both `(Y n)²` and `(Yinf)²` are integrable, then `∫(Y n)² →
∫(Yinf)²`. Proved via the algebraic identity `∫Yₙ² - ∫Yinf² = ∫(Yₙ-Yinf)² + 2∫(Yₙ-Yinf)Yinf`, the
second term controlled by Cauchy–Schwarz. -/
theorem tendsto_integral_sq_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (Yinf : Ω → ℝ)
    (hYm : ∀ n, AEStronglyMeasurable (Y n) P) (hYinfm : AEStronglyMeasurable Yinf P)
    (hY2 : ∀ n, Integrable (fun ω => Y n ω ^ 2) P) (hYinf2 : Integrable (fun ω => Yinf ω ^ 2) P)
    (hL2 : Tendsto (fun n => ∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (Y n ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (Yinf ω) ^ 2 ∂P)) := by
  have hUint : ∀ n, Integrable (fun ω => (Y n ω - Yinf ω) ^ 2) P := by
    intro n
    have hbdd : ∀ ω, |Y n ω - Yinf ω| ^ 2 ≤ 2 * Y n ω ^ 2 + 2 * Yinf ω ^ 2 := by
      intro ω; rw [sq_abs]; nlinarith [sq_nonneg (Y n ω + Yinf ω)]
    refine Integrable.mono' (((hY2 n).add hYinf2).const_mul 2)
      (((hYm n).sub hYinfm).pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (Y n ω - Yinf ω) ^ 2 = |Y n ω - Yinf ω| ^ 2 := (sq_abs _).symm
      _ ≤ 2 * (Y n ω ^ 2 + Yinf ω ^ 2) := by linarith [hbdd ω]
      _ = 2 * (Y n ω ^ 2 + Yinf ω ^ 2) := rfl
  have hUYinfint : ∀ n, Integrable (fun ω => (Y n ω - Yinf ω) * Yinf ω) P := fun n =>
    Integrable.mono' (((hUint n).add hYinf2).const_mul 2) (((hYm n).sub hYinfm).mul hYinfm)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := two_mul_le_add_sq (|Y n ω - Yinf ω|) (|Yinf ω|)
        rw [sq_abs, sq_abs] at h1
        simp only [Pi.add_apply]
        nlinarith [h1, sq_nonneg (Y n ω - Yinf ω), sq_nonneg (Yinf ω)])
  have hexpand : ∀ n, ∫ ω, (Y n ω) ^ 2 ∂P =
      ∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P + 2 * ∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P + ∫ ω, (Yinf ω) ^ 2 ∂P := by
    intro n
    have hptwise : (fun ω => (Y n ω) ^ 2) =ᵐ[P] fun ω =>
        (Y n ω - Yinf ω) ^ 2 + 2 * ((Y n ω - Yinf ω) * Yinf ω) + (Yinf ω) ^ 2 := by
      filter_upwards with ω; ring
    rw [integral_congr_ae hptwise]
    calc ∫ ω, ((Y n ω - Yinf ω) ^ 2 + 2 * ((Y n ω - Yinf ω) * Yinf ω) + (Yinf ω) ^ 2) ∂P
        = ∫ ω, ((Y n ω - Yinf ω) ^ 2 + 2 * ((Y n ω - Yinf ω) * Yinf ω)) ∂P +
            ∫ ω, (Yinf ω) ^ 2 ∂P :=
          integral_add ((hUint n).add ((hUYinfint n).const_mul 2)) hYinf2
      _ = (∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P + ∫ ω, 2 * ((Y n ω - Yinf ω) * Yinf ω) ∂P) +
            ∫ ω, (Yinf ω) ^ 2 ∂P := by
          rw [integral_add (hUint n) ((hUYinfint n).const_mul 2)]
      _ = ∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P + 2 * ∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P +
            ∫ ω, (Yinf ω) ^ 2 ∂P := by
          rw [integral_const_mul]
  have hcs : ∀ n, |∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P| ≤
      Real.sqrt (∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Yinf ω) ^ 2 ∂P) := by
    intro n
    have := abs_integral_mul_le_sqrt_mul_sqrt (μ := P) (X := fun ω => Y n ω - Yinf ω)
      (Y := Yinf) (hUint n) hYinf2 (hUYinfint n)
    simpa using this
  have hcross : Tendsto (fun n => ∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P) atTop (𝓝 0) := by
    have hsqrt0 : Tendsto (fun n => Real.sqrt (∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hL2
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    have hbound : Tendsto (fun n => Real.sqrt (∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω, (Yinf ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have := hsqrt0.mul_const (Real.sqrt (∫ ω, (Yinf ω) ^ 2 ∂P))
      simpa using this
    have habs0 : Tendsto (fun n => |∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) hcs hbound
    exact tendsto_zero_iff_abs_tendsto_zero _ |>.mpr habs0
  have := ((hL2.add (hcross.const_mul 2)).add tendsto_const_nhds :
    Tendsto (fun n => ∫ ω, (Y n ω - Yinf ω) ^ 2 ∂P + 2 * ∫ ω, (Y n ω - Yinf ω) * Yinf ω ∂P +
      ∫ ω, (Yinf ω) ^ 2 ∂P) atTop (𝓝 (0 + 2 * 0 + ∫ ω, (Yinf ω) ^ 2 ∂P)))
  simp only [zero_add, mul_zero] at this
  exact (Filter.tendsto_congr hexpand).mpr this

/-- **`Y_K` (`= ⟪A_K, f⟫`) converges to `Yinf` (`= ⟪Ĝ, f⟫`) in `L²`**, i.e. `∫(Y_K -
Yinf)² → 0`, via `squeeze_zero` applied to `cvmLimitCoordApprox_tendsto_L2`'s bound. -/
theorem cvmLimitCoordApprox_tendsto_L2_zero {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (f : Lp ℝ 2 μ) :
    Tendsto (fun K => ∫ ω : CvMIndex d → ℝ,
        (⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun K => integral_nonneg (fun ω => sq_nonneg _))
    (fun K => cvmLimitCoordApprox_tendsto_L2 μ (hd := hd) K f) ?_
  have h4 : Tendsto (fun K : ℕ => (4 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : ∀ K : ℕ, (d : ℝ) / 4 ^ K = (d : ℝ) * (4 : ℝ)⁻¹ ^ K := by
    intro K; rw [inv_pow]; field_simp
  simp_rw [heq]
  have hlim := h4.const_mul (d : ℝ)
  rw [mul_zero] at hlim
  have := hlim.const_mul (‖f‖ ^ 2)
  simpa [mul_comm, mul_left_comm] using this

/-- **`⟪Ĝ, f⟫` is `MemLp 2`** — established independently of its (still-unknown) law, via
domination at the fixed level `K = 0`: `Yinf = A_0 - (A_0 - Yinf)`, so `Yinf² ≤ 2A_0² +
2(A_0-Yinf)²`, both dominating terms already integrable. -/
theorem memLp_cvmLimitHatCoord {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (f : Lp ℝ 2 μ) :
    MemLp (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ) 2 (cvmLimitProcess d) := by
  have hmeas : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ)
      (cvmLimitProcess d) :=
    (continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => f)).comp_aestronglyMeasurable
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))
  rw [memLp_two_iff_integrable_sq hmeas]
  have hA0 : Integrable (fun ω : CvMIndex d → ℝ => (⟪cvmLimitApproxLp μ 0 ω, f⟫_ℝ) ^ 2)
      (cvmLimitProcess d) := (memLp_cvmLimitApproxCoord μ (hd := hd) 0 f).integrable_sq
  have hDiff0 : Integrable (fun ω : CvMIndex d → ℝ =>
      (⟪cvmLimitApproxLp μ 0 ω - cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2) (cvmLimitProcess d) :=
    integrable_sq_cvmLimitCoordApprox_diff μ (hd := hd) 0 f
  have hmeasSq : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ ^ 2)
      (cvmLimitProcess d) := hmeas.pow 2
  refine Integrable.mono' ((hA0.add hDiff0).const_mul 2) hmeasSq
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hrw : ⟪cvmLimitHatLp μ ω, f⟫_ℝ =
      ⟪cvmLimitApproxLp μ 0 ω, f⟫_ℝ - ⟪cvmLimitApproxLp μ 0 ω - cvmLimitHatLp μ ω, f⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hrw]
  set x := ⟪cvmLimitApproxLp μ 0 ω, f⟫_ℝ
  set y := ⟪cvmLimitApproxLp μ 0 ω - cvmLimitHatLp μ ω, f⟫_ℝ
  have hring : 2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2 = (x + y) ^ 2 := by ring
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x + y), hring]

/-- **The variance of `⟪A_K, f⟫` converges to `⟪cvmCovOperator μ f, f⟫`** — combining the
exact second-moment identity, the `L²`-continuity lemma, `cvmLimitCoordApprox_tendsto_L2_zero`,
and the already-closed covariance identity `cvmLimitHatCoord_cov_eq_inner`. -/
theorem cvmLimitApproxCoord_variance_tendsto {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (f : Lp ℝ 2 μ) :
    Tendsto (fun K => cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
      cvmApproxCoeff μ K f) atTop (𝓝 ⟪cvmCovOperator μ f, f⟫_ℝ) := by
  have hL2eq : ∀ K, ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω, f⟫_ℝ -
      ⟪cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d) =
      ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2
        ∂(cvmLimitProcess d) := by
    intro K
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [inner_sub_left]
  have hL2 : Tendsto (fun K => ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω, f⟫_ℝ -
      ⟪cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d)) atTop (𝓝 0) := by
    simp_rw [hL2eq]
    exact cvmLimitCoordApprox_tendsto_L2_zero μ (hd := hd) f
  have hYm : ∀ K, AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ)
      (cvmLimitProcess d) := fun K => (measurable_cvmLimitApproxCoord μ K f).aestronglyMeasurable
  have hYinfm : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ)
      (cvmLimitProcess d) :=
    (continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => f)).comp_aestronglyMeasurable
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))
  have htendsto := tendsto_integral_sq_of_tendsto_L2 (cvmLimitProcess d)
    (fun K ω => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) (fun ω => ⟪cvmLimitHatLp μ ω, f⟫_ℝ)
    hYm hYinfm (fun K => (memLp_cvmLimitApproxCoord μ (hd := hd) K f).integrable_sq)
    (memLp_cvmLimitHatCoord μ (hd := hd) f).integrable_sq hL2
  have heq1 : ∀ K, ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) ^ 2
      ∂(cvmLimitProcess d) = cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
        cvmApproxCoeff μ K f := fun K => integral_sq_cvmLimitApproxCoord_eq_coeff μ (hd := hd) K f
  have heq2 : ∫ ω : CvMIndex d → ℝ, (⟪cvmLimitHatLp μ ω, f⟫_ℝ) ^ 2 ∂(cvmLimitProcess d) =
      ⟪cvmCovOperator μ f, f⟫_ℝ := by
    have := cvmLimitHatCoord_cov_eq_inner μ (hd := hd) f f
    simpa [sq] using this
  simp_rw [heq1] at htendsto
  rwa [heq2] at htendsto

/-- **The headline result: `⟪Ĝ, f⟫` is exactly Gaussian**, for every `f : Lp ℝ 2 μ`.
Assembled from `cvmLimitApproxCoord_map_eq_gaussianReal` (exact law of the finite-`K`
approximants), `cvmLimitCoordApprox_tendsto_L1` (the projected `L¹` convergence), and
`cvmLimitApproxCoord_variance_tendsto` (variance convergence), via
`GaussianL2Limit.gaussianReal_of_tendsto_L1`. -/
theorem cvmLimitHatCoord_map_eq_gaussianReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (f : Lp ℝ 2 μ) :
    (cvmLimitProcess d).map (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ) =
      gaussianReal 0 (⟪cvmCovOperator μ f, f⟫_ℝ).toNNReal := by
  have hXm : ∀ K, AEMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ)
      (cvmLimitProcess d) := fun K => (measurable_cvmLimitApproxCoord μ K f).aemeasurable
  have hYm : AEMeasurable (fun ω : CvMIndex d → ℝ => ⟪cvmLimitHatLp μ ω, f⟫_ℝ)
      (cvmLimitProcess d) :=
    ((continuous_id.inner (continuous_const : Continuous fun _ : Lp ℝ 2 μ => f)).comp_aestronglyMeasurable
      (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))).aemeasurable
  have hint : ∀ K, Integrable (fun ω : CvMIndex d → ℝ =>
      ⟪cvmLimitHatLp μ ω, f⟫_ℝ - ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) (cvmLimitProcess d) := by
    intro K
    have hXint : Integrable (fun ω : CvMIndex d → ℝ =>
        ⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ) (cvmLimitProcess d) :=
      (memLp_two_iff_integrable_sq (aestronglyMeasurable_cvmLimitCoordApprox_diff μ
        (hd := hd) K f)).mpr (integrable_sq_cvmLimitCoordApprox_diff μ (hd := hd) K f)
        |>.integrable (by norm_num)
    refine hXint.neg.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.neg_apply, inner_sub_left]; ring
  have hσ : Tendsto (fun K => (cvmApproxCoeff μ K f ⬝ᵥ covMatrix (fixedNet d (4 ^ K)) *ᵥ
      cvmApproxCoeff μ K f).toNNReal) atTop (𝓝 (⟪cvmCovOperator μ f, f⟫_ℝ).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp (cvmLimitApproxCoord_variance_tendsto μ (hd := hd) f)
  have hL1 : Tendsto (fun K => ∫ ω : CvMIndex d → ℝ,
      |⟪cvmLimitHatLp μ ω, f⟫_ℝ - ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ| ∂(cvmLimitProcess d))
      atTop (𝓝 0) := by
    have heq : ∀ K, ∫ ω : CvMIndex d → ℝ,
        |⟪cvmLimitHatLp μ ω, f⟫_ℝ - ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ| ∂(cvmLimitProcess d) =
        ∫ ω : CvMIndex d → ℝ, |⟪cvmLimitApproxLp μ K ω - cvmLimitHatLp μ ω, f⟫_ℝ|
          ∂(cvmLimitProcess d) := by
      intro K
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [inner_sub_left]
      rw [abs_sub_comm]
    simp_rw [heq]
    exact cvmLimitCoordApprox_tendsto_L1 μ (hd := hd) f
  exact gaussianReal_of_tendsto_L1 (cvmLimitProcess d)
    (fun K ω => ⟪cvmLimitApproxLp μ K ω, f⟫_ℝ) (fun ω => ⟪cvmLimitHatLp μ ω, f⟫_ℝ)
    hXm hYm hint _ _ hσ (fun K => cvmLimitApproxCoord_map_eq_gaussianReal μ (hd := hd) K f) hL1

end SteinGate
