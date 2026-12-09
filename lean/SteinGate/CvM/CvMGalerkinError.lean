/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The certified continuum error `E|Q_d − Q_{d,K}| ≤ 2√(d/4^K)` (Galerkin/Nystrom, Phase 4)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12 (certified
finite-rank spectral approximation), Phase 4. Phase 3 (`CvMGalerkinDiagonalization.lean`)
certified `Q_{d,K}`'s own law; this file certifies how close `Q_{d,K}` is to the continuum
statistic `Q_d := cvmLimitQ(ν_d, Ĝ)`, in `L¹`, and converts that into a Markov tail bound.

## Route

`E‖Ĝ − A_K‖² ≤ d/4^K` (`cvmLimitApproxLp_sub_hat_sq_integral_le`, already closed) is the
one continuum-approximation fact this file imports as a black box. Two moment bounds close
the rest: `E‖A_K‖² ≤ 1` (`integral_cvmGalerkinQuadratic_le_one`, from the exact finite-rank
identity, `CvMCov_abs_le_one`, and the weight partition `Σ_a w_{K,a} = 1`,
`sum_cvmGalerkinWeight_eq_one`) and `E‖Ĝ‖² ≤ 1` (`integral_cvmLimitHatLp_norm_sq_le_one`,
transported from the `ℝ≥0∞`-valued Tonelli trace bound `cvmLimitQENNReal_lintegral_le_one`
already closed elsewhere). The pointwise algebraic identity
`‖Ĝ‖² − ‖A_K‖² = (‖Ĝ‖ − ‖A_K‖)(‖Ĝ‖ + ‖A_K‖)`, combined with the reverse triangle inequality
`|‖Ĝ‖ − ‖A_K‖| ≤ ‖Ĝ − A_K‖`, gives `|‖Ĝ‖² − ‖A_K‖²| ≤ ‖Ĝ − A_K‖·(‖Ĝ‖ + ‖A_K‖)`; this
project's own Cauchy–Schwarz-by-discriminant lemma
(`abs_integral_mul_le_sqrt_mul_sqrt`, `VarianceScaledMixingCovariance.lean`) then gives

`E|Q_d − Q_{d,K}| ≤ √(E‖Ĝ − A_K‖²)·√(E(‖Ĝ‖ + ‖A_K‖)²) ≤ √(d/4^K)·√(2·1 + 2·1) = 2√(d/4^K)`,

using `(a+b)² ≤ 2a² + 2b²` for the second factor. `mul_meas_ge_le_integral_of_nonneg`
(ordinary single-sided Markov, already used repeatedly elsewhere in this project) then
converts the `L¹` bound into the tail bound `ρ_{K,η} := P(|Q_d − Q_{d,K}| ≥ η) ≤
2√(d/4^K)/η` for any `η > 0`.

## What this closes

* `cvmLimitProcess_integral_eval_sq`, `sum_cvmGalerkinWeight_eq_one` — small supporting
  facts (a coordinate's second moment, the weight partition) not previously packaged.
* `integral_cvmGalerkinQuadratic_le_one`, `integral_cvmLimitHatLp_norm_sq_le_one` — the two
  second-moment bounds `E‖A_K‖² ≤ 1`, `E‖Ĝ‖² ≤ 1`.
* **`integral_abs_cvmLimitQ_sub_galerkinQuadratic_le`** — **the headline `L¹` bound**
  `E|Q_d − Q_{d,K}| ≤ 2√(d/4^K)`.
* `integrable_cvmLimitQ`, `integrable_abs_cvmLimitQ_sub_galerkinQuadratic` — the
  integrability certificates the Markov step needs.
* **`measureReal_abs_cvmLimitQ_sub_galerkinQuadratic_ge_le`** — **the tail bound**
  `ρ_{K,η} ≤ 2√(d/4^K)/η`.

## What remains open

Phase 5 (the certified critical-value enclosure, via the coupling this tail bound supplies)
is a separate file, not started here.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinDiagonalization
import SteinGate.CvM.CvMLimitCoordApproxL2
import SteinGate.CvM.CvMLimitQENNRealFiniteness
import SteinGate.CvM.CvMLimitHatMemLp
import SteinGate.CvM.VarianceScaledMixingCovariance
import SteinGate.CvM.CvMKLWeightedChiSquare
import SteinGate.CvM.CvMLimitQuadraticConvergence

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ}

/-- `E[(ω j)²] = CvMCov j j` — the second moment of a `cvmLimitProcess d` coordinate. -/
theorem cvmLimitProcess_integral_eval_sq [Nonempty (CvMIndex d)] (j : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, (ω j) ^ 2 ∂(cvmLimitProcess d) = CvMCov j j := by
  have hcov := cvmLimitProcess_covariance_eval j j
  rw [covariance_self (measurable_pi_apply j).aestronglyMeasurable.aemeasurable] at hcov
  rw [variance_eq_sub (cvmLimitProcess_memLp_eval j), cvmLimitProcess_integral_eval j] at hcov
  simpa using hcov

/-- The level-`K` Nystrom cell weights partition the whole space: `Σ_a w_{K,a} = 1`. -/
theorem sum_cvmGalerkinWeight_eq_one [Nonempty (CvMIndex d)]
    (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ] (K : ℕ) :
    ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), cvmGalerkinWeight μ K (a : CvMIndex d) = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) =>
        {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)})) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro j hja hjb
    simp only [Set.mem_ofPred_eq] at hja hjb
    exact hab (Subtype.ext (hja ▸ hjb))
  have hmeas : ∀ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
      MeasurableSet {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)} :=
    fun a => measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d)
  have hunion : (⋃ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
      {j : CvMIndex d | fixedRound (4 ^ K) j = (a : CvMIndex d)}) = Set.univ := by
    ext j
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨⟨fixedRound (4 ^ K) j, fixedRound_mem_fixedNet (4 ^ K) j⟩, rfl⟩
  have hkey := measureReal_iUnion_fintype (μ := μ) hdisj hmeas
  rw [hunion] at hkey
  unfold cvmGalerkinWeight
  rw [← hkey]
  simp [Measure.real, measure_univ]

/-- **`E‖A_K‖² ≤ 1`.** The exact finite-rank identity plus `CvMCov_abs_le_one` and the
weight partition `Σ_a w_{K,a} = 1`. -/
theorem integral_cvmGalerkinQuadratic_le_one {hd : 1 ≤ d} [Nonempty (CvMIndex d)] (K : ℕ) :
    ∫ ω : CvMIndex d → ℝ, cvmGalerkinQuadratic (cvmIndexMeasure d) K ω ∂(cvmLimitProcess d) ≤ 1 := by
  unfold cvmGalerkinQuadratic
  have hintegrable : ∀ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)), Integrable
      (fun ω : CvMIndex d → ℝ =>
        cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) * ω (a : CvMIndex d) ^ 2)
      (cvmLimitProcess d) :=
    fun a => ((cvmLimitProcess_memLp_eval (a : CvMIndex d)).integrable_sq).const_mul _
  rw [integral_finsetSum _ (fun a _ => hintegrable a)]
  have hterm : ∀ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
      ∫ ω : CvMIndex d → ℝ,
          cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) * ω (a : CvMIndex d) ^ 2
        ∂(cvmLimitProcess d)
        = cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) *
          CvMCov (a : CvMIndex d) (a : CvMIndex d) := by
    intro a
    rw [integral_const_mul, cvmLimitProcess_integral_eval_sq]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  calc ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
        cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) *
          CvMCov (a : CvMIndex d) (a : CvMIndex d)
      ≤ ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
          cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) * 1 := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (le_of_abs_le (CvMCov_abs_le_one _ _))
          (cvmGalerkinWeight_nonneg _ _ _)
    _ = ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
          cvmGalerkinWeight (cvmIndexMeasure d) K (a : CvMIndex d) := by simp
    _ = 1 := sum_cvmGalerkinWeight_eq_one (cvmIndexMeasure d) K

/-- **`E‖Ĝ‖² ≤ 1`.** Via the `ℝ≥0∞`-valued Tonelli trace bound
`cvmLimitQENNReal_lintegral_le_one`, transported to the real-valued packaged norm. -/
theorem integral_cvmLimitHatLp_norm_sq_le_one {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∫ ω : CvMIndex d → ℝ, ‖cvmLimitHatLp (cvmIndexMeasure d) ω‖ ^ 2 ∂(cvmLimitProcess d) ≤ 1 := by
  have hint : Integrable (fun ω : CvMIndex d → ℝ => ‖cvmLimitHatLp (cvmIndexMeasure d) ω‖ ^ 2)
      (cvmLimitProcess d) := integrable_cvmLimitHatLp_norm_sq (cvmIndexMeasure d) (hd := hd)
  have hnn : ∀ᵐ ω ∂(cvmLimitProcess d), 0 ≤ ‖cvmLimitHatLp (cvmIndexMeasure d) ω‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω => sq_nonneg _
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hae : (fun ω : CvMIndex d → ℝ =>
        ENNReal.ofReal (‖cvmLimitHatLp (cvmIndexMeasure d) ω‖ ^ 2))
      =ᵐ[cvmLimitProcess d] cvmLimitQENNReal (cvmIndexMeasure d) := by
    filter_upwards [cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd,
        cvmLimitHatMeas_memLp_two (μ := cvmIndexMeasure d) (hd := hd)] with ω hω hmemLp
    rw [← hω]
    unfold cvmLimitQENNReal cvmLimitQ
    exact ofReal_integral_eq_lintegral_ofReal hmemLp.integrable_sq
      (Filter.Eventually.of_forall fun j => sq_nonneg _)
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (‖cvmLimitHatLp (cvmIndexMeasure d) ω‖ ^ 2)
      ∂(cvmLimitProcess d) ≤ 1 := by
    rw [lintegral_congr_ae hae]
    exact cvmLimitQENNReal_lintegral_le_one (hd := hd) (cvmIndexMeasure d)
  rw [← hofReal] at hlintegral_le
  exact (ENNReal.ofReal_le_one).mp hlintegral_le

private theorem integrable_mul_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X Y : Ω → ℝ} (hXm : AEStronglyMeasurable X ν) (hYm : AEStronglyMeasurable Y ν)
    (hX2 : Integrable (fun ω => X ω ^ 2) ν) (hY2 : Integrable (fun ω => Y ω ^ 2) ν) :
    Integrable (fun ω => X ω * Y ω) ν := by
  apply Integrable.mono' (hX2.add hY2) (hXm.mul hYm)
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have hab : |X ω| * |Y ω| ≤ X ω ^ 2 + Y ω ^ 2 := by
    nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)]
  calc |X ω * Y ω| = |X ω| * |Y ω| := abs_mul _ _
    _ ≤ X ω ^ 2 + Y ω ^ 2 := hab

/-- **The `L¹` error bound**: `E|Q_d − Q_{d,K}| ≤ 2√(d/4^K)`, via Cauchy–Schwarz applied to
`‖Ĝ − A_K‖·(‖Ĝ‖ + ‖A_K‖)`, using `E‖Ĝ − A_K‖² ≤ d/4^K` and `E‖Ĝ‖², E‖A_K‖² ≤ 1`. -/
theorem integral_abs_cvmLimitQ_sub_galerkinQuadratic_le {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) :
    ∫ ω : CvMIndex d → ℝ,
        |cvmLimitQ (cvmIndexMeasure d) ω - cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|
      ∂(cvmLimitProcess d) ≤ 2 * Real.sqrt ((d : ℝ) / 4 ^ K) := by
  set μ := cvmIndexMeasure d
  set P := cvmLimitProcess d
  set Ghat : (CvMIndex d → ℝ) → Lp ℝ 2 μ := cvmLimitHatLp μ with hGhatdef
  set AK : (CvMIndex d → ℝ) → Lp ℝ 2 μ := cvmLimitApproxLp μ K with hAKdef
  set X : (CvMIndex d → ℝ) → ℝ := fun ω => ‖Ghat ω - AK ω‖ with hXdef
  set Y : (CvMIndex d → ℝ) → ℝ := fun ω => ‖Ghat ω‖ + ‖AK ω‖ with hYdef
  have hXmeas : AEStronglyMeasurable X P :=
    ((aestronglyMeasurable_cvmLimitHatLp μ (hd := hd)).sub
      (aestronglyMeasurable_cvmLimitApproxLp μ K)).norm
  have hYmeas : AEStronglyMeasurable Y P :=
    (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd)).norm.add
      (aestronglyMeasurable_cvmLimitApproxLp μ K).norm
  have hX2 : Integrable (fun ω => X ω ^ 2) P := by
    have := integrable_sq_norm_cvmLimitApproxLp_sub_hat μ (hd := hd) K
    simpa [hXdef, norm_sub_rev] using this
  have hX2_le : ∫ ω, X ω ^ 2 ∂P ≤ (d : ℝ) / 4 ^ K := by
    have := cvmLimitApproxLp_sub_hat_sq_integral_le μ (hd := hd) K
    simpa [hXdef, norm_sub_rev] using this
  have hGhat2 : Integrable (fun ω => ‖Ghat ω‖ ^ 2) P :=
    integrable_cvmLimitHatLp_norm_sq μ (hd := hd)
  have hGhat2_le : ∫ ω, ‖Ghat ω‖ ^ 2 ∂P ≤ 1 := integral_cvmLimitHatLp_norm_sq_le_one (hd := hd)
  have hAK2eq : ∀ ω, ‖AK ω‖ ^ 2 = cvmGalerkinQuadratic μ K ω := fun ω =>
    cvmLimitApproxLp_norm_sq_eq_galerkinQuadratic μ K ω
  have hAK2 : Integrable (fun ω => ‖AK ω‖ ^ 2) P := by
    simpa [hAK2eq] using integrable_cvmGalerkinQuadratic μ (hd := hd) K
  have hAK2_le : ∫ ω, ‖AK ω‖ ^ 2 ∂P ≤ 1 := by
    simpa [hAK2eq] using integral_cvmGalerkinQuadratic_le_one (hd := hd) K
  have hY2dom : Integrable (fun ω => 2 * ‖Ghat ω‖ ^ 2 + 2 * ‖AK ω‖ ^ 2) P :=
    (hGhat2.const_mul 2).add (hAK2.const_mul 2)
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := by
    apply Integrable.mono' hY2dom (hYmeas.pow 2)
    filter_upwards with ω
    show ‖Y ω ^ 2‖ ≤ 2 * ‖Ghat ω‖ ^ 2 + 2 * ‖AK ω‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hYdef]
    nlinarith [sq_nonneg (‖Ghat ω‖ - ‖AK ω‖)]
  have hY2_le : ∫ ω, Y ω ^ 2 ∂P ≤ 4 := by
    calc ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, (2 * ‖Ghat ω‖ ^ 2 + 2 * ‖AK ω‖ ^ 2) ∂P := by
          refine integral_mono_of_nonneg (f := fun ω => Y ω ^ 2)
            (g := fun ω => 2 * ‖Ghat ω‖ ^ 2 + 2 * ‖AK ω‖ ^ 2)
            (Filter.Eventually.of_forall fun ω => sq_nonneg (Y ω)) hY2dom ?_
          filter_upwards with ω
          rw [hYdef]
          nlinarith [sq_nonneg (‖Ghat ω‖ - ‖AK ω‖)]
      _ = 2 * (∫ ω, ‖Ghat ω‖ ^ 2 ∂P) + 2 * (∫ ω, ‖AK ω‖ ^ 2 ∂P) := by
          rw [integral_add (hGhat2.const_mul 2) (hAK2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * 1 + 2 * 1 := by linarith
      _ = 4 := by norm_num
  have hXY : Integrable (fun ω => X ω * Y ω) P :=
    integrable_mul_of_integrable_sq hXmeas hYmeas hX2 hY2
  have hCS : |∫ ω, X ω * Y ω ∂P| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) :=
    abs_integral_mul_le_sqrt_mul_sqrt hX2 hY2 hXY
  have hXY_nonneg : 0 ≤ ∫ ω, X ω * Y ω ∂P :=
    integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (by positivity)
  have hpt : ∀ ω, |‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2| ≤ X ω * Y ω := by
    intro ω
    show |‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2| ≤ ‖Ghat ω - AK ω‖ * (‖Ghat ω‖ + ‖AK ω‖)
    have h1 : ‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2 = (‖Ghat ω‖ - ‖AK ω‖) * (‖Ghat ω‖ + ‖AK ω‖) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (Ghat ω)) (norm_nonneg (AK ω)))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (Ghat ω) (AK ω))
      (add_nonneg (norm_nonneg (Ghat ω)) (norm_nonneg (AK ω)))
  have hint_diff : ∫ ω, |‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2| ∂P ≤ ∫ ω, X ω * Y ω ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hXY
      (Filter.Eventually.of_forall hpt)
  have hCS' : ∫ ω, X ω * Y ω ∂P
      ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
    calc ∫ ω, X ω * Y ω ∂P = |∫ ω, X ω * Y ω ∂P| := (abs_of_nonneg hXY_nonneg).symm
      _ ≤ _ := hCS
  have hsqrt_bound : Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P)
      ≤ Real.sqrt ((d : ℝ) / 4 ^ K) * 2 := by
    have hY4 : Real.sqrt (∫ ω, Y ω ^ 2 ∂P) ≤ 2 := by
      calc Real.sqrt (∫ ω, Y ω ^ 2 ∂P) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hY2_le
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact mul_le_mul (Real.sqrt_le_sqrt hX2_le) hY4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hae_congr : ∫ ω, |cvmLimitQ μ ω - cvmGalerkinQuadratic μ K ω| ∂P
      = ∫ ω, |‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2| ∂P := by
    apply integral_congr_ae
    filter_upwards [cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd] with ω hω
    have e1 : cvmLimitQ μ ω = ‖Ghat ω‖ ^ 2 := hω
    have e2 : cvmGalerkinQuadratic μ K ω = ‖AK ω‖ ^ 2 := (hAK2eq ω).symm
    rw [e1, e2]
  rw [hae_congr]
  calc ∫ ω, |‖Ghat ω‖ ^ 2 - ‖AK ω‖ ^ 2| ∂P
      ≤ ∫ ω, X ω * Y ω ∂P := hint_diff
    _ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := hCS'
    _ ≤ Real.sqrt ((d : ℝ) / 4 ^ K) * 2 := hsqrt_bound
    _ = 2 * Real.sqrt ((d : ℝ) / 4 ^ K) := by ring

theorem cvmLimitQ_nonneg (μ : Measure (CvMIndex d)) (ω : CvMIndex d → ℝ) :
    0 ≤ cvmLimitQ μ ω := by
  unfold cvmLimitQ
  exact integral_nonneg fun j => sq_nonneg _

theorem integrable_cvmLimitQ {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    Integrable (cvmLimitQ (cvmIndexMeasure d)) (cvmLimitProcess d) :=
  (integrable_cvmLimitHatLp_norm_sq (cvmIndexMeasure d) (hd := hd)).congr
    ((cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae hd).mono fun ω h => h.symm)

/-- **Integrability of the `L¹` error term** `|Q_d − Q_{d,K}|`, via domination by
`Q_d + Q_{d,K}` (both nonnegative and separately integrable). -/
theorem integrable_abs_cvmLimitQ_sub_galerkinQuadratic {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) :
    Integrable
      (fun ω : CvMIndex d → ℝ => |cvmLimitQ (cvmIndexMeasure d) ω -
        cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|) (cvmLimitProcess d) := by
  have hsum : Integrable (fun ω : CvMIndex d → ℝ =>
      cvmLimitQ (cvmIndexMeasure d) ω + cvmGalerkinQuadratic (cvmIndexMeasure d) K ω)
      (cvmLimitProcess d) :=
    (integrable_cvmLimitQ (hd := hd)).add (integrable_cvmGalerkinQuadratic (cvmIndexMeasure d)
      (hd := hd) K)
  have hmeas : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => |cvmLimitQ (cvmIndexMeasure d) ω -
      cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|) (cvmLimitProcess d) :=
    ((measurable_cvmLimitQ (cvmIndexMeasure d)).sub
      (measurable_cvmGalerkinQuadratic (cvmIndexMeasure d) K)).abs.aestronglyMeasurable
  apply hsum.mono' hmeas
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_abs]
  have h1 := cvmLimitQ_nonneg (cvmIndexMeasure d) ω
  have h2 := cvmGalerkinQuadratic_nonneg (cvmIndexMeasure d) K ω
  rw [abs_le]
  constructor <;> linarith

/-- **The Markov tail bound**: `ρ_{K,η} := P(|Q_d − Q_{d,K}| ≥ η) ≤ 2√(d/4^K)/η`, for any
`η > 0`. Combines `mul_meas_ge_le_integral_of_nonneg` with the `L¹` error bound. -/
theorem measureReal_abs_cvmLimitQ_sub_galerkinQuadratic_ge_le {hd : 1 ≤ d}
    [Nonempty (CvMIndex d)] (K : ℕ) {η : ℝ} (hη : 0 < η) :
    (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ (cvmIndexMeasure d) ω -
          cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|}
      ≤ 2 * Real.sqrt ((d : ℝ) / 4 ^ K) / η := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => abs_nonneg _)
    (integrable_abs_cvmLimitQ_sub_galerkinQuadratic (hd := hd) K) η
  have hbound := integral_abs_cvmLimitQ_sub_galerkinQuadratic_le (hd := hd) K
  rw [le_div_iff₀ hη]
  nlinarith [hmarkov, hbound]

end SteinGate
