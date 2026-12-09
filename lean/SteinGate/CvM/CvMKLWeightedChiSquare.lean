/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The weighted chi-square identity: `‖Ĝ‖² = Σ_p λ_p Z_p²` almost surely

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6. Substitutes
the normalized coordinates `Z_p := Y_p^{meas}/√λ_p` (`CvMKLNormalizedCoordinates.lean`) into
the Parseval identity `‖Ĝ‖² = Σ'_p Y_p²` (`CvMKLParseval.lean`) to get the target weighted
chi-square form `‖Ĝ‖² = Σ'_p λ_p Z_p²`, and supplies the measurability and integrability
bookkeeping the downstream test-statistic limit theorem needs. Independence packaging for
`(Z_p)_p` is deliberately deferred, as in `CvMKLNormalizedCoordinates.lean`.

## Route

* **Substitution**: `cvmLimitHatKLCoordMeas p ω² = λ_p·Z_p(ω)²` is an *exact* pointwise
  identity (`Z_p := Meas_p/√λ_p` by definition), since it only involves the canonical
  representative, not the raw coordinate. Combined with the a.e. identity `Meas_p =ᵐ Y_p`
  (`cvmLimitHatKLCoordMeas_eq_ae`), this gives `Y_p² =ᵐ λ_p Z_p²` per coordinate. Since
  `CvMKLIndex μ` is countable, a *single* countable intersection
  (`ae_all_iff`) turns the per-coordinate a.e. identities into one a.s. event on which
  `tsum_congr` gives the full-sum identity — no finite-`S` restriction needed anywhere.
* **Measurability**: mirrors `CvMLimitQENNRealFiniteness.cvmLimitQENNReal`'s design. The
  `ℝ≥0∞`-valued sum `cvmLimitQuadraticENNReal` is *unconditionally* well-defined and
  measurable (`Measurable.tsum`, no summability hypothesis needed for `ℝ≥0∞`
  tsums). It is shown a.e. equal to `ENNReal.ofReal ‖Ĝ‖²` using the genuine `Summable`
  companion fact `summable_cvmLimitHatKLCoord_sq_ae` (`CvMKLParseval.lean`) via
  `ENNReal.ofReal_tsum_of_nonneg`, hence a.e. finite — giving `AEStronglyMeasurable` of the
  real-valued weighted sum via `ENNReal.toReal`, more robust than attacking measurability
  of the raw real `tsum` directly.
* **Integrability**: independent of the KL-sum representation, via the same "fixed-`K`
  domination" idiom used throughout `CvMLimitCoordApproxL2.lean`/
  `CvMLimitApproxProjectionGaussian.lean`: `‖A_0‖² ≤ (#fixedNet)·Σ_a ω(a)²` (Chebyshev's
  sum inequality) is a finite sum of already-integrable coordinate squares, and `‖Ĝ‖² ≤
  2‖A_0‖² + 2‖A_0 - Ĝ‖²` transfers integrability to `Ĝ` itself; `Integrable.congr` then
  transfers it to the a.s.-equal weighted KL sum.

## What this closes

* **`cvmLimitHatKLCoordMeas_sq_eq_eigVal_mul_std_sq`** — the exact pointwise substitution
  for the canonical representative.
* **`cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae`** — **the headline a.s. identity**
  `‖Ĝ‖² = Σ'_p Y_p² = Σ'_p λ_p Z_p²`.
* **`cvmLimitQuadraticENNReal`**, **`measurable_cvmLimitQuadraticENNReal`** — the
  `ℝ≥0∞`-valued measurability scaffold.
* **`aestronglyMeasurable_cvmLimitHatKLStdCoord_sq_tsum`** — measurability of the real
  weighted KL sum.
* **`integrable_cvmLimitHatLp_norm_sq`**, **`integrable_cvmLimitHatKLStdCoord_sq_tsum`** —
  integrability of `‖Ĝ‖²` and of the a.s.-equal weighted KL sum.

## What remains open

Mutual independence of the normalized family `(Z_p)_p` (a product-law/`iIndepFun`
packaging step) and the raw outer weak-convergence / grid-clipping argument connecting
this pathwise identity to the actual test statistic `n\bar\omega_{n,d}^2`
(`CvMQuadraticLimit.lean`) are separate, not-yet-started files.
-/
import Mathlib
import SteinGate.CvM.CvMKLParseval
import SteinGate.CvM.CvMKLNormalizedCoordinates

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Classical InnerProductSpace

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **The exact pointwise substitution for the canonical representative.**
`Meas_p² = λ_p·Z_p²`. -/
theorem cvmLimitHatKLCoordMeas_sq_eq_eigVal_mul_std_sq {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) (ω : CvMIndex d → ℝ) :
    cvmLimitHatKLCoordMeas μ (hd := hd) p ω ^ 2 =
      eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2 := by
  have hsq : Real.sqrt (eigVal μ p) ^ 2 = eigVal μ p := Real.sq_sqrt (eigVal_nonneg μ p)
  have hne : eigVal μ p ≠ 0 := eigVal_ne_zero μ p
  unfold cvmLimitHatKLStdCoord
  rw [div_pow, hsq, mul_div_cancel₀ _ hne]

/-- **The a.e. per-coordinate identity for the raw coordinate.** `Y_p² =ᵐ λ_p Z_p²`. -/
theorem cvmLimitHatKLCoord_sq_eq_eigVal_mul_std_sq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (p : CvMKLIndex μ) :
    (fun ω : CvMIndex d → ℝ => cvmLimitHatKLCoord μ p ω ^ 2) =ᵐ[cvmLimitProcess d]
      (fun ω => eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2) := by
  filter_upwards [cvmLimitHatKLCoordMeas_eq_ae μ (hd := hd) p] with ω hω
  rw [← hω]
  exact cvmLimitHatKLCoordMeas_sq_eq_eigVal_mul_std_sq μ p ω

/-- **The single countable intersection.** Since `CvMKLIndex μ` is countable, one `ae_all_iff`
combines every per-coordinate a.e. identity into a single a.s. event, on which
`tsum_congr` gives the full-sum identity. -/
theorem cvmLimitHatKLCoord_sq_tsum_eq_weighted_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    (fun ω : CvMIndex d → ℝ => ∑' p : CvMKLIndex μ, cvmLimitHatKLCoord μ p ω ^ 2) =ᵐ[cvmLimitProcess d]
      (fun ω => ∑' p : CvMKLIndex μ, eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2) := by
  have hall : ∀ᵐ ω ∂(cvmLimitProcess d), ∀ p : CvMKLIndex μ,
      cvmLimitHatKLCoord μ p ω ^ 2 = eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2 :=
    ae_all_iff.mpr (fun p => cvmLimitHatKLCoord_sq_eq_eigVal_mul_std_sq_ae μ (hd := hd) p)
  filter_upwards [hall] with ω hω
  exact tsum_congr hω

/-- **The headline result: `‖Ĝ‖² = Σ'_p Y_p² = Σ'_p λ_p Z_p²` almost surely.** -/
theorem cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      ‖cvmLimitHatLp μ ω‖ ^ 2 = ∑' p : CvMKLIndex μ, eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2 := by
  filter_upwards [cvmLimitHatLp_norm_sq_eq_tsum_ae μ (hd := hd),
    cvmLimitHatKLCoord_sq_tsum_eq_weighted_ae μ (hd := hd)] with ω hω1 hω2
  rw [hω1, hω2]

/-- **`Σ'_p λ_p Z_p²` is `Summable`, almost surely.** Transferred from `Y_p²`'s own
`Summable` fact (`CvMKLParseval.summable_cvmLimitHatKLCoord_sq_ae`) along the a.e.
per-coordinate identity. -/
theorem summable_cvmLimitHatKLStdCoord_sq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      Summable (fun p : CvMKLIndex μ => eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2) := by
  have hall : ∀ᵐ ω ∂(cvmLimitProcess d), ∀ p : CvMKLIndex μ,
      cvmLimitHatKLCoord μ p ω ^ 2 = eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2 :=
    ae_all_iff.mpr (fun p => cvmLimitHatKLCoord_sq_eq_eigVal_mul_std_sq_ae μ (hd := hd) p)
  filter_upwards [summable_cvmLimitHatKLCoord_sq_ae μ (hd := hd), hall] with ω hSummable hEq
  exact hSummable.congr hEq

/-- **The `ℝ≥0∞`-valued weighted-KL-sum scaffold**, mirroring
`CvMLimitQENNRealFiniteness.cvmLimitQENNReal`'s design: unconditionally well-defined and
measurable, with no summability hypothesis needed. -/
noncomputable def cvmLimitQuadraticENNReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (ω : CvMIndex d → ℝ) : ℝ≥0∞ :=
  ∑' p : CvMKLIndex μ, ENNReal.ofReal (eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2)

theorem measurable_cvmLimitQuadraticENNReal {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    Measurable (cvmLimitQuadraticENNReal μ (hd := hd)) :=
  Measurable.tsum (fun p =>
    (((measurable_cvmLimitHatKLStdCoord μ (hd := hd) p).pow_const 2).const_mul (eigVal μ p)).ennreal_ofReal)

/-- **`cvmLimitQuadraticENNReal` equals `ENNReal.ofReal ‖Ĝ‖²`, almost surely.** -/
theorem cvmLimitQuadraticENNReal_eq_ofReal_norm_sq_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d),
      cvmLimitQuadraticENNReal μ (hd := hd) ω = ENNReal.ofReal (‖cvmLimitHatLp μ ω‖ ^ 2) := by
  filter_upwards [summable_cvmLimitHatKLStdCoord_sq_ae μ (hd := hd),
    cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae μ (hd := hd)] with ω hSummable hEq
  unfold cvmLimitQuadraticENNReal
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun p => mul_nonneg (eigVal_nonneg μ p) (sq_nonneg _)) hSummable, ← hEq]

/-- **`cvmLimitQuadraticENNReal` is a.e. finite.** -/
theorem cvmLimitQuadraticENNReal_ae_lt_top {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ ω : CvMIndex d → ℝ ∂(cvmLimitProcess d), cvmLimitQuadraticENNReal μ (hd := hd) ω < ⊤ := by
  filter_upwards [cvmLimitQuadraticENNReal_eq_ofReal_norm_sq_ae μ (hd := hd)] with ω hω
  rw [hω]
  exact ENNReal.ofReal_lt_top

/-- **`AEStronglyMeasurable` of the real-valued weighted KL sum.** Assembled from the
`ℝ≥0∞`-valued scaffold via `ENNReal.toReal`, more robust than attacking the raw real `tsum`
directly. -/
theorem aestronglyMeasurable_cvmLimitHatKLStdCoord_sq_tsum {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    AEStronglyMeasurable
      (fun ω : CvMIndex d → ℝ => ∑' p : CvMKLIndex μ, eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2)
      (cvmLimitProcess d) := by
  have hmeas : Measurable (fun ω : CvMIndex d → ℝ => (cvmLimitQuadraticENNReal μ (hd := hd) ω).toReal) :=
    (measurable_cvmLimitQuadraticENNReal μ (hd := hd)).ennreal_toReal
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [cvmLimitQuadraticENNReal_eq_ofReal_norm_sq_ae μ (hd := hd),
    cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae μ (hd := hd)] with ω hω1 hω2
  rw [hω1, ENNReal.toReal_ofReal (sq_nonneg _), hω2]

/-- **`‖A_0‖` is dominated by a finite sum of coordinate absolute values.** -/
theorem norm_cvmLimitApproxLp_zero_le (ω : CvMIndex d → ℝ) :
    ‖cvmLimitApproxLp μ 0 ω‖ ≤ ∑ a ∈ (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), |ω a| := by
  rw [cvmLimitApproxLp_eq_sum]
  calc ‖∑ a : (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), ω (a : CvMIndex d) •
        indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ 0) (a : CvMIndex d))
          (measure_ne_top μ _) (1 : ℝ)‖
      ≤ ∑ a : (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), ‖ω (a : CvMIndex d) •
          indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ 0) (a : CvMIndex d))
            (measure_ne_top μ _) (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ a : (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), |ω (a : CvMIndex d)| *
          ‖indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ 0) (a : CvMIndex d))
            (measure_ne_top μ _) (1 : ℝ)‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ a : (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), |ω (a : CvMIndex d)| * 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hle : ‖indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ 0) (a : CvMIndex d))
            (measure_ne_top μ _) (1 : ℝ)‖ ≤ 1 := by
          rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
          simp only [norm_one, one_mul]
          have hle1 : μ.real {j | fixedRound (4 ^ 0) j = (a : CvMIndex d)} ≤ 1 := by
            have h1 : μ {j | fixedRound (4 ^ 0) j = (a : CvMIndex d)} ≤ μ Set.univ :=
              measure_mono (Set.subset_univ _)
            rw [measure_univ] at h1
            calc μ.real {j | fixedRound (4 ^ 0) j = (a : CvMIndex d)}
                = (μ {j | fixedRound (4 ^ 0) j = (a : CvMIndex d)}).toReal := rfl
              _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) h1
              _ = 1 := by norm_num
          calc μ.real {j | fixedRound (4 ^ 0) j = (a : CvMIndex d)} ^ (1 / (2 : ℝ≥0∞).toReal)
              ≤ (1 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) :=
                Real.rpow_le_rpow measureReal_nonneg hle1 (by positivity)
            _ = 1 := Real.one_rpow _
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = ∑ a ∈ (fixedNet d (4 ^ 0) : Finset (CvMIndex d)), |ω a| := by
        rw [Finset.sum_coe_sort (fixedNet d (4 ^ 0)) (fun a => |ω a| * 1)]
        simp

/-- **`‖A_0‖²` is integrable.** Dominated by a finite sum of already-integrable coordinate
squares, via Chebyshev's sum inequality (`sq_sum_le_card_mul_sum_sq`). -/
theorem integrable_sq_norm_cvmLimitApproxLp_zero {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    Integrable (fun ω : CvMIndex d → ℝ => ‖cvmLimitApproxLp μ 0 ω‖ ^ 2) (cvmLimitProcess d) := by
  set F := (fixedNet d (4 ^ 0) : Finset (CvMIndex d)) with hFdef
  have hdom : Integrable (fun ω : CvMIndex d → ℝ =>
      (F.card : ℝ) * ∑ a ∈ F, ω a ^ 2) (cvmLimitProcess d) :=
    (integrable_finsetSum F (fun a _ => (cvmLimitProcess_memLp_eval a).integrable_sq)).const_mul _
  refine Integrable.mono' hdom
    ((aestronglyMeasurable_cvmLimitApproxLp μ 0).norm.pow 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc ‖cvmLimitApproxLp μ 0 ω‖ ^ 2
      ≤ (∑ a ∈ F, |ω a|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_cvmLimitApproxLp_zero_le μ ω) 2
    _ ≤ (F.card : ℝ) * ∑ a ∈ F, |ω a| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (F.card : ℝ) * ∑ a ∈ F, ω a ^ 2 := by simp_rw [sq_abs]

/-- **`‖Ĝ‖²` is integrable.** Via `‖Ĝ‖² ≤ 2‖A_0‖² + 2‖A_0 - Ĝ‖²`, the same reverse-triangle
domination `memLp_cvmLimitHatCoord` uses. -/
theorem integrable_cvmLimitHatLp_norm_sq {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    Integrable (fun ω : CvMIndex d → ℝ => ‖cvmLimitHatLp μ ω‖ ^ 2) (cvmLimitProcess d) := by
  have hA0 := integrable_sq_norm_cvmLimitApproxLp_zero μ (hd := hd)
  have hDiff0 := integrable_sq_norm_cvmLimitApproxLp_sub_hat μ (hd := hd) 0
  have hmeas : AEStronglyMeasurable (fun ω : CvMIndex d → ℝ => ‖cvmLimitHatLp μ ω‖ ^ 2)
      (cvmLimitProcess d) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable (aestronglyMeasurable_cvmLimitHatLp μ (hd := hd))
  refine Integrable.mono' ((hA0.add hDiff0).const_mul 2) hmeas
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set x := ‖cvmLimitApproxLp μ 0 ω‖
  set y := ‖cvmLimitApproxLp μ 0 ω - cvmLimitHatLp μ ω‖
  have htri : ‖cvmLimitHatLp μ ω‖ ≤ x + y := by
    have h := norm_sub_le (cvmLimitApproxLp μ 0 ω) (cvmLimitApproxLp μ 0 ω - cvmLimitHatLp μ ω)
    simpa using h
  have hnn : 0 ≤ ‖cvmLimitHatLp μ ω‖ := norm_nonneg _
  have hxnn : 0 ≤ x := norm_nonneg _
  have hynn : 0 ≤ y := norm_nonneg _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x - y), sq_nonneg (‖cvmLimitHatLp μ ω‖ - x - y)]

/-- **Integrability of the a.s.-equal weighted KL sum.** -/
theorem integrable_cvmLimitHatKLStdCoord_sq_tsum {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    Integrable
      (fun ω : CvMIndex d → ℝ => ∑' p : CvMKLIndex μ, eigVal μ p * cvmLimitHatKLStdCoord μ (hd := hd) p ω ^ 2)
      (cvmLimitProcess d) :=
  (integrable_cvmLimitHatLp_norm_sq μ (hd := hd)).congr
    (cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae μ (hd := hd))

end SteinGate
