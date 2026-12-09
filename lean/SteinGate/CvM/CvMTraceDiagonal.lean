/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact general-`d` diagonal integral of the CvM covariance kernel

This is the first piece of the C3 route to the general-`d` trace
`∑' eigVal = 2^{-d} − 3^{-d}`. The trace is not taken through the operator/Mercer
identity (which is not formalized); instead the Gaussian–KL/Parseval route reduces it
to the diagonal integral

`∫ j, CvMCov j j ∂(cvmIndexMeasure d)`.

Here that integral is evaluated exactly:

`CvMCov j j = ∏ i crossFactorPair(cᵢ,cᵢ,yᵢ,yᵢ) − ∏ i (cornerCdf1(cᵢ,yᵢ))²`,

and the product-measure decoupling `cvmIndexMeasure_integral_prod_eq_prod` factors the
integral into one-dimensional averages. Per coordinate the cross factor averages to `1/2`
(`c = false`: `y`; `c = true`: `1 − y`) and the squared corner CDF to `1/3`
(`y²` or `(1−y)²`), giving `(1/2)^d − (1/3)^d` — the value recorded in the ledger row.

## Roadmap

- ✔ `CvMCov_self_eq_prod` — the diagonal as a difference of products.
- ✔ `integral_CvMCov_diag` — `∫ CvMCov j j = (1/2)^d − (1/3)^d`.
- ✔ `lintegral_norm_sq_eq_diag` — `∫⁻ ‖Ĝ‖² = ∫⁻ j, ofReal (CvMCov j j)` (C3 step 2).
- ✔ `ofReal_tsum_eigVal_eq_lintegral_norm_sq` — the Parseval trace identity (C3 step 1).
- ✔ `CvMCov_self_nonneg`, `integrable_CvMCov_diag` — nonnegativity and integrability.
- ✔ `tsum_eigVal_eq` — the exact general-`d` trace `∑' eigVal = 2^{-d} − 3^{-d}`.
-/
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMGalerkinError
import SteinGate.CvM.CvMKLParseval
import SteinGate.CvM.CvMKLSummabilityFull

namespace SteinGate
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical BigOperators

/-- The diagonal of the limit covariance kernel as a difference of products. -/
theorem CvMCov_self_eq_prod (d : ℕ) (j : CvMIndex d) :
    CvMCov j j =
      (∏ i, crossFactorPair (j.1 i) (j.1 i) (j.pt i) (j.pt i)) -
      (∏ i, (if j.1 i then 1 - j.pt i else j.pt i) ^ 2) := by
  unfold CvMCov crossPairProb cornerCdf
  have h : (∏ k : Fin d, (if j.1 k = true then 1 - j.pt k else j.pt k)) *
      (∏ k : Fin d, (if j.1 k = true then 1 - j.pt k else j.pt k))
      = ∏ i : Fin d, (if j.1 i = true then 1 - j.pt i else j.pt i) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_two]
  rw [h]

/-- **The exact general-`d` diagonal integral**: `∫ CvMCov(j,j) = (1/2)^d - (1/3)^d`. -/
theorem integral_CvMCov_diag (d : ℕ) :
    ∫ j, CvMCov j j ∂(cvmIndexMeasure d) = (1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d := by
  classical
  set g1 : Fin d → Bool → ℝ → ℝ := fun _ c y => crossFactorPair c c y y with hg1
  set g2 : Fin d → Bool → ℝ → ℝ := fun _ c y => (if c then 1 - y else y) ^ 2 with hg2
  have hg1_false : ∀ i : Fin d, g1 i false = fun y => y := by
    intro i; funext y; simp [hg1, crossFactorPair]
  have hg1_true : ∀ i : Fin d, g1 i true = fun y => 1 - y := by
    intro i; funext y; simp [hg1, crossFactorPair]
  have hg2_false : ∀ i : Fin d, g2 i false = fun y => y ^ 2 := by
    intro i; funext y; simp [hg2]
  have hg2_true : ∀ i : Fin d, g2 i true = fun y => (1 - y) ^ 2 := by
    intro i; funext y; simp [hg2]
  have hg1c : ∀ i c, Continuous (g1 i c) := by
    intro i c
    rcases Bool.eq_false_or_eq_true c with h | h
    · rw [h, hg1_true i]; fun_prop
    · rw [h, hg1_false i]; fun_prop
  have hg2c : ∀ i c, Continuous (g2 i c) := by
    intro i c
    rcases Bool.eq_false_or_eq_true c with h | h
    · rw [h, hg2_true i]; fun_prop
    · rw [h, hg2_false i]; fun_prop
  -- continuity of the two product functions on the `(corner, point)` model
  have hcont1 : Continuous (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g1 i (l.1 i) (l.2 i : ℝ)) := by
    apply continuous_finsetProd
    intro i _
    rw [continuous_prod_of_discrete_left (α := Corner d)]
    intro c
    exact (hg1c i (c i)).comp (continuous_subtype_val.comp (continuous_apply i))
  have hcont2 : Continuous (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g2 i (l.1 i) (l.2 i : ℝ)) := by
    apply continuous_finsetProd
    intro i _
    rw [continuous_prod_of_discrete_left (α := Corner d)]
    intro c
    exact (hg2c i (c i)).comp (continuous_subtype_val.comp (continuous_apply i))
  have hInt1 : Integrable (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g1 i (l.1 i) (l.2 i : ℝ)) ((cornerMeasure d).prod volume) :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun l : Corner d × (Fin d → Set.Icc (0:ℝ) 1) =>
      ∏ i, g2 i (l.1 i) (l.2 i : ℝ)) ((cornerMeasure d).prod volume) :=
    hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcov : ∀ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
      CvMCov (l : CvMIndex d) (l : CvMIndex d) =
        (∏ i, g1 i (l.1 i) (l.2 i : ℝ)) - (∏ i, g2 i (l.1 i) (l.2 i : ℝ)) := by
    intro l
    simpa only [CvMIndex.pt] using CvMCov_self_eq_prod d (l : CvMIndex d)
  have h1 : ∀ i : Fin d,
      ((∫ y in (0:ℝ)..1, g1 i false y) + (∫ y in (0:ℝ)..1, g1 i true y)) / 2 = 1 / 2 := by
    intro i
    rw [hg1_false i, hg1_true i]
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y) 1]
    simp only [sub_self, sub_zero]
    rw [integral_id]
    norm_num
  have h2 : ∀ i : Fin d,
      ((∫ y in (0:ℝ)..1, g2 i false y) + (∫ y in (0:ℝ)..1, g2 i true y)) / 2 = 1 / 3 := by
    intro i
    rw [hg2_false i, hg2_true i]
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ 2) 1]
    simp only [sub_self, sub_zero]
    rw [integral_pow]
    norm_num
  calc ∫ j, CvMCov j j ∂(cvmIndexMeasure d)
      = ∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
          ((∏ i, g1 i (l.1 i) (l.2 i : ℝ)) - (∏ i, g2 i (l.1 i) (l.2 i : ℝ)))
          ∂((cornerMeasure d).prod volume) := by
        apply integral_congr_ae
        filter_upwards with l using hcov l
    _ = (∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
            ∏ i, g1 i (l.1 i) (l.2 i : ℝ) ∂((cornerMeasure d).prod volume)) -
          ∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
            ∏ i, g2 i (l.1 i) (l.2 i : ℝ) ∂((cornerMeasure d).prod volume) :=
        integral_sub hInt1 hInt2
    _ = (∏ i, ((∫ y in (0:ℝ)..1, g1 i false y) + (∫ y in (0:ℝ)..1, g1 i true y)) / 2) -
          ∏ i, ((∫ y in (0:ℝ)..1, g2 i false y) + (∫ y in (0:ℝ)..1, g2 i true y)) / 2 := by
        have hh1 : (∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
              ∏ i, g1 i (l.1 i) (l.2 i : ℝ) ∂((cornerMeasure d).prod volume)) =
            ∏ i, ((∫ y in (0:ℝ)..1, g1 i false y) + (∫ y in (0:ℝ)..1, g1 i true y)) / 2 :=
          cvmIndexMeasure_integral_prod_eq_prod g1 hg1c
        have hh2 : (∫ l : Corner d × (Fin d → Set.Icc (0:ℝ) 1),
              ∏ i, g2 i (l.1 i) (l.2 i : ℝ) ∂((cornerMeasure d).prod volume)) =
            ∏ i, ((∫ y in (0:ℝ)..1, g2 i false y) + (∫ y in (0:ℝ)..1, g2 i true y)) / 2 :=
          cvmIndexMeasure_integral_prod_eq_prod g2 hg2c
        rw [hh1, hh2]
    _ = (1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d := by
        simp_rw [h1, h2]
        simp

/-- **C3 step 2.** The Gaussian–KL norm and the covariance diagonal have the same
`ℝ≥0∞`-integral:
`∫⁻ ‖Ĝ‖² = ∫⁻ j, ofReal (CvMCov j j)`. -/
theorem lintegral_norm_sq_eq_diag (d : ℕ) (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∫⁻ G, ENNReal.ofReal (‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2) ∂(cvmLimitProcess d)
      = ∫⁻ j, ENNReal.ofReal (CvMCov j j) ∂(cvmIndexMeasure d) := by
  have hae : (fun G => ENNReal.ofReal (‖cvmLimitHatLp (cvmIndexMeasure d) G‖ ^ 2))
      =ᵐ[cvmLimitProcess d] cvmLimitQENNReal (cvmIndexMeasure d) := by
    filter_upwards [cvmLimitQ_eq_cvmLimitHatLp_norm_sq_ae (d := d) hd,
        cvmLimitHatMeas_memLp_two (μ := cvmIndexMeasure d) (hd := hd)] with G hG hmemLp
    rw [← hG]
    unfold cvmLimitQENNReal cvmLimitQ
    exact ofReal_integral_eq_lintegral_ofReal hmemLp.integrable_sq
      (Filter.Eventually.of_forall fun j => sq_nonneg _)
  rw [lintegral_congr_ae hae]
  exact cvmLimitQENNReal_lintegral (hd := hd) (cvmIndexMeasure d)

/-- **C3 step 1 (Parseval trace identity).** The eigenvalue sum equals the `ℝ≥0∞`-integral
of the squared Gaussian–KL norm. -/
theorem ofReal_tsum_eigVal_eq_lintegral_norm_sq {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (∑' p, eigVal μ p)
      = ∫⁻ ω, ENNReal.ofReal (‖cvmLimitHatLp μ ω‖ ^ 2) ∂(cvmLimitProcess d) := by
  classical
  -- (A) rewrite the norm squared as the KL series
  have hnorm : (fun ω => ENNReal.ofReal (‖cvmLimitHatLp μ ω‖ ^ 2))
      =ᵐ[cvmLimitProcess d]
        (fun ω => ∑' p, ENNReal.ofReal (cvmLimitHatKLCoord μ p ω ^ 2)) := by
    filter_upwards [cvmLimitHatLp_norm_sq_eq_tsum_ae (μ := μ) (hd := hd),
      summable_cvmLimitHatKLCoord_sq_ae (μ := μ) (hd := hd)] with ω hω hsum
    rw [hω, ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) hsum]
  rw [lintegral_congr_ae hnorm]
  -- (B) measurability of each summand
  have hmeas : ∀ p : CvMKLIndex μ,
      AEMeasurable (fun ω => ENNReal.ofReal (cvmLimitHatKLCoord μ p ω ^ 2))
        (cvmLimitProcess d) :=
    fun p => ((aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd) p).pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hmeas]
  -- (C) integrability of each `Z_p^2`
  have hint : ∀ p : CvMKLIndex μ,
      Integrable (fun ω => cvmLimitHatKLCoord μ p ω ^ 2) (cvmLimitProcess d) := by
    intro p
    have hb : Integrable (fun ω => ‖cvmLimitHatLp μ ω‖ ^ 2) (cvmLimitProcess d) :=
      integrable_cvmLimitHatLp_norm_sq μ (hd := hd)
    refine hb.mono' ((aestronglyMeasurable_cvmLimitHatKLCoord μ (hd := hd) p).pow 2) ?_
    filter_upwards with ω
    have hinner : |cvmLimitHatKLCoord μ p ω| ≤ ‖cvmLimitHatLp μ ω‖ := by
      have h := abs_real_inner_le_norm (cvmLimitHatLp μ ω) (eigVec μ p)
      simpa [cvmLimitHatKLCoord, (eigVec_orthonormal μ).1 p] using h
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (cvmLimitHatKLCoord μ p ω))]
    rw [show (cvmLimitHatKLCoord μ p ω) ^ 2 = |cvmLimitHatKLCoord μ p ω| ^ 2 by rw [sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
  -- (D) assemble the tsum
  rw [ENNReal.ofReal_tsum_of_nonneg (fun p => eigVal_nonneg μ p) (eigVal_summable μ)]
  refine tsum_congr (fun p => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint p)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  rw [show (∫ x, cvmLimitHatKLCoord μ p x ^ 2 ∂(cvmLimitProcess d))
      = ∫ x, cvmLimitHatKLCoord μ p x * cvmLimitHatKLCoord μ p x ∂(cvmLimitProcess d) by
    apply integral_congr_ae
    filter_upwards with x
    ring]
  rw [cvmLimitHatKLCoord_cov_eq (μ := μ) (hd := hd) p p, ite_eq_left rfl]

/-- The cross factor on the diagonal is the corner CDF factor. -/
theorem crossFactorPair_self_eq (c : Bool) (y : ℝ) :
    crossFactorPair c c y y = (if c then 1 - y else y) := by
  rcases Bool.eq_false_or_eq_true c with h | h <;> simp [crossFactorPair, h]

/-- **The diagonal is nonnegative**: it is `p - p²` for the corner probability `p ∈ [0,1]`. -/
theorem CvMCov_self_nonneg (d : ℕ) (j : CvMIndex d) : 0 ≤ CvMCov j j := by
  have hcross : ∀ i, crossFactorPair (j.1 i) (j.1 i) (j.pt i) (j.pt i)
      = (if j.1 i then 1 - j.pt i else j.pt i) := fun i => crossFactorPair_self_eq _ _
  rw [CvMCov_self_eq_prod]
  simp only [hcross]
  rw [Finset.prod_pow]
  set p := ∏ i, (if j.1 i then 1 - j.pt i else j.pt i) with hp
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact Finset.prod_nonneg (fun i _ => by
      split_ifs <;> linarith [(j.pt_mem i).1, (j.pt_mem i).2])
  have hp1 : p ≤ 1 := by
    rw [hp]
    refine Finset.prod_le_one₀ (fun i _ => by
      split_ifs <;> linarith [(j.pt_mem i).1, (j.pt_mem i).2]) (fun i _ => by
      split_ifs <;> linarith [(j.pt_mem i).1, (j.pt_mem i).2])
  nlinarith

/-- The diagonal is continuous on the compact index space, hence integrable. -/
theorem integrable_CvMCov_diag (d : ℕ) :
    Integrable (fun j : CvMIndex d => CvMCov j j) (cvmIndexMeasure d) := by
  have hcont : Continuous (fun j : CvMIndex d => CvMCov j j) :=
    continuous_CvMCov.comp (continuous_id.prodMk continuous_id)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The exact general-`d` trace.** The flattened eigenvalue sum is `2^{-d} - 3^{-d}`. -/
theorem tsum_eigVal_eq (d : ℕ) (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∑' p, eigVal (cvmIndexMeasure d) p = (1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d := by
  have h1 := ofReal_tsum_eigVal_eq_lintegral_norm_sq (d := d) hd (cvmIndexMeasure d)
  have h2 := lintegral_norm_sq_eq_diag d hd
  have h3 : (∫⁻ j, ENNReal.ofReal (CvMCov j j) ∂(cvmIndexMeasure d))
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_CvMCov_diag d)
      (Filter.Eventually.of_forall fun j => CvMCov_self_nonneg d j)]
    rw [integral_CvMCov_diag]
  have h : ENNReal.ofReal (∑' p, eigVal (cvmIndexMeasure d) p)
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) := by
    rw [h1, h2, h3]
  have hnn1 : 0 ≤ ∑' p, eigVal (cvmIndexMeasure d) p :=
    tsum_nonneg (fun p => eigVal_nonneg (cvmIndexMeasure d) p)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d := by
    have hle : (1 / 3 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) d
    linarith
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h

end SteinGate
