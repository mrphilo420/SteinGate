/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 sample transport: `Fin n → Fin 2 → ℝ` versus `Fin n → ℝ × ℝ`

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
transport layer between the CvM sample and the P12 product sample.

## What this closes

- `measurePreserving_finTwoArrow_cvmP` — the `d = 2` cube law `cvmP 2` is the product law
  `unitSquareMeasure` under `MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ ℝ × ℝ`.
- `empiricalProcess_cvmInd_eq_cvmRawProcess` — at a corner indicator, the normalized empirical
  process is exactly the raw CvM process `cvmRawProcess`.
- `empiricalProcess_jointIndicator_eq_cvmRawProcess` — the P12 joint-indicator empirical process
  on the product sample equals the raw CvM process at the `c0` corner.
- `map_cvmSampleMeasure_finTwoArrow` — the `n`-fold CvM sample law maps to the P12 product
  sample law under the coordinatewise equivalence.
- `measure_iidMeasure_eq_cvmSampleMeasure` — the measure-transport identity for any measurable
  event `E`: the P12 product-sample law of `E` is the CvM sample law of its preimage.

## What remains

The transport now includes the **measurable rational oscillation and its continuum
extension**: `quadrantRatOscillation` is the countable rational `⨆` (as `cvmRatPairSup` does),
`measurable_quadrantRatOscillation` applies, and
`productQuadrantRatOscillation_asymptoticEquicontinuity` transports the tightness statement to
the P12 product sample law via `measure_iidMeasure_eq_cvmSampleMeasure`.
`productQuadrantOscillation_asymptoticEquicontinuity` then extends it to all real thresholds
using the a.e. bound `quadrantOscillation_le_cvmRatPairSup_ae` and
`cvmOscillationModulus_eq_cvmRatPairSup`. The KL/weighted-χ² expansion and the `bkrStat` limit
theorem are separate.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMTightness
import SteinGate.GineNickl.GineNicklEmpiricalProcess
import SteinGate.GineNickl.GineNicklIIDSample
import SteinGate.CvM.CvMBernsteinIncrement
import Mathlib.MeasureTheory.Constructions.Pi

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **The `d = 2` cube law is the unit-square product law** under
`MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ ℝ × ℝ`. -/
theorem measurePreserving_finTwoArrow_cvmP :
    MeasurePreserving MeasurableEquiv.finTwoArrow (cvmP 2) unitSquareMeasure := by
  unfold cvmP unitCube unitSquareMeasure
  rw [volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_finTwoArrow (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- **The normalized empirical process at a corner indicator is the raw CvM process.** -/
theorem empiricalProcess_cvmInd_eq_cvmRawProcess {n : ℕ} (hn : 0 < n) (j : CvMIndex 2)
    (ω : Fin n → Fin 2 → ℝ) :
    empiricalProcess n (fun i _ => ω i) (cvmP 2) (cvmInd j) ω = cvmRawProcess n j ω := by
  unfold empiricalProcess cvmRawProcess
  rw [cvmInd_mean]
  have hsqrt : Real.sqrt (n : ℝ) * (1 / (n : ℝ)) = ((n : ℝ)⁻¹).sqrt := by
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hnmul : (n : ℝ) * ((n : ℝ)⁻¹).sqrt = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [mul_sub, ← mul_assoc, hsqrt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  rw [← hnmul]
  ring

/-- **The P12 joint-indicator empirical process is the `c0`-corner raw CvM process.** -/
theorem empiricalProcess_jointIndicator_eq_cvmRawProcess {n : ℕ} (hn : 0 < n)
    (x y : Set.Icc (0 : ℝ) 1) (ω : Fin n → Fin 2 → ℝ) :
    empiricalProcess n (fun i _ => MeasurableEquiv.finTwoArrow (ω i)) unitSquareMeasure
        (jointIndicator (x : ℝ) (y : ℝ)) ω
      = cvmRawProcess n (quadrantIndex x y) ω := by
  trans empiricalProcess n (fun i _ => ω i) (cvmP 2) (cvmInd (quadrantIndex x y)) ω
  · unfold empiricalProcess
    congr 2
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      change jointIndicator (x : ℝ) (y : ℝ) ((ω i) 0, (ω i) 1)
        = cvmInd (quadrantIndex x y) (ω i)
      rw [← cvmInd_quadrantIndex x y]
    · rw [← measurePreserving_finTwoArrow_cvmP.integral_comp'
        (fun s : ℝ × ℝ => jointIndicator (x : ℝ) (y : ℝ) s)]
      apply integral_congr_ae
      filter_upwards with a
      change jointIndicator (x : ℝ) (y : ℝ) (a 0, a 1)
        = cvmInd (quadrantIndex x y) a
      rw [← cvmInd_quadrantIndex x y]
  · exact empiricalProcess_cvmInd_eq_cvmRawProcess hn (quadrantIndex x y) ω

/-- **The `n`-fold CvM sample law maps to the P12 product sample law** under the
coordinatewise equivalence `Fin 2 → ℝ ≃ ℝ × ℝ`. -/
theorem map_cvmSampleMeasure_finTwoArrow (n : ℕ) :
    (cvmSampleMeasure 2 n).map
        (fun ω : Fin n → Fin 2 → ℝ => fun i => MeasurableEquiv.finTwoArrow (ω i))
      = iidMeasure unitSquareMeasure n := by
  unfold cvmSampleMeasure iidMeasure
  rw [MeasureTheory.Measure.pi_map_pi]
  · congr 1
    funext i
    exact measurePreserving_finTwoArrow_cvmP.map_eq
  · intro i
    exact (MeasurableEquiv.measurable _).aemeasurable



/-- **Measure transport for a measurable event.** The P12 product-sample law of `E` equals the
CvM sample law of the preimage of `E` under the coordinatewise equivalence. -/
theorem measure_iidMeasure_eq_cvmSampleMeasure {n : ℕ} (E : Set (Fin n → ℝ × ℝ))
    (hE : MeasurableSet E) :
    (iidMeasure unitSquareMeasure n) E
      = (cvmSampleMeasure 2 n)
          ((fun ω : Fin n → Fin 2 → ℝ => fun i => MeasurableEquiv.finTwoArrow (ω i)) ⁻¹' E) := by
  rw [← map_cvmSampleMeasure_finTwoArrow n]
  exact @Measure.map_apply (Fin n → Fin 2 → ℝ) (Fin n → ℝ × ℝ)
    (inferInstance) (inferInstance) (cvmSampleMeasure 2 n)
    (fun ω i => MeasurableEquiv.finTwoArrow (ω i))
    (by fun_prop) E hE

/-- A rational corner index at the all-low corner and the origin. -/
def ratZero : RatCvMIndex 2 := (c0 2, ⟨fun _ => 0, by intro k; norm_num⟩)

/-- A pair of rational `c0`-corner indices within `δ` in `cvmDist`. -/
structure QuadRatPair (δ : ℝ) where
  r : RatCvMIndex 2
  s : RatCvMIndex 2
  hr : r.1 = c0 2
  hs : s.1 = c0 2
  hd : cvmDist (cvmRatPoint r) (cvmRatPoint s) < δ
deriving Countable

/-- The countable rational quadrant oscillation. -/
noncomputable def quadrantRatOscillation {n : ℕ} (δ : ℝ) (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  ⨆ p : QuadRatPair δ,
    |cvmProcessRel (lStar 2) n (cvmRatPoint p.r) ω
      - cvmProcessRel (lStar 2) n (cvmRatPoint p.s) ω|

theorem quadrantRatOscillation_le_cvmRatPairSup {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (ω : Fin n → Fin 2 → ℝ) :
    quadrantRatOscillation (n := n) δ ω ≤ cvmRatPairSup (lStar 2) δ hδ.le ω := by
  have : Nonempty (QuadRatPair δ) :=
    ⟨⟨ratZero, ratZero, rfl, rfl, by simpa using hδ⟩⟩
  unfold quadrantRatOscillation cvmRatPairSup
  apply ciSup_le
  intro p
  exact le_ciSup (cvmRatPairSup_bddAbove (lStar 2) δ hδ.le ω)
    ⟨(p.r, p.s), p.hd⟩

theorem measurable_quadrantRatOscillation {n : ℕ} (δ : ℝ) :
    Measurable (quadrantRatOscillation (n := n) δ) := by
  unfold quadrantRatOscillation
  apply Measurable.iSup
  intro p
  exact ((cvmProcessRel_meas (lStar 2) n (cvmRatPoint p.r)).sub
    (cvmProcessRel_meas (lStar 2) n (cvmRatPoint p.s))).abs

theorem quadrantRatOscillation_asymptoticEquicontinuity (t : ℝ) (ht : 0 < t) (η : ℝ)
    (hη : 0 < η) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (cvmSampleMeasure 2 n) {ω | t < quadrantRatOscillation (n := n) δ ω}
        ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    cvmRatPairSup_asymptoticEquicontinuity (d := 2) (by norm_num) (lStar 2) t ht η hη
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  refine le_trans (measure_mono ?_) (hN n hn)
  intro ω hω
  exact lt_of_lt_of_le hω (quadrantRatOscillation_le_cvmRatPairSup δ hδ ω)

/-- The transported (product-sample) rational quadrant oscillation. -/
noncomputable def productQuadrantRatOscillation {n : ℕ} (δ : ℝ)
    (ω : Fin n → ℝ × ℝ) : ℝ :=
  quadrantRatOscillation (n := n) δ (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))

theorem productQuadrantRatOscillation_asymptoticEquicontinuity (t : ℝ) (ht : 0 < t)
    (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (iidMeasure unitSquareMeasure n)
        {ω | t < productQuadrantRatOscillation (n := n) δ ω} ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ := quadrantRatOscillation_asymptoticEquicontinuity t ht η hη
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  have hpre : (fun ω : Fin n → Fin 2 → ℝ => fun i => MeasurableEquiv.finTwoArrow (ω i)) ⁻¹'
      {ω : Fin n → ℝ × ℝ | t < productQuadrantRatOscillation (n := n) δ ω}
      = {ω : Fin n → Fin 2 → ℝ | t < quadrantRatOscillation (n := n) δ ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, productQuadrantRatOscillation]
    have h : (fun i => MeasurableEquiv.finTwoArrow.symm
        (MeasurableEquiv.finTwoArrow (ω i))) = ω := by
      funext i
      exact Equiv.symm_apply_apply _ _
    rw [h]
  have hE : MeasurableSet
      {ω : Fin n → ℝ × ℝ | t < productQuadrantRatOscillation (n := n) δ ω} := by
    apply measurableSet_lt measurable_const
    exact (measurable_quadrantRatOscillation δ).comp (by fun_prop)
  rw [measure_iidMeasure_eq_cvmSampleMeasure _ hE, hpre]
  exact hN n hn

/-- A.e. the P12 product sample lies in the unit square. -/
theorem iidMeasure_unitSquare_ae_mem_square {n : ℕ} :
    ∀ᵐ ω ∂(iidMeasure unitSquareMeasure n),
      ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hcoord : ∀ᵐ p ∂unitSquareMeasure,
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [unitSquareMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  rw [iidMeasure]
  exact Filter.eventually_all.2 (fun i => Measure.tendsto_eval_ae_ae.eventually hcoord)

/-- The continuum quadrant oscillation is a.e. bounded by the full rational sup. -/
theorem quadrantOscillation_le_cvmRatPairSup_ae {n : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂(iidMeasure unitSquareMeasure n),
      quadrantOscillation (n := n) δ (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))
        ≤ cvmRatPairSup (lStar 2) δ hδ.le
            (fun i => MeasurableEquiv.finTwoArrow.symm (ω i)) := by
  filter_upwards [iidMeasure_unitSquare_ae_mem_square (n := n)] with ω hω
  have hcube : ∀ i k, (fun i => MeasurableEquiv.finTwoArrow.symm (ω i)) i k ∈ Set.Icc (0:ℝ) 1 := by
    intro i k
    have hp := hω i
    fin_cases k
    · exact hp.1
    · exact hp.2
  calc quadrantOscillation (n := n) δ (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))
      ≤ cvmOscillationModulus (lStar 2) δ hδ.le
          (fun i => MeasurableEquiv.finTwoArrow.symm (ω i)) :=
        quadrantOscillation_le_cvmOscillationModulus δ hδ _
    _ = cvmRatPairSup (lStar 2) δ hδ.le
          (fun i => MeasurableEquiv.finTwoArrow.symm (ω i)) :=
        cvmOscillationModulus_eq_cvmRatPairSup _ _ _ _ hcube

/-- Tightness of the full rational sup on the P12 product sample. -/
theorem productFullRatSup_asymptoticEquicontinuity (t : ℝ) (ht : 0 < t) (η : ℝ)
    (hη : 0 < η) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (iidMeasure unitSquareMeasure n)
        {ω | t < cvmRatPairSup (lStar 2) δ _hδ.le
          (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))} ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    cvmRatPairSup_asymptoticEquicontinuity (d := 2) (by norm_num) (lStar 2) t ht η hη
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  have hpre : (fun ω : Fin n → Fin 2 → ℝ => fun i => MeasurableEquiv.finTwoArrow (ω i)) ⁻¹'
      {ω : Fin n → ℝ × ℝ | t < cvmRatPairSup (lStar 2) δ hδ.le
        (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))}
      = {ω : Fin n → Fin 2 → ℝ | t < cvmRatPairSup (lStar 2) δ hδ.le ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h : (fun i => MeasurableEquiv.finTwoArrow.symm
        (MeasurableEquiv.finTwoArrow (ω i))) = ω := by
      funext i
      exact Equiv.symm_apply_apply _ _
    rw [h]
  have hE : MeasurableSet
      {ω : Fin n → ℝ × ℝ | t < cvmRatPairSup (lStar 2) δ hδ.le
        (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))} := by
    apply measurableSet_lt measurable_const
    exact (cvmRatPairSup_measurable (lStar 2) δ hδ.le).comp (by fun_prop)
  rw [measure_iidMeasure_eq_cvmSampleMeasure _ hE, hpre]
  exact hN n hn

/-- Tightness of the **continuum** quadrant oscillation on the P12 product sample. -/
theorem productQuadrantOscillation_asymptoticEquicontinuity (t : ℝ) (ht : 0 < t) (η : ℝ)
    (hη : 0 < η) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (iidMeasure unitSquareMeasure n)
        {ω | t < quadrantOscillation (n := n) δ
          (fun i => MeasurableEquiv.finTwoArrow.symm (ω i))} ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ := productFullRatSup_asymptoticEquicontinuity t ht η hη
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  refine le_trans (measure_mono_ae ?_) (hN n hn)
  filter_upwards [quadrantOscillation_le_cvmRatPairSup_ae (n := n) δ hδ] with ω hle hω
  exact lt_of_lt_of_le hω hle

end SteinGate
