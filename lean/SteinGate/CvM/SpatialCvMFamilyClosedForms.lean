/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact O((n+m)²d) Corner-Sum-Free Closed Forms and Window/Monte Carlo Extensions for the Spatial CvM Family

This module derives the exact finite-sample `O((n+m)² d)` corner-sum-free product
closed forms, structural reductions, reflection invariances, irregular-window
extensions, and tie-robust Monte Carlo / bracketing guarantees across the family
of spatial Cramér–von Mises statistics (`TwoSampleCvM`, `KSampleCvM`,
`IsotropyCvM`, `ChangePointCvM`, `ConditionalIndependenceCvM`).

## Positioning

- Consumes `GeneralDCvMProductFormula` (`pairFactorAvg_eq_prod`),
  `GeneralDCvMOmegaBarComputingFormula` (`pairFactorAvg`),
  `GeneralDCvMGeneralCorner` (`pairFactorGen`, `reflectCoord`),
  `GeneralDCvMReflectionInvariance` (`reflectSample`, `InCube_reflect`,
  `pairFactorGen_reflect`), `TwoSampleCvM`, `KSampleCvM`, `IsotropyCvM`,
  `ChangePointCvM`, `ConditionalIndependenceCvM`, `CvMOmegaBarMeasurable`,
  `CvMConsistencyFull`, `CvMCornerBracketing`, and `ExchangeableTupleTieRobust`.
- Establishes corner-sum-free product closed forms for the two-sample, `k`-sample,
  toroidal-shift stationarity, and fixed-split change-point statistics, as well as the
  stratified `O(n²)` rank-count closed form for `conditionalBkrStat`.
- Promotes the irregular-window origin-invariant CSR statistic (`windowLaw`, `pW`,
  `cvmAtCornerW`, `omegaWD`, `exact_window_null_mean`, `window_monteCarlo_valid`)
  and the tie-robust Monte Carlo / corner-orthant bracketing bounds into flat
  `namespace SteinGate`.

## Roadmap

- ✔ Part 1 — Two-sample closed forms & reflection invariance (`integral_edf_mul_edf_gen`,
  `twoSampleCvmAtCorner_computing_formula`, `omegaBarSqDTwoSample_computing_formula`,
  `omegaBarSqDTwoSample_product_formula`, `twoSampleCvmAtCorner_reflect`,
  `omegaBarSqDTwoSample_reflection_invariant`)
- ✔ Part 2 — `k`-sample reduction, product closed form & reflection invariance
  (`kSampleCvmAtCorner_eq_sum_twoSample`, `omegaBarSqDKSample_eq_sum_twoSample`,
  `omegaBarSqDKSample_product_formula`, `omegaBarSqDKSample_reflection_invariant`)
- ✔ Part 3 — Toroidal-shift stationarity reduction & product closed form
  (`InCube_toroidalShiftDataset`, `stationarityCvmAtCorner_eq_sum_twoSample`,
  `omegaBarSqDStationarity_eq_sum_twoSample`, `omegaBarSqDStationarity_product_formula`)
- ✔ Part 4 — Change-point & stratified conditional-independence closed forms
  (`omegaBarSqDChangePoint_eq_twoSample`, `InCube_prefixSample`, `InCube_suffixSample`,
  `omegaBarSqDChangePoint_product_formula`, `omegaBarSqDChangePoint_reflection_invariant`,
  `conditionalBkrStat_computing_formula`)
- ✔ Part 5 — Irregular-window CSR statistic, tie-robust Monte Carlo validity &
  uniform bracketing bounds (`monteCarlo_pValue_size_control`, `monteCarlo_test_valid`,
  `bracketing_cover`, `bracketing_number_le`, `windowLaw`, `pW`, `cvmAtCornerW`, `omegaWD`,
  `integral_edf_window`, `integral_edf_sq_window`, `exact_window_null_mean`,
  `window_monteCarlo_valid`)
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProductFormula
import SteinGate.CvM.TwoSampleCvM
import SteinGate.CvM.KSampleCvM
import SteinGate.CvM.IsotropyCvM
import SteinGate.CvM.ChangePointCvM
import SteinGate.CvM.ConditionalIndependenceCvM
import SteinGate.CvM.GeneralDCvMReflectionInvariance
import SteinGate.CvM.CvMOmegaBarMeasurable
import SteinGate.CvM.CvMRawQuadraticIdentity
import SteinGate.CvM.PointProcessIntensityCvM
import SteinGate.CvM.CopulaGoodnessOfFitCvM
import SteinGate.CvM.CvMCornerBracketing
import SteinGate.Spatial.ExchangeableTupleTieRobust

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ## Part 1: Two-Sample Origin-Invariant Spatial CvM Closed Forms -/

section TwoSampleClosedForms

private lemma twoSample_measurable_ind_gen {d : ℕ} (c : Corner d) (a : ℝ) (k : Fin d) :
    Measurable (fun x : Fin d → ℝ =>
      if (if c k then x k ≤ a else a ≤ x k) then (1 : ℝ) else 0) := by
  by_cases hck : c k
  · simp only [hck, ite_true]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  · simp only [hck]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply k))
      measurable_const measurable_const

private lemma twoSample_measurable_ind_prod_gen {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (i : Fin n) :
    Measurable (fun x : Fin d → ℝ =>
      ∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1 : ℝ) else 0)) :=
  Finset.measurable_prod _ (fun k _ => twoSample_measurable_ind_gen c (X i k) k)

private lemma twoSample_int_indicator_mul_indicator_gen {d : ℕ} (c : Corner d)
    (a b : Fin d → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k, b k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in unitCube d,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1 : ℝ) else 0)) *
      (∏ k : Fin d, (if (if c k then x k ≤ b k else b k ≤ x k) then (1 : ℝ) else 0))
      = pairFactorGen c a b := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1 : ℝ) else 0)) *
      (∏ k : Fin d, (if (if c k then x k ≤ b k else b k ≤ x k) then (1 : ℝ) else 0))
        = ∏ k : Fin d,
          ((if (if c k then x k ≤ a k else a k ≤ x k) then (1 : ℝ) else 0) *
           (if (if c k then x k ≤ b k else b k ≤ x k) then (1 : ℝ) else 0)) := by
    intro x; rw [Finset.prod_mul_distrib]
  simp_rw [hrw]
  show ∫ x, (∏ k : Fin d,
      (if (if c k then x k ≤ a k else a k ≤ x k) then (1 : ℝ) else 0) *
      (if (if c k then x k ≤ b k else b k ≤ x k) then (1 : ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ =>
      (if (if c k then t ≤ a k else a k ≤ t) then (1 : ℝ) else 0) *
      (if (if c k then t ≤ b k else b k ≤ t) then (1 : ℝ) else 0))]
  unfold pairFactorGen
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hak0, hak1⟩ := ha k
  obtain ⟨hbk0, hbk1⟩ := hb k
  by_cases hck : c k
  · simp only [hck, ite_true]
    have hrca : reflectCoord c a k = 1 - a k := by unfold reflectCoord; rw [ite_eq_left hck]
    have hrcb : reflectCoord c b k = 1 - b k := by unfold reflectCoord; rw [ite_eq_left hck]
    rw [hrca, hrcb]
    show ∫ t, (if t ≤ a k then (1 : ℝ) else 0) * (if t ≤ b k then (1 : ℝ) else 0)
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 - max (1 - a k) (1 - b k)
    have hrw2 : (fun t => (if t ≤ a k then (1 : ℝ) else 0) * (if t ≤ b k then (1 : ℝ) else 0))
        = (fun t => if t ≤ min (a k) (b k) then (1 : ℝ) else 0) := by
      funext t
      by_cases h1 : t ≤ a k <;> by_cases h2 : t ≤ b k <;> simp [h1, h2]
    show ∫ t, (fun t => (if t ≤ a k then (1 : ℝ) else 0) * (if t ≤ b k then (1 : ℝ) else 0)) t
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 - max (1 - a k) (1 - b k)
    rw [hrw2]
    have hmin0 : 0 ≤ min (a k) (b k) := le_min hak0 hbk0
    have hminle : min (a k) (b k) ≤ 1 := (min_le_left _ _).trans hak1
    have hind : (fun t => (if t ≤ min (a k) (b k) then (1 : ℝ) else 0))
        = (Set.Iic (min (a k) (b k))).indicator (fun _ => (1 : ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (min (a k) (b k)) = Set.Icc 0 (min (a k) (b k)) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hminle⟩, hta⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmin0]
    have hidentity : max (1 - a k) (1 - b k) = 1 - min (a k) (b k) := by
      rcases le_total (a k) (b k) with h | h <;> simp [h] <;> linarith
    rw [hidentity]; ring
  · simp only [hck]
    have hrca : reflectCoord c a k = a k := by unfold reflectCoord; rw [ite_eq_right hck]
    have hrcb : reflectCoord c b k = b k := by unfold reflectCoord; rw [ite_eq_right hck]
    rw [hrca, hrcb]
    show ∫ t, (if a k ≤ t then (1 : ℝ) else 0) * (if b k ≤ t then (1 : ℝ) else 0)
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 - max (a k) (b k)
    have hrw2 : (fun t => (if a k ≤ t then (1 : ℝ) else 0) * (if b k ≤ t then (1 : ℝ) else 0))
        = (fun t => if max (a k) (b k) ≤ t then (1 : ℝ) else 0) := by
      funext t
      by_cases h1 : a k ≤ t <;> by_cases h2 : b k ≤ t <;> simp [h1, h2]
    show ∫ t, (fun t => (if a k ≤ t then (1 : ℝ) else 0) * (if b k ≤ t then (1 : ℝ) else 0)) t
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 - max (a k) (b k)
    rw [hrw2]
    have hmax0 : 0 ≤ max (a k) (b k) := le_max_of_le_left hak0
    have hmax1 : max (a k) (b k) ≤ 1 := max_le hak1 hbk1
    have hind : (fun t => (if (max (a k) (b k)) ≤ t then (1 : ℝ) else 0))
        = (Set.Ici (max (a k) (b k))).indicator (fun _ => (1 : ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (max (a k) (b k)) = Set.Icc (max (a k) (b k)) 1 := by
      ext t
      constructor
      · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
      · rintro ⟨hat, ht1⟩; exact ⟨⟨hmax0.trans hat, ht1⟩, hat⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmax1]
    ring

private lemma edf_mem_Icc_aux {d n : ℕ} (hn : 0 < n) (c : Corner d) (X : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) : 0 ≤ edf c X x ∧ edf c X x ≤ 1 := by
  unfold edf
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, (div_le_one hn0).mpr ?_⟩
  have hcard : (Finset.univ.filter fun i : Fin n => cornerLe c (X i) x).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i => cornerLe c (X i) x)
  exact_mod_cast hcard

private lemma edf_mem_Icc_all {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    edf c X x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold edf; simp
  · exact edf_mem_Icc_aux hn c X x

private lemma integrable_edf_mul_edf {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) :
    Integrable (fun x => edf c X x * edf c Y x) (volume.restrict (unitCube d)) := by
  refine Integrable.of_bound ((measurable_edf c X).mul (measurable_edf c Y)).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  have h1 := edf_mem_Icc_all c X x
  have h2 := edf_mem_Icc_all c Y x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [mul_nonneg h1.1 h2.1],
    (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Cross-sample product integral of two corner-oriented empirical CDFs over the unit cube,
valid for all sample sizes `n, m` (including `0`) and all dimensions `d`. -/
theorem integral_edf_mul_edf_gen {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    ∫ x in unitCube d, edf c X x * edf c Y x =
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, pairFactorGen c (X i) (Y j) := by
  have hbound : ∀ {k : ℕ} (Z : Fin k → Fin d → ℝ) (i : Fin k) (x : Fin d → ℝ),
      (0 : ℝ) ≤ ∏ r : Fin d, (if (if c r then x r ≤ Z i r else Z i r ≤ x r) then (1 : ℝ) else 0) ∧
      (∏ r : Fin d, (if (if c r then x r ≤ Z i r else Z i r ≤ x r) then (1 : ℝ) else 0)) ≤ 1 := by
    intro k Z i x
    constructor
    · exact Finset.prod_nonneg (fun r _ => by split_ifs <;> norm_num)
    · exact Finset.prod_le_one₀ (fun r _ => by split_ifs <;> norm_num)
        (fun r _ => by split_ifs <;> norm_num)
  have hint : ∀ i : Fin n, ∀ j : Fin m, Integrable
      (fun x =>
        (∏ r : Fin d, (if (if c r then x r ≤ X i r else X i r ≤ x r) then (1 : ℝ) else 0)) *
        (∏ r : Fin d, (if (if c r then x r ≤ Y j r else Y j r ≤ x r) then (1 : ℝ) else 0)))
      (volume.restrict (unitCube d)) := by
    intro i j
    refine Integrable.of_bound
      ((twoSample_measurable_ind_prod_gen c X i).mul
        (twoSample_measurable_ind_prod_gen c Y j)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h1'⟩ := hbound X i x
    obtain ⟨h2, h2'⟩ := hbound Y j x
    exact ⟨by linarith [mul_nonneg h1 h2],
      (mul_le_mul h1' h2' h2 zero_le_one).trans_eq (one_mul 1)⟩
  have hedf : ∀ {k : ℕ} (Z : Fin k → Fin d → ℝ) (x : Fin d → ℝ),
      edf c Z x = (1 / (k : ℝ)) * ∑ i : Fin k,
        ∏ r : Fin d, (if (if c r then x r ≤ Z i r else Z i r ≤ x r) then (1 : ℝ) else 0) := by
    intro k Z x
    unfold edf
    rw [one_div, ← div_eq_inv_mul]
    congr 1
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hiff : cornerLe c (Z i) x ↔ ∀ r, (if c r then x r ≤ Z i r else Z i r ≤ x r) := by
      unfold cornerLe; simp
    classical
    rw [if_congr hiff rfl rfl]
    simp [Finset.prod_boole]
  have hpointwise : ∀ x : Fin d → ℝ,
      edf c X x * edf c Y x =
        (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
          ((∏ r : Fin d, (if (if c r then x r ≤ X i r else X i r ≤ x r) then (1 : ℝ) else 0)) *
           (∏ r : Fin d, (if (if c r then x r ≤ Y j r else Y j r ≤ x r) then (1 : ℝ) else 0))) := by
    intro x
    rw [hedf X x, hedf Y x, ← Finset.sum_mul_sum]
    rw [show ((1 / (n : ℝ)) * ∑ i : Fin n,
          ∏ r : Fin d, (if (if c r then x r ≤ X i r else X i r ≤ x r) then (1 : ℝ) else 0)) *
        ((1 / (m : ℝ)) * ∑ j : Fin m,
          ∏ r : Fin d, (if (if c r then x r ≤ Y j r else Y j r ≤ x r) then (1 : ℝ) else 0))
      = ((1 / (n : ℝ)) * (1 / (m : ℝ))) *
        ((∑ i : Fin n,
            ∏ r : Fin d, (if (if c r then x r ≤ X i r else X i r ≤ x r) then (1 : ℝ) else 0)) *
          (∑ j : Fin m,
            ∏ r : Fin d, (if (if c r then x r ≤ Y j r else Y j r ≤ x r) then (1 : ℝ) else 0)))
      from by ring]
    rw [one_div_mul_one_div]
  simp_rw [hpointwise]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [fun i : Fin n => MeasureTheory.integral_finsetSum
    (μ := (volume : Measure (Fin d → ℝ)).restrict (unitCube d))
    (Finset.univ : Finset (Fin m)) (fun j _ => hint i j)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact twoSample_int_indicator_mul_indicator_gen c (X i) (Y j) (fun k => hX i k) (fun k => hY j k)

/-- **Per-corner two-sample computing formula.** For in-cube samples `X`, `Y`, the
per-corner two-sample CvM functional admits an exact `O((n+m)²)` finite-sum closed form. -/
theorem twoSampleCvmAtCorner_computing_formula {d n m : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    twoSampleCvmAtCorner c X Y =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, pairFactorGen c (X i) (X i')
      - (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, pairFactorGen c (X i) (Y j)
      + (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m, pairFactorGen c (Y j) (Y j') := by
  unfold twoSampleCvmAtCorner twoSampleEdfDiff
  have hexp : (fun x : Fin d → ℝ => (edf c X x - edf c Y x) ^ 2) =
      fun x => edf c X x * edf c X x - 2 * (edf c X x * edf c Y x) + edf c Y x * edf c Y x := by
    funext x; ring
  rw [hexp]
  have hXX := integrable_edf_mul_edf c X X
  have hXY := integrable_edf_mul_edf c X Y
  have hYY := integrable_edf_mul_edf c Y Y
  have step1 : ∫ x in unitCube d,
      (edf c X x * edf c X x - 2 * (edf c X x * edf c Y x) + edf c Y x * edf c Y x)
      = (∫ x in unitCube d, (edf c X x * edf c X x - 2 * (edf c X x * edf c Y x)))
        + ∫ x in unitCube d, edf c Y x * edf c Y x :=
    MeasureTheory.integral_add (hXX.sub (hXY.const_mul 2)) hYY
  have step2 : ∫ x in unitCube d, (edf c X x * edf c X x - 2 * (edf c X x * edf c Y x))
      = (∫ x in unitCube d, edf c X x * edf c X x)
        - ∫ x in unitCube d, 2 * (edf c X x * edf c Y x) :=
    MeasureTheory.integral_sub hXX (hXY.const_mul 2)
  rw [step1, step2,
    MeasureTheory.integral_const_mul,
    integral_edf_mul_edf_gen c X X hX hX,
    integral_edf_mul_edf_gen c X Y hX hY,
    integral_edf_mul_edf_gen c Y Y hY hY]
  have hsqX : (1 / ((n : ℝ) * (n : ℝ))) = 1 / (n : ℝ) ^ 2 := by rw [sq]
  have hsqY : (1 / ((m : ℝ) * (m : ℝ))) = 1 / (m : ℝ) ^ 2 := by rw [sq]
  have h2 : ∀ s : ℝ, 2 * ((1 / ((n : ℝ) * (m : ℝ))) * s) = (2 / ((n : ℝ) * (m : ℝ))) * s := by
    intro s; ring
  rw [hsqX, hsqY, h2]

/-- **Corner-averaged two-sample computing formula.** Averages
`twoSampleCvmAtCorner_computing_formula` over all `2^d` corners via `zimmermanAvg`. -/
theorem omegaBarSqDTwoSample_computing_formula {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample X Y =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, pairFactorAvg (X i) (X i')
      - (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, pairFactorAvg (X i) (Y j)
      + (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m, pairFactorAvg (Y j) (Y j') := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  have hcorner : ∀ c : Corner d, twoSampleCvmAtCorner c X Y =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, pairFactorGen c (X i) (X i')
        - (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, pairFactorGen c (X i) (Y j)
        + (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m, pairFactorGen c (Y j) (Y j') :=
    fun c => twoSampleCvmAtCorner_computing_formula c X Y hX hY
  simp_rw [hcorner]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : (∑ c : Corner d, (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n,
        pairFactorGen c (X i) (X i'))
      = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∑ c : Corner d,
          pairFactorGen c (X i) (X i') := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hterm2 : (∑ c : Corner d, (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
        pairFactorGen c (X i) (Y j))
      = (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, ∑ c : Corner d,
          pairFactorGen c (X i) (Y j) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hterm3 : (∑ c : Corner d, (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m,
        pairFactorGen c (Y j) (Y j'))
      = (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m, ∑ c : Corner d,
          pairFactorGen c (Y j) (Y j') := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  rw [hterm1, hterm2, hterm3, add_div, sub_div]
  congr 1
  · congr 1
    · rw [mul_div_assoc]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div]
      rfl
    · rw [mul_div_assoc]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div]
      rfl
  · rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_div]
    rfl

/-- **Exact `O((n+m)² d)` corner-sum-free product closed form for `omegaBarSqDTwoSample`.**
Substitutes `pairFactorAvg_eq_prod` to eliminate the `2^d` corner sum completely. -/
theorem omegaBarSqDTwoSample_product_formula {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample X Y =
      (1 / 2 ^ d) *
        ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∏ k : Fin d, (1 - |X i k - X i' k|)
          - (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
              ∏ k : Fin d, (1 - |X i k - Y j k|)
          + (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m,
              ∏ k : Fin d, (1 - |Y j k - Y j' k|)) := by
  rw [omegaBarSqDTwoSample_computing_formula X Y hX hY]
  simp_rw [pairFactorAvg_eq_prod]
  have hpull : ∀ {p q : ℕ} (A : Fin p → Fin d → ℝ) (B : Fin q → Fin d → ℝ),
      ∑ i : Fin p, ∑ j : Fin q, (1 / (2 : ℝ) ^ d) * ∏ k : Fin d, (1 - |A i k - B j k|) =
        (1 / (2 : ℝ) ^ d) * ∑ i : Fin p, ∑ j : Fin q, ∏ k : Fin d, (1 - |A i k - B j k|) := by
    intro p q A B
    have hinner : ∀ i : Fin p,
        ∑ j : Fin q, (1 / (2 : ℝ) ^ d) * ∏ k : Fin d, (1 - |A i k - B j k|) =
          (1 / (2 : ℝ) ^ d) * ∑ j : Fin q, ∏ k : Fin d, (1 - |A i k - B j k|) :=
      fun i => (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    exact (Finset.mul_sum _ _ _).symm
  rw [hpull X X, hpull X Y, hpull Y Y]
  ring

/-- Per-corner two-sample reflection covariance: reflecting both samples through corner `b`
transfers corner `c` to `xorCorner c b`. -/
theorem twoSampleCvmAtCorner_reflect {d n m : ℕ} (c b : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    twoSampleCvmAtCorner c (reflectSample b X) (reflectSample b Y) =
      twoSampleCvmAtCorner (xorCorner c b) X Y := by
  rw [twoSampleCvmAtCorner_computing_formula c (reflectSample b X) (reflectSample b Y)
      (InCube_reflect b hX) (InCube_reflect b hY),
    twoSampleCvmAtCorner_computing_formula (xorCorner c b) X Y hX hY]
  simp_rw [reflectSample, pairFactorGen_reflect c b]

/-- **Origin-reflection invariance of `omegaBarSqDTwoSample`.** Simultaneous reflection of both
samples through any corner `b` leaves the `2^d`-corner average unchanged. -/
theorem omegaBarSqDTwoSample_reflection_invariant {d n m : ℕ} (b : Corner d)
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample (reflectSample b X) (reflectSample b Y) = omegaBarSqDTwoSample X Y := by
  unfold omegaBarSqDTwoSample
  simp_rw [show ∀ c : Corner d,
      twoSampleCvmAtCorner c (reflectSample b X) (reflectSample b Y) =
        twoSampleCvmAtCorner (xorCorner c b) X Y
    from fun c => twoSampleCvmAtCorner_reflect c b X Y hX hY]
  unfold zimmermanAvg
  apply congrArg (fun s : ℝ => s / 2 ^ d)
  apply Fintype.sum_bijective (xorCorner b) (xorCorner_involutive b).bijective
    (fun c : Corner d => twoSampleCvmAtCorner (xorCorner c b) X Y)
    (fun c : Corner d => twoSampleCvmAtCorner c X Y)
  intro c
  rw [xorCorner_comm]

end TwoSampleClosedForms

/-! ## Part 2: `k`-Sample Origin-Invariant Spatial CvM Closed Forms -/

section KSampleClosedForms

private lemma sum_sq_sub_mean_eq {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    ∑ r : Fin k, (f r - (∑ s : Fin k, f s) / (k : ℝ)) ^ 2 =
      (1 / (2 * (k : ℝ))) * ∑ r : Fin k, ∑ s : Fin k, (f r - f s) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set S : ℝ := ∑ s : Fin k, f s
  set Q : ℝ := ∑ r : Fin k, (f r) ^ 2
  have hL_pt : ∀ r : Fin k, (f r - S / (k : ℝ)) ^ 2 =
      (f r) ^ 2 - 2 * (S / (k : ℝ)) * f r + (S / (k : ℝ)) ^ 2 := fun r => by ring
  have hL : ∑ r : Fin k, (f r - S / (k : ℝ)) ^ 2 = Q - S ^ 2 / (k : ℝ) := by
    simp_rw [hL_pt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change Q - 2 * (S / (k : ℝ)) * S + (k : ℝ) * (S / (k : ℝ)) ^ 2 = Q - S ^ 2 / (k : ℝ)
    field_simp [hk0]
    ring
  have hR_pt : ∀ r s : Fin k, (f r - f s) ^ 2 = (f r) ^ 2 - 2 * f r * f s + (f s) ^ 2 :=
    fun r s => by ring
  have hR_inner : ∀ r : Fin k, ∑ s : Fin k, (f r - f s) ^ 2 =
      (k : ℝ) * (f r) ^ 2 - (2 * f r) * S + Q := by
    intro r
    simp_rw [hR_pt r]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ s : Fin k, 2 * f r * f s = (2 * f r) * S := by
      rw [← Finset.mul_sum]
    rw [hmul]
  have hR_outer : ∑ r : Fin k, ∑ s : Fin k, (f r - f s) ^ 2 =
      2 * (k : ℝ) * Q - 2 * S ^ 2 := by
    simp_rw [hR_inner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul2 : ∑ r : Fin k, (2 * f r) * S = 2 * S ^ 2 := by
      have hrw : ∀ r : Fin k, (2 * f r) * S = (2 * S) * f r := fun r => by ring
      simp_rw [hrw]
      rw [← Finset.mul_sum]
      change (2 * S) * S = 2 * S ^ 2
      ring
    rw [hmul2]
    change (k : ℝ) * Q - 2 * S ^ 2 + (k : ℝ) * Q = 2 * (k : ℝ) * Q - 2 * S ^ 2
    ring
  rw [hL, hR_outer]
  field_simp [hk0]

private lemma kSampleEdf_mem_Icc {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) : edf c X x ∈ Set.Icc (0 : ℝ) 1 :=
  edf_mem_Icc_all c X x

private lemma kSampleEdfMean_mem_Icc {d n k : ℕ} (hk : 0 < k) (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    kSampleEdfMean c X x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold kSampleEdfMean
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun s _ => (kSampleEdf_mem_Icc c (X s) x).1) hkpos.le
  · rw [div_le_one hkpos]
    calc ∑ s : Fin k, edf c (X s) x
        ≤ ∑ _s : Fin k, (1 : ℝ) := Finset.sum_le_sum fun s _ => (kSampleEdf_mem_Icc c (X s) x).2
      _ = (k : ℝ) := by simp

private lemma integrable_unitCube_sq_diff_of_Icc {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf_bdd : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg_bdd : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => (f x - g x) ^ 2) (volume.restrict (unitCube d)) := by
  refine Integrable.of_bound ((hf.sub hg).pow_const 2).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  have h1 := hf_bdd x
  have h2 := hg_bdd x
  have hsq : (f x - g x) ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - (f x - g x)) * (1 + (f x - g x)) :=
      mul_nonneg (by linarith [h1.2, h2.1]) (by linarith [h1.1, h2.2])
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsq

/-- **Per-corner `k`-sample reduction to pairwise two-sample functionals.** Holds without
requiring `InCube`, by pulling the finite sample sum and `1 / (2k)` across the `unitCube d`
integral. -/
theorem kSampleCvmAtCorner_eq_sum_twoSample {d n k : ℕ} (hk : 0 < k) (c : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) :
    kSampleCvmAtCorner c X =
      (1 / (2 * (k : ℝ))) * ∑ r : Fin k, ∑ s : Fin k, twoSampleCvmAtCorner c (X r) (X s) := by
  have hmean_meas : Measurable (fun x : Fin d → ℝ => kSampleEdfMean c X x) := by
    unfold kSampleEdfMean
    exact (Finset.univ.measurable_sum (fun s _ => measurable_edf c (X s))).div_const _
  have hint1 : ∀ r : Fin k, Integrable
      (fun x => (edf c (X r) x - kSampleEdfMean c X x) ^ 2) (volume.restrict (unitCube d)) :=
    fun r => integrable_unitCube_sq_diff_of_Icc (measurable_edf c (X r)) hmean_meas
      (kSampleEdf_mem_Icc c (X r)) (kSampleEdfMean_mem_Icc hk c X)
  have hint2 : ∀ r s : Fin k, Integrable
      (fun x => (edf c (X r) x - edf c (X s) x) ^ 2) (volume.restrict (unitCube d)) :=
    fun r s => integrable_unitCube_sq_diff_of_Icc (measurable_edf c (X r)) (measurable_edf c (X s))
      (kSampleEdf_mem_Icc c (X r)) (kSampleEdf_mem_Icc c (X s))
  unfold kSampleCvmAtCorner
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun r _ => hint1 r)]
  have hpt : ∀ x : Fin d → ℝ,
      ∑ r : Fin k, (edf c (X r) x - kSampleEdfMean c X x) ^ 2 =
        (1 / (2 * (k : ℝ))) * ∑ r : Fin k, ∑ s : Fin k, (edf c (X r) x - edf c (X s) x) ^ 2 :=
    fun x => sum_sq_sub_mean_eq hk (fun r => edf c (X r) x)
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun r _ =>
      MeasureTheory.integrable_finsetSum _ (fun s _ => hint2 r s))]
  simp_rw [fun r : Fin k => MeasureTheory.integral_finsetSum
    (μ := (volume : Measure (Fin d → ℝ)).restrict (unitCube d))
    (Finset.univ : Finset (Fin k)) (fun s _ => hint2 r s)]
  rfl

/-- **Corner-averaged `k`-sample reduction to pairwise two-sample statistics.** -/
theorem omegaBarSqDKSample_eq_sum_twoSample {d n k : ℕ} (hk : 0 < k)
    (X : Fin k → Fin n → Fin d → ℝ) :
    omegaBarSqDKSample X =
      (1 / (2 * (k : ℝ))) * ∑ r : Fin k, ∑ s : Fin k, omegaBarSqDTwoSample (X r) (X s) := by
  unfold omegaBarSqDKSample omegaBarSqDTwoSample zimmermanAvg
  simp_rw [kSampleCvmAtCorner_eq_sum_twoSample hk]
  rw [← Finset.mul_sum]
  have hcomm : ∑ c : Corner d, ∑ r : Fin k, ∑ s : Fin k, twoSampleCvmAtCorner c (X r) (X s) =
      ∑ r : Fin k, ∑ s : Fin k, ∑ c : Corner d, twoSampleCvmAtCorner c (X r) (X s) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  rw [hcomm, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_div]

/-- **Exact `O(k² n² d)` corner-sum-free product closed form for `omegaBarSqDKSample`.** -/
theorem omegaBarSqDKSample_product_formula {d n k : ℕ} (hk : 0 < k)
    (X : Fin k → Fin n → Fin d → ℝ) (hX : ∀ r, InCube (X r)) :
    omegaBarSqDKSample X =
      (1 / (2 * (k : ℝ) * 2 ^ d)) * ∑ r : Fin k, ∑ s : Fin k,
        ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∏ l : Fin d, (1 - |X r i l - X r i' l|)
          - (2 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∏ l : Fin d, (1 - |X r i l - X s j l|)
          + (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
              ∏ l : Fin d, (1 - |X s j l - X s j' l|)) := by
  rw [omegaBarSqDKSample_eq_sum_twoSample hk X]
  have htwo : ∀ r s : Fin k,
      omegaBarSqDTwoSample (X r) (X s) =
        (1 / (2 : ℝ) ^ d) *
          ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∏ l : Fin d, (1 - |X r i l - X r i' l|)
            - (2 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
                ∏ l : Fin d, (1 - |X r i l - X s j l|)
            + (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
                ∏ l : Fin d, (1 - |X s j l - X s j' l|)) := by
    intro r s
    rw [omegaBarSqDTwoSample_product_formula (X r) (X s) (hX r) (hX s), ← sq (n : ℝ)]
  have hinner : ∀ r : Fin k,
      ∑ s : Fin k, omegaBarSqDTwoSample (X r) (X s) =
        (1 / (2 : ℝ) ^ d) * ∑ s : Fin k,
          ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∏ l : Fin d, (1 - |X r i l - X r i' l|)
            - (2 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
                ∏ l : Fin d, (1 - |X r i l - X s j l|)
            + (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
                ∏ l : Fin d, (1 - |X s j l - X s j' l|)) := by
    intro r
    simp_rw [htwo r]
    exact (Finset.mul_sum _ _ _).symm
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]

/-- **Origin-reflection invariance of `omegaBarSqDKSample`.** Simultaneous reflection of all
`k` samples through any corner `b` preserves `omegaBarSqDKSample`. -/
theorem omegaBarSqDKSample_reflection_invariant {d n k : ℕ} (b : Corner d)
    (X : Fin k → Fin n → Fin d → ℝ) (hX : ∀ r, InCube (X r)) :
    omegaBarSqDKSample (fun r => reflectSample b (X r)) = omegaBarSqDKSample X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold omegaBarSqDKSample zimmermanAvg kSampleCvmAtCorner
    simp
  · rw [omegaBarSqDKSample_eq_sum_twoSample hk, omegaBarSqDKSample_eq_sum_twoSample hk]
    refine congrArg ((1 / (2 * (k : ℝ))) * ·) ?_
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    exact omegaBarSqDTwoSample_reflection_invariant b (X r) (X s) (hX r) (hX s)

end KSampleClosedForms

/-! ## Part 3: Toroidal-Shift Stationarity / Isotropy Spatial CvM Closed Forms -/

section StationarityClosedForms

/-- Toroidal wrapping via `Int.fract` always places every coordinate in `[0, 1) ⊆ [0, 1]`. -/
theorem InCube_toroidalShiftDataset {d n : ℕ} (X : Fin n → Fin d → ℝ) (s : Fin d → ℝ) :
    InCube (toroidalShiftDataset X s) :=
  fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **Per-corner toroidal-shift stationarity reduction to two-sample functionals.** -/
theorem stationarityCvmAtCorner_eq_sum_twoSample {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) :
    stationarityCvmAtCorner c X S =
      ∑ s ∈ S, twoSampleCvmAtCorner c X (toroidalShiftDataset X s) :=
  rfl

/-- **Corner-averaged toroidal-shift stationarity reduction to two-sample statistics.** -/
theorem omegaBarSqDStationarity_eq_sum_twoSample {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) :
    omegaBarSqDStationarity X S =
      ∑ s ∈ S, omegaBarSqDTwoSample X (toroidalShiftDataset X s) := by
  unfold omegaBarSqDStationarity omegaBarSqDTwoSample zimmermanAvg
  simp_rw [stationarityCvmAtCorner_eq_sum_twoSample]
  rw [Finset.sum_comm, Finset.sum_div]

/-- **Exact `O(|S| n² d)` corner-sum-free product closed form for `omegaBarSqDStationarity`.** -/
theorem omegaBarSqDStationarity_product_formula {d n : ℕ}
    (X : Fin n → Fin d → ℝ) (S : Finset (Fin d → ℝ)) (hX : InCube X) :
    omegaBarSqDStationarity X S =
      (1 / 2 ^ d) * ∑ s ∈ S,
        ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, ∏ k : Fin d, (1 - |X i k - X i' k|)
          - (2 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
              ∏ k : Fin d, (1 - |X i k - toroidalShiftDataset X s j k|)
          + (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ j' : Fin n,
              ∏ k : Fin d, (1 - |toroidalShiftDataset X s j k - toroidalShiftDataset X s j' k|)) := by
  rw [omegaBarSqDStationarity_eq_sum_twoSample]
  simp_rw [fun s : Fin d → ℝ =>
    omegaBarSqDTwoSample_product_formula X (toroidalShiftDataset X s) hX
      (InCube_toroidalShiftDataset X s)]
  rw [← Finset.mul_sum]
  simp_rw [← sq (n : ℝ)]

end StationarityClosedForms

/-! ## Part 4: Fixed-Split Change-Point & Stratified Conditional Independence Closed Forms -/

section ChangePointAndConditionalClosedForms

/-- **Fixed-split change-point reduction to the two-sample statistic.** -/
theorem omegaBarSqDChangePoint_eq_twoSample {d N k : ℕ} (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) :
    omegaBarSqDChangePoint hk X =
      omegaBarSqDTwoSample (prefixSample X k hk) (suffixSample X k hk) :=
  rfl

/-- Prefix slicing preserves `InCube`. -/
theorem InCube_prefixSample {d N k : ℕ} (hk : k ≤ N) {X : Fin N → Fin d → ℝ}
    (hX : InCube X) : InCube (prefixSample X k hk) :=
  fun i r => hX (Fin.castLE hk i) r

/-- Suffix slicing preserves `InCube`. -/
theorem InCube_suffixSample {d N k : ℕ} (hk : k ≤ N) {X : Fin N → Fin d → ℝ}
    (hX : InCube X) : InCube (suffixSample X k hk) :=
  fun i r => hX (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)) r

/-- **Exact `O(N² d)` corner-sum-free product closed form for `omegaBarSqDChangePoint`.** -/
theorem omegaBarSqDChangePoint_product_formula {d N k : ℕ} (hk : k ≤ N)
    (X : Fin N → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqDChangePoint hk X =
      (1 / 2 ^ d) *
        ((1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ i' : Fin k,
            ∏ l : Fin d, (1 - |prefixSample X k hk i l - prefixSample X k hk i' l|)
          - (2 / ((k : ℝ) * ((N - k : ℕ) : ℝ))) * ∑ i : Fin k, ∑ j : Fin (N - k),
            ∏ l : Fin d, (1 - |prefixSample X k hk i l - suffixSample X k hk j l|)
          + (1 / ((N - k : ℕ) : ℝ) ^ 2) * ∑ j : Fin (N - k), ∑ j' : Fin (N - k),
            ∏ l : Fin d, (1 - |suffixSample X k hk j l - suffixSample X k hk j' l|)) := by
  rw [omegaBarSqDChangePoint_eq_twoSample]
  exact omegaBarSqDTwoSample_product_formula (prefixSample X k hk) (suffixSample X k hk)
    (InCube_prefixSample hk hX) (InCube_suffixSample hk hX)

/-- **Origin-reflection invariance of `omegaBarSqDChangePoint`.** -/
theorem omegaBarSqDChangePoint_reflection_invariant {d N k : ℕ} (b : Corner d)
    (hk : k ≤ N) (X : Fin N → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqDChangePoint hk (reflectSample b X) = omegaBarSqDChangePoint hk X := by
  rw [omegaBarSqDChangePoint_eq_twoSample, omegaBarSqDChangePoint_eq_twoSample]
  exact omegaBarSqDTwoSample_reflection_invariant b (prefixSample X k hk) (suffixSample X k hk)
    (InCube_prefixSample hk hX) (InCube_suffixSample hk hX)

/-- **Exact `O(|σ| n²)` rank-count computing formula for `conditionalBkrStat`.** Sums the
per-stratum Blum–Kiefer–Rosenblatt rank-count computing formula `bkrStat_computing_formula`
over all strata `z : σ`. -/
theorem conditionalBkrStat_computing_formula {σ : Type*} [Fintype σ] {n : ℕ} (hn : 0 < n)
    (X Y : σ → Fin n → Unit → ℝ) :
    conditionalBkrStat X Y =
      ∑ z : σ, (∑ k : Fin n,
          ((n : ℝ) * (jointRankCount (X z) (Y z) Finset.univ k () : ℝ)
            - (rankCountX (X z) Finset.univ k () : ℝ) *
              (rankCountY (Y z) Finset.univ k () : ℝ)) ^ 2) / (n : ℝ) ^ 5 := by
  unfold conditionalBkrStat
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [bkrStat_computing_formula (X z) (Y z) (Finset.univ : Finset (Fin n)) hs ()]
  simp [Finset.card_univ, Fintype.card_fin]

end ChangePointAndConditionalClosedForms

/-! ## Part 5: Irregular-Window CSR Statistic, Tie-Robust Monte Carlo Calibration & Bracketing -/

section MonteCarlo

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} [NeZero m]

/-- **Conditional Monte Carlo rank theorem.** For an independent, identically distributed tuple of
measurable real statistics, the exceedance-count `p`-value of coordinate `0` is valid at every
level, with no tie assumption. -/
theorem monteCarlo_pValue_size_control {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Fin m → Ω → ℝ) (hTmeas : ∀ i, Measurable (T i))
    (hind : iIndepFun T P) (hid : ∀ i, IdentDistrib (T i) (T 0) P P)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | tuplePValue T 0 ω ≤ a} ≤ ENNReal.ofReal a := by
  apply tuplePValue_size_control_of_swap_invariant T hTmeas _ a ha0 ha1
  intro i
  have hmeas : ∀ j, AEMeasurable (T j) P := fun j => (hTmeas j).aemeasurable
  have h1 := hind.map_fun_eq_pi_map hmeas
  have hσ := hind.precomp (g := Equiv.swap (0 : Fin m) i) (Equiv.injective _)
  have h2 := hσ.map_fun_eq_pi_map (fun j => hmeas _)
  rw [h1, h2]
  congr 1
  funext j
  exact ((hid j).map_eq).trans ((hid (Equiv.swap 0 i j)).map_eq.symm)

/-- **The Monte Carlo test.** Let `Z₀, …, Z_B` be i.i.d. random patterns (the observed pattern and
`B` simulated null patterns) and `S` any measurable statistic. Then the plus-one `p`-value of
`S(Z₀)` among `S(Z₀), …, S(Z_B)` is valid at every level. -/
theorem monteCarlo_test_valid {β : Type*} [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Fin m → Ω → β) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (S : β → ℝ) (hS : Measurable S) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | tuplePValue (fun i ω => S (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a := by
  refine monteCarlo_pValue_size_control (fun i ω => S (Z i ω)) (fun i => hS.comp (hZ i)) ?_ ?_
    a ha0 ha1
  · exact hind.comp (fun _ => S) (fun _ => hS)
  · intro i
    exact (hid i).comp hS

end MonteCarlo

section Bracketing

variable {d : ℕ}

/-- **Bracketing cover.** For every probability law `P` on `ℝ^d` and `M ≥ 2` there is a family
of at most `2^d · M^d` brackets (indexed by a corner `c` and `κ : Fin d → Fin M`), each of
`L¹(P)`-width at most `d/M`, such that the indicator of every corner orthant lies in one of them. -/
theorem bracketing_cover (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ) (hM : 2 ≤ M) :
    ∃ B : Finset (Corner d × (Fin d → Fin M)),
      B.card ≤ 2 ^ d * M ^ d ∧
      (∀ j : CvMIndex d, ∃ b ∈ B, b.1 = j.1 ∧ ∀ a,
          tensorLow P M hM b.1 b.2 a ≤ cvmInd j a ∧ cvmInd j a ≤ tensorUp P M hM b.1 b.2 a) ∧
      (∀ b ∈ B, ∫ a, (tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) ∂P
          ≤ (d : ℝ) / (M : ℝ)) := by
  refine ⟨Finset.univ, ?_, ?_, ?_⟩
  · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Corner]
  · intro j
    obtain ⟨κ, hκ⟩ := exists_tensor_bracket P M hM j
    exact ⟨(j.1, κ), Finset.mem_univ _, rfl, hκ⟩
  · intro b _
    exact tensor_integral_width P M hM b.1 b.2

/-- **Uniform bracketing bound** (`d ≥ 1`, `ε > 0`): at most `2^d (⌈d/ε⌉ + 1)^d` brackets of
`L¹(P)`-width at most `ε` cover the class of corner orthants. -/
theorem bracketing_number_le (hd : 1 ≤ d) (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (B : Finset (Corner d × (Fin d → Fin M))),
      B.card ≤ 2 ^ d * (⌈(d : ℝ) / ε⌉₊ + 1) ^ d ∧
      (∀ j : CvMIndex d, ∃ b ∈ B, b.1 = j.1 ∧ ∀ a,
          tensorLow P M hM b.1 b.2 a ≤ cvmInd j a ∧ cvmInd j a ≤ tensorUp P M hM b.1 b.2 a) ∧
      (∀ b ∈ B, ∫ a, (tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) ∂P ≤ ε) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hceil : 1 ≤ ⌈(d : ℝ) / ε⌉₊ := by
    rw [Nat.one_le_ceil_iff]; positivity
  set N := ⌈(d : ℝ) / ε⌉₊ with hN
  have hM : 2 ≤ N + 1 := by omega
  obtain ⟨B, hBcard, hcov, hwidth⟩ := bracketing_cover P (N + 1) hM
  refine ⟨N + 1, hM, B, ?_, hcov, ?_⟩
  · exact hBcard
  · intro b hb
    refine (hwidth b hb).trans ?_
    have h1 : (d : ℝ) / ε ≤ N := Nat.le_ceil _
    have h2 : (d : ℝ) ≤ ε * N := by
      have := (div_le_iff₀ hε).1 h1
      linarith
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

end Bracketing

section GenericWindowHelpers

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

private theorem winIntegralEvalPi (Q : Measure α) [IsProbabilityMeasure Q] (i : Fin n) (f : α → ℝ)
    (hf : AEStronglyMeasurable f Q) :
    ∫ X : Fin n → α, f (X i) ∂(Measure.pi fun _ : Fin n => Q) = ∫ a, f a ∂Q := by
  have h := measurePreserving_eval (fun _ : Fin n => Q) i
  have h2 : ∫ X : Fin n → α, f (X i) ∂(Measure.pi fun _ : Fin n => Q)
      = ∫ a, f a ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => Q)) :=
    (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf)).symm
  rw [h.map_eq] at h2
  exact h2

private theorem winIndepFunEvalPi (Q : Measure α) [IsProbabilityMeasure Q] {i j : Fin n}
    (hij : i ≠ j) {f : α → ℝ} (hf : Measurable f) :
    IndepFun (fun X : Fin n → α => f (X i)) (fun X => f (X j)) (Measure.pi fun _ : Fin n => Q) := by
  have := iIndepFun_pi (μ := fun _ : Fin n => Q) (X := fun _ => f) (fun _ => hf.aemeasurable)
  exact this.indepFun hij

private theorem winIntegralSqAvg (Q : Measure α) [IsProbabilityMeasure Q] (hn : 0 < n) (h : α → ℝ)
    (hm : Measurable h) (C : ℝ) (hb : ∀ a, |h a| ≤ C) (h0 : ∫ a, h a ∂Q = 0) :
    ∫ X : Fin n → α, ((1 / (n : ℝ)) * ∑ i, h (X i)) ^ 2 ∂(Measure.pi fun _ : Fin n => Q)
      = (1 / (n : ℝ)) * ∫ a, (h a) ^ 2 ∂Q := by
  set μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n => Q with hμ
  have hexp : ∀ X : Fin n → α, ((1 / (n : ℝ)) * ∑ i, h (X i)) ^ 2
      = (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, h (X i) * h (X j) := by
    intro X
    rw [mul_pow, sq (∑ i, h (X i)), Finset.sum_mul_sum, one_div_pow]
  have hmi : ∀ i : Fin n, Measurable (fun X : Fin n → α => h (X i)) :=
    fun i => hm.comp (measurable_pi_apply i)
  have hint : ∀ i j : Fin n, Integrable (fun X : Fin n → α => h (X i) * h (X j)) μ := by
    intro i j
    refine Integrable.of_bound ((hmi i).mul (hmi j)).aestronglyMeasurable (C * C) ?_
    filter_upwards with X
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (X i)))
  have hval : ∀ i j : Fin n,
      ∫ X, h (X i) * h (X j) ∂μ = if i = j then ∫ a, (h a) ^ 2 ∂Q else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have := winIntegralEvalPi (n := n) Q i (fun a => h a * h a) (hm.mul hm).aestronglyMeasurable
      rw [show ∫ a, (h a) ^ 2 ∂Q = ∫ a, h a * h a ∂Q by simp only [sq]]
      exact this
    · rw [ite_eq_right hij]
      have hind := winIndepFunEvalPi (n := n) Q hij hm
      have := hind.integral_fun_mul_eq_mul_integral (hmi i).aestronglyMeasurable
        (hmi j).aestronglyMeasurable
      rw [this]
      have e1 : ∫ X, h (X i) ∂μ = 0 := by
        rw [hμ, winIntegralEvalPi Q i h hm.aestronglyMeasurable]; exact h0
      show (∫ X, h (X i) ∂μ) * (∫ X, h (X j) ∂μ) = 0
      rw [e1, zero_mul]
  simp_rw [hexp]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  have : ∀ i : Fin n, ∫ X, ∑ j, h (X i) * h (X j) ∂μ = ∫ a, (h a) ^ 2 ∂Q := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    simp_rw [hval i]
    simp
  simp_rw [this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end GenericWindowHelpers

section WindowStatisticSection

variable {d n : ℕ}

/-- Conditional complete spatial randomness on `W`: `|W|⁻¹ · Leb|_W`. -/
noncomputable abbrev windowLaw (W : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) := volume[|W]

/-- `p_{W,c}(x) = P_W{a : a ∈ A_c(x)}`. -/
noncomputable def pW (W : Set (Fin d → ℝ)) (c : Corner d) (x : Fin d → ℝ) : ℝ :=
  (windowLaw W).real {a | cornerLe c a x}

/-- Corner functional with the window-specific centering. -/
noncomputable def cvmAtCornerW (W : Set (Fin d → ℝ)) (c : Corner d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, (edf c X x - pW W c x) ^ 2

/-- Window-specific corner-averaged statistic: `T_{n,W} = n · omegaWD W`. -/
noncomputable def omegaWD (W : Set (Fin d → ℝ)) (X : Fin n → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => cvmAtCornerW W c X)

private theorem winMeasurableSetCornerLePair (c : Corner d) :
    MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | cornerLe c q.1 q.2} := by
  have hset : {q : (Fin d → ℝ) × (Fin d → ℝ) | cornerLe c q.1 q.2}
      = ⋂ k : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) |
          if c k then q.2 k ≤ q.1 k else q.1 k ≤ q.2 k} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, cornerLe]
  rw [hset]
  refine MeasurableSet.iInter (fun k => ?_)
  have h1 : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  rcases Bool.eq_false_or_eq_true (c k) with hck | hck
  · simp only [hck, ite_true]
    exact measurableSet_le h2 h1
  · simp only [hck, Bool.false_eq_true, ite_false]
    exact measurableSet_le h1 h2

private theorem winMeasurableSetCornerLeLeft (c : Corner d) (x : Fin d → ℝ) :
    MeasurableSet {a : Fin d → ℝ | cornerLe c a x} :=
  (winMeasurableSetCornerLePair c).preimage (measurable_id.prodMk measurable_const)

/-- `pW W c` is measurable as a function of the evaluation point `x`. -/
theorem measurable_pW (W : Set (Fin d → ℝ)) (c : Corner d) : Measurable (pW W c) := by
  have hS : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | cornerLe c q.2 q.1} :=
    (winMeasurableSetCornerLePair c).preimage measurable_swap
  have := (measurable_measure_prodMk_left (ν := windowLaw W) hS).ennreal_toReal
  exact this

/-- `pW W c x` is nonnegative. -/
theorem pW_nonneg (W : Set (Fin d → ℝ)) (c : Corner d) (x : Fin d → ℝ) : 0 ≤ pW W c x :=
  measureReal_nonneg

/-- `pW W c x ≤ 1` when `windowLaw W` is a probability measure. -/
theorem pW_le_one (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)] (c : Corner d)
    (x : Fin d → ℝ) : pW W c x ≤ 1 := by
  unfold pW
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- **`p_{W,c}(x) = |W ∩ A_c(x)| / |W|`.** -/
theorem pW_eq_ratio (W : Set (Fin d → ℝ)) (hW : MeasurableSet W) (c : Corner d)
    (x : Fin d → ℝ) :
    pW W c x = ((volume W)⁻¹ * volume (W ∩ {a | cornerLe c a x})).toReal := by
  unfold pW
  rw [measureReal_def, cond_apply hW]

/-- When `W = unitCube d`, `windowLaw` reduces to `volume.restrict (unitCube d)`. -/
theorem windowLaw_unitCube : windowLaw (unitCube d) = volume.restrict (unitCube d) := by
  have hP : IsProbabilityMeasure (volume.restrict (unitCube d)) :=
    inferInstanceAs (IsProbabilityMeasure (cvmP d))
  have hv : volume (unitCube d) = 1 := by
    have := hP.measure_univ
    rwa [Measure.restrict_apply_univ] at this
  unfold windowLaw ProbabilityTheory.cond
  rw [hv]; simp

/-- When `W = unitCube d`, `pW` agrees with `cornerCdf` on the unit cube. -/
theorem pW_unitCube (c : Corner d) (x : Fin d → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    pW (unitCube d) c x = cornerCdf c x := by
  have hmean := cvmInd_mean ((c, fun k => ⟨x k, hx k⟩) : CvMIndex d)
  have hset : MeasurableSet {a : Fin d → ℝ | cornerLe c a x} := winMeasurableSetCornerLeLeft c x
  have h1 : (volume.restrict (unitCube d)).real {a | cornerLe c a x}
      = ∫ a, (if cornerLe c a x then (1 : ℝ) else 0) ∂(volume.restrict (unitCube d)) := by
    rw [← integral_indicator_one hset]
    congr 1
    funext a
    simp [Set.indicator_apply]
  unfold pW
  rw [windowLaw_unitCube, h1]
  exact hmean

/-- When `W = unitCube d`, `cvmAtCornerW` agrees with `cvmAtCorner`. -/
theorem cvmAtCornerW_unitCube (c : Corner d) (X : Fin n → Fin d → ℝ) :
    cvmAtCornerW (unitCube d) c X = cvmAtCorner c X := by
  unfold cvmAtCornerW cvmAtCorner
  have hmeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  refine setIntegral_congr_fun hmeas (fun x hx => ?_)
  rw [pW_unitCube c x (fun k => hx k (Set.mem_univ k))]

/-- **The window statistic for `W = [0,1]^d` is the cube statistic.** -/
theorem omegaWD_unitCube (X : Fin n → Fin d → ℝ) : omegaWD (unitCube d) X = omegaBarSqD X := by
  unfold omegaWD omegaBarSqD
  simp_rw [cvmAtCornerW_unitCube]

private theorem winEdfEqAvg (c : Corner d) (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    edf c X x = (1 / (n : ℝ)) * ∑ i, (if cornerLe c (X i) x then (1 : ℝ) else 0) := by
  unfold edf
  rw [Finset.card_filter]
  push_cast
  rw [one_div, ← div_eq_inv_mul]

private theorem winPW_eq_integral (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)]
    (c : Corner d) (x : Fin d → ℝ) :
    pW W c x = ∫ a, (if cornerLe c a x then (1 : ℝ) else 0) ∂(windowLaw W) := by
  unfold pW
  rw [← integral_indicator_one (winMeasurableSetCornerLeLeft c x)]
  congr 1
  funext a
  simp [Set.indicator_apply]

private theorem winMeasurableInd (c : Corner d) (x : Fin d → ℝ) :
    Measurable (fun a : Fin d → ℝ => if cornerLe c a x then (1 : ℝ) else 0) :=
  Measurable.ite (winMeasurableSetCornerLeLeft c x) measurable_const measurable_const

/-- **Centering**: `E[edf_c(X,x)] = p_{W,c}(x)` for `X ~ P_W^{⊗n}`, `n ≥ 1`. -/
theorem integral_edf_window (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)]
    (hn : 0 < n) (c : Corner d) (x : Fin d → ℝ) :
    ∫ X : Fin n → Fin d → ℝ, edf c X x ∂(Measure.pi fun _ : Fin n => windowLaw W) = pW W c x := by
  simp_rw [winEdfEqAvg]
  rw [integral_const_mul]
  have hint : ∀ i : Fin n, Integrable
      (fun X : Fin n → Fin d → ℝ => if cornerLe c (X i) x then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin n => windowLaw W) := by
    intro i
    refine Integrable.of_bound
      ((winMeasurableInd c x).comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
    filter_upwards with X
    rw [Real.norm_eq_abs]
    split_ifs <;> simp
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have : ∀ i : Fin n, ∫ X : Fin n → Fin d → ℝ, (if cornerLe c (X i) x then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n => windowLaw W) = pW W c x := by
    intro i
    rw [winIntegralEvalPi (windowLaw W) i (fun a => if cornerLe c a x then (1 : ℝ) else 0)
      (winMeasurableInd c x).aestronglyMeasurable, ← winPW_eq_integral]
  simp_rw [this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem winIntegrableInd (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q] (c : Corner d)
    (x : Fin d → ℝ) :
    Integrable (fun a : Fin d → ℝ => if cornerLe c a x then (1 : ℝ) else 0) Q := by
  refine Integrable.of_bound (winMeasurableInd c x).aestronglyMeasurable 1 ?_
  filter_upwards with a
  rw [Real.norm_eq_abs]
  split_ifs <;> simp

/-- **Pointwise variance.** `E[(edf_c(X,x) - p_{W,c}(x))²] = p_{W,c}(x) (1 - p_{W,c}(x)) / n`. -/
theorem integral_edf_sq_window (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)]
    (hn : 0 < n) (c : Corner d) (x : Fin d → ℝ) :
    ∫ X : Fin n → Fin d → ℝ, (edf c X x - pW W c x) ^ 2 ∂(Measure.pi fun _ : Fin n => windowLaw W)
      = pW W c x * (1 - pW W c x) / n := by
  set p := pW W c x with hp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set h : (Fin d → ℝ) → ℝ := fun a => (if cornerLe c a x then (1 : ℝ) else 0) - p with hh
  have hhm : Measurable h := (winMeasurableInd c x).sub_const p
  have hp01 : 0 ≤ p ∧ p ≤ 1 := ⟨pW_nonneg W c x, pW_le_one W c x⟩
  have hb : ∀ a, |h a| ≤ 1 := by
    intro a
    simp only [hh]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [hp01.1, hp01.2]
  have hint1 := winIntegrableInd (windowLaw W) c x
  have hpint : ∫ a, (if cornerLe c a x then (1 : ℝ) else 0) ∂(windowLaw W) = p :=
    (winPW_eq_integral W c x).symm
  have h0 : ∫ a, h a ∂(windowLaw W) = 0 := by
    simp only [hh]
    rw [integral_sub hint1 (integrable_const _), hpint]
    simp
  have hh2 : ∫ a, (h a) ^ 2 ∂(windowLaw W) = p * (1 - p) := by
    have hpt : ∀ a, (h a) ^ 2 = (1 - 2 * p) * (if cornerLe c a x then (1 : ℝ) else 0) + p ^ 2 := by
      intro a; simp only [hh]; split_ifs <;> ring
    simp_rw [hpt]
    rw [integral_add (hint1.const_mul _) (integrable_const _), integral_const_mul, hpint]
    simp
    ring
  have hsum : ∀ X : Fin n → Fin d → ℝ, edf c X x - p = (1 / (n : ℝ)) * ∑ i, h (X i) := by
    intro X
    rw [winEdfEqAvg]
    simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp_rw [hsum]
  rw [winIntegralSqAvg (windowLaw W) hn h hhm 1 hb h0, hh2]
  field_simp

/-- Measurability of `X ↦ cvmAtCornerW W c X`. -/
theorem measurable_cvmAtCornerW (W : Set (Fin d → ℝ)) (c : Corner d) :
    Measurable (fun X : Fin n → Fin d → ℝ => cvmAtCornerW W c X) := by
  have hjoint : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (edf c q.1 q.2 - pW W c q.2) ^ 2) :=
    ((measurable_edf_prod c).sub ((measurable_pW W c).comp measurable_snd)).pow_const 2
  have hcubeMeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have hcube : MeasurableSet {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d} :=
    hcubeMeas.preimage measurable_snd
  have hind : StronglyMeasurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - pW W c q.2) ^ 2) q) :=
    (hjoint.indicator hcube).stronglyMeasurable
  have hmeas := hind.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))
  have heq : (fun X : Fin n → Fin d → ℝ =>
      ∫ x, {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator
        (fun q => (edf c q.1 q.2 - pW W c q.2) ^ 2) (X, x))
      = fun X => cvmAtCornerW W c X := by
    funext X
    unfold cvmAtCornerW
    rw [← integral_indicator hcubeMeas]
    congr 1
  rw [heq] at hmeas
  exact hmeas.measurable

/-- Measurability of `X ↦ omegaWD W X`. -/
theorem measurable_omegaWD (W : Set (Fin d → ℝ)) :
    Measurable (fun X : Fin n → Fin d → ℝ => omegaWD W X) := by
  unfold omegaWD zimmermanAvg
  exact (Finset.univ.measurable_sum (fun c _ => measurable_cvmAtCornerW W c)).div_const _

/-- Uniform `[0, 1]` bounds for `cvmAtCornerW`. -/
theorem cvmAtCornerW_mem (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)] (hn : 0 < n)
    (c : Corner d) (X : Fin n → Fin d → ℝ) : 0 ≤ cvmAtCornerW W c X ∧ cvmAtCornerW W c X ≤ 1 := by
  have : IsProbabilityMeasure (volume.restrict (unitCube d)) :=
    inferInstanceAs (IsProbabilityMeasure (cvmP d))
  have hbd : ∀ x, 0 ≤ (edf c X x - pW W c x) ^ 2 ∧ (edf c X x - pW W c x) ^ 2 ≤ 1 := by
    intro x
    have h1 := edf_mem_Icc_aux hn c X x
    have h2 : 0 ≤ pW W c x ∧ pW W c x ≤ 1 := ⟨pW_nonneg _ _ _, pW_le_one _ _ _⟩
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hjoint : Measurable (Function.uncurry fun (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) =>
      (edf c X x - pW W c x) ^ 2) :=
    ((measurable_edf_prod c).sub ((measurable_pW W c).comp measurable_snd)).pow_const 2
  have hmeasg : Measurable (fun x : Fin d → ℝ => (edf c X x - pW W c x) ^ 2) :=
    hjoint.of_uncurry_left
  constructor
  · exact integral_nonneg (fun x => (hbd x).1)
  · unfold cvmAtCornerW
    calc ∫ x in unitCube d, (edf c X x - pW W c x) ^ 2
        ≤ ∫ x in unitCube d, (1 : ℝ) := by
          refine integral_mono ?_ (integrable_const _) (fun x => (hbd x).2)
          exact Integrable.of_bound hmeasg.aestronglyMeasurable 1
            (Filter.Eventually.of_forall (fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hbd x).1]; exact (hbd x).2))
      _ = 1 := by simp

/-- Expectation of `cvmAtCornerW W c X` under `P_W^{⊗n}`. -/
theorem integral_cvmAtCornerW (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)]
    (hn : 0 < n) (c : Corner d) :
    ∫ X : Fin n → Fin d → ℝ, cvmAtCornerW W c X ∂(Measure.pi fun _ : Fin n => windowLaw W)
      = (1 / (n : ℝ)) * ∫ x in unitCube d, pW W c x * (1 - pW W c x) := by
  set μ : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n => windowLaw W with hμ
  set ν : Measure (Fin d → ℝ) := volume.restrict (unitCube d) with hν
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (cvmP d))
  let g : (Fin n → Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun X x => (edf c X x - pW W c x) ^ 2
  have hgmeas : Measurable (Function.uncurry g) :=
    ((measurable_edf_prod c).sub ((measurable_pW W c).comp measurable_snd)).pow_const 2
  have hgint : Integrable (Function.uncurry g) (μ.prod ν) := by
    refine Integrable.of_bound hgmeas.aestronglyMeasurable 1 ?_
    filter_upwards with q
    have h1 := edf_mem_Icc_aux hn c q.1 q.2
    have h2 : 0 ≤ pW W c q.2 ∧ pW W c q.2 ≤ 1 := ⟨pW_nonneg _ _ _, pW_le_one _ _ _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Function.uncurry, g]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hswap := integral_integral_swap hgint
  unfold cvmAtCornerW
  show ∫ X, ∫ x, g X x ∂ν ∂μ = _
  rw [hswap]
  have : ∀ x, ∫ X, g X x ∂μ = pW W c x * (1 - pW W c x) / n := fun x =>
    integral_edf_sq_window W hn c x
  simp_rw [this]
  rw [integral_div]
  ring

/-- **Exact null mean of the window statistic.** For every `n ≥ 1`,
`E[T_{n,W}] = 2^{-d} Σ_c ∫_{[0,1]^d} p_{W,c}(1 - p_{W,c}) dx`, independently of `n`. -/
theorem exact_window_null_mean (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)]
    (hn : 0 < n) :
    ∫ X : Fin n → Fin d → ℝ, (n : ℝ) * omegaWD W X ∂(Measure.pi fun _ : Fin n => windowLaw W)
      = (1 / 2 ^ d) * ∑ c : Corner d, ∫ x in unitCube d, pW W c x * (1 - pW W c x) := by
  set μ : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n => windowLaw W with hμ
  have hint : ∀ c : Corner d, Integrable (fun X : Fin n → Fin d → ℝ => cvmAtCornerW W c X) μ := by
    intro c
    refine Integrable.of_bound (measurable_cvmAtCornerW W c).aestronglyMeasurable 1 ?_
    filter_upwards with X
    have := cvmAtCornerW_mem W hn c X
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  unfold omegaWD zimmermanAvg
  have hrw : ∀ X : Fin n → Fin d → ℝ,
      (n : ℝ) * ((∑ c, cvmAtCornerW W c X) / 2 ^ d) = ((n : ℝ) / 2 ^ d) * ∑ c, cvmAtCornerW W c X := by
    intro X; ring
  simp_rw [hrw]
  rw [integral_const_mul, integral_finsetSum _ (fun c _ => hint c)]
  have hc : ∀ c : Corner d, ∫ X : Fin n → Fin d → ℝ, cvmAtCornerW W c X ∂μ
      = (1 / (n : ℝ)) * ∫ x in unitCube d, pW W c x * (1 - pW W c x) :=
    fun c => integral_cvmAtCornerW W hn c
  simp_rw [hc]
  rw [← Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

/-- **Validity of the Monte Carlo test with the window-specific statistic.** If the observed
dataset and `m - 1` simulated datasets are i.i.d. (e.g. all drawn from `P_W^{⊗n}`), the plus-one
Monte Carlo `p`-value of `T_{n,W}` is valid at every level, with no tie assumption. -/
theorem window_monteCarlo_valid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} [NeZero m] (W : Set (Fin d → ℝ))
    (Z : Fin m → Ω → Fin n → Fin d → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | tuplePValue (fun i ω => (n : ℝ) * omegaWD W (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a :=
  monteCarlo_test_valid Z hZ hind hid (fun X => (n : ℝ) * omegaWD W X)
    ((measurable_omegaWD W).const_mul (n : ℝ)) a ha0 ha1

end WindowStatisticSection

/-! ## Part 6: Cross-Family Connections (RKHS MMD, Point-Process Intensity PIT, and Copula Reflection Transform) -/

section CrossFamilyConnections

/-- **RKHS Maximum Mean Discrepancy (MMD) identity for the two-sample CvM statistic**:
`omegaBarSqDTwoSample X Y = 4^{-d} · ‖μ_X - μ_Y‖²_{K}` in the Chiu–Liu symmetric-discrepancy
reproducing kernel `sdKernel x y = 2^d ∏ₖ (1 - |xₖ - yₖ|)`. -/
theorem omegaBarSqDTwoSample_eq_sdKernel_mmd {d n m : ℕ}
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample X Y =
      (1 / (4 : ℝ) ^ d) *
        ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ i' : Fin n, sdKernel (X i) (X i')
          - (2 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m, sdKernel (X i) (Y j)
          + (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ j' : Fin m, sdKernel (Y j) (Y j')) := by
  rw [omegaBarSqDTwoSample_product_formula X Y hX hY]
  unfold sdKernel
  simp_rw [← Finset.mul_sum]
  have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hfac : (1 / (4 : ℝ) ^ d) * (2 : ℝ) ^ d = 1 / 2 ^ d := by
    rw [h4, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ h2d, mul_one, one_div]
  rw [← hfac]
  ring

/-- The 1D point-process intensity PIT statistic equals `omegaBarSqD` evaluated on the PIT-transformed
point pattern `pitPointSample Λ X`. -/
theorem omegaBarSqDIntensity_eq_omegaBarSqD {n : ℕ} (Λ : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    omegaBarSqDIntensity Λ X = omegaBarSqD (pitPointSample Λ X) :=
  rfl

/-- If the cumulative intensity transforms every point into `[0, 1]`, the PIT-transformed point
sample lies in `[0, 1]^1`. -/
theorem InCube_pitPointSample {n : ℕ} {Λ : ℝ → ℝ} {X : Fin n → Fin 1 → ℝ}
    (hΛ : ∀ i, Λ (X i 0) ∈ Set.Icc (0 : ℝ) 1) :
    InCube (pitPointSample Λ X) :=
  fun i _ => hΛ i

/-- **Exact `O(n²)` product closed form for the point-process intensity CvM statistic**:
follows directly from `omegaBarSqD_product_formula` on the PIT sample. -/
theorem omegaBarSqDIntensity_product_formula {n : ℕ} (Λ : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ)
    (hΛ : ∀ i, Λ (X i 0) ∈ Set.Icc (0 : ℝ) 1) :
    omegaBarSqDIntensity Λ X =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          ((1 / 2 ^ 1) * ∏ k : Fin 1, (1 - |pitPointSample Λ X i k - pitPointSample Λ X j k|))
        - (2 / (n : ℝ)) * ∑ i : Fin n,
          ∏ k : Fin 1, ((1 + 2 * pitPointSample Λ X i k - 2 * (pitPointSample Λ X i k) ^ 2) / 4)
        + ((1 : ℝ) / 3) ^ 1 := by
  rw [omegaBarSqDIntensity_eq_omegaBarSqD]
  exact omegaBarSqD_product_formula (pitPointSample Λ X) (InCube_pitPointSample hΛ)

/-- **Corner-reflected copula transform**: pulls a candidate CDF `C` back along `reflectPoint c`
for symmetry/corner-averaged goodness-of-fit extensions. -/
def copulaCornerTransform {d : ℕ} (c : Corner d) (C : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  C (reflectPoint c x)

theorem copulaCornerTransform_lowerCorner {d : ℕ} (C : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    copulaCornerTransform (lowerCorner d) C x = C x := by
  unfold copulaCornerTransform reflectPoint lowerCorner
  simp [reflectCoord]

theorem copulaCornerTransform_involutive {d : ℕ} (c : Corner d) (C : (Fin d → ℝ) → ℝ) :
    copulaCornerTransform c (copulaCornerTransform c C) = C := by
  funext x
  unfold copulaCornerTransform
  rw [reflectPoint_involutive]

end CrossFamilyConnections

end SteinGate
