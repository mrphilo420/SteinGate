/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Unconditional consistency of the general-`d` CvM test

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 10 ("remove `hconv`").
Closes `CvMConsistency.lean`'s remaining hypothesis: the a.s. convergence of `omegaBarSqD`
to its population value, previously taken as an explicit hypothesis `hconv`, is now proved
outright from `CvMCornerGlivenkoCantelli.lean`'s uniform Glivenko–Cantelli result and
`CvMConsistency.lean`'s `abs_sq_sub_sq_le` integral-transfer bound.

**Why not `popOmegaBarSqD d F` (a single unindexed population CDF `F`)?** Different corners
of the unit cube generally have *different* population CDFs under an arbitrary alternative
law `P` — there is no single `F : (Fin d → ℝ) → ℝ` capturing every corner's marginal
simultaneously. Instead, the population quantity is built directly from `P` via
`popCvmMean`, integrated over the same `cvmIndexMeasure d` (all corners *and* all
evaluation points, jointly) that the empirical statistic itself factors through
(`CvMRawQuadraticIdentity.lean`'s `integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD`). The old
`popOmegaBarSqD d F` machinery (`CvMConsistency.lean`) remains as compatibility
infrastructure for existing call sites; it is not used here.

**Route.**
1. `popCvmMean P j := ∫ a, cvmInd j a ∂P` — the population mean of the corner-`j.1`
   indicator, evaluated at `j.pt`.
2. `popOmegaBarSqDFull P := ∫ j, (popCvmMean P j − cornerCdf j.1 j.pt)^2 ∂(cvmIndexMeasure d)`
   — the population quadratic functional, structurally mirroring `omegaBarSqD`'s own
   `cvmIndexMeasure d`-integral representation.
3. `omegaBarSqD_eq_integral_sq` — the *empirical* integral representation, derived from
   `integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD` and `cvmRawProcess_sq_eq` by cancelling
   the shared factor `n`.
4. `omegaBarSqD_tendsto_popOmegaBarSqD_ae` — the headline: combines the empirical/population
   integral representations with `cornerEdf_uniform_tendsto_ae`'s uniform a.s. convergence
   and `abs_sq_sub_sq_le`'s pointwise bound, integrated over the probability measure
   `cvmIndexMeasure d`.
5. `consistency_ae_full` / `consistency_tendstoProb_full` — the existing a.s./in-probability
   consistency conclusions (`CvMConsistency.lean`'s `diverges_atTop_of_tendsto_pos` /
   `tendstoProb_of_ae_divergence`), now unconditional in the sense that the divergence
   hypothesis is *proved*, not assumed.
-/
import Mathlib
import SteinGate.CvM.CvMCornerGlivenkoCantelli
import SteinGate.CvM.CvMRawQuadraticIdentity
import SteinGate.CvM.CvMConsistency
import SteinGate.CvM.CvMIndicatorJointMeasurable
import SteinGate.CvM.CvMCoreMeasure
import SteinGate.CvM.CvMCornerMeasureFubini

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate
open scoped Topology ENNReal

variable {d : ℕ}

/-! ### Population quantities built directly from the law `P` -/

/-- The population mean of the corner-`j.1` indicator, evaluated at `j.pt`: the population
analogue of `edf j.1 X j.pt`. -/
noncomputable def popCvmMean (P : Measure (Fin d → ℝ)) (j : CvMIndex d) : ℝ :=
  ∫ a, cvmInd j a ∂P

theorem integrable_cvmInd (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (j : CvMIndex d) :
    Integrable (cvmInd j) P := by
  apply Integrable.of_bound (cvmInd_meas j).aestronglyMeasurable 1
  filter_upwards with a
  unfold cvmInd
  split_ifs <;> simp

theorem popCvmMean_mem_Icc (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (j : CvMIndex d) :
    popCvmMean P j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold popCvmMean
  constructor
  · apply integral_nonneg
    intro a; unfold cvmInd; split_ifs <;> norm_num
  · have h1 : ∫ a, cvmInd j a ∂P ≤ ∫ _a, (1 : ℝ) ∂P := by
      apply integral_mono (integrable_cvmInd P j) (integrable_const 1)
      intro a; unfold cvmInd; split_ifs <;> norm_num
    simpa using h1

theorem edf_mem_Icc {n : ℕ} (hn : 0 < n) (c : Corner d) (X : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) : edf c X x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold edf
  constructor
  · positivity
  · rw [div_le_one (by exact_mod_cast hn)]
    have hcard : (Finset.univ.filter (fun i : Fin n => cornerLe c (X i) x)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    calc ((Finset.univ.filter (fun i : Fin n => cornerLe c (X i) x)).card : ℝ)
        ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by exact_mod_cast hcard
      _ = (n : ℝ) := by rw [Finset.card_univ, Fintype.card_fin]

/-- **The population quadratic functional**, built from `P` directly (via `popCvmMean`)
rather than a single unindexed CDF `F` — the correct generalization since different corners
have different population CDFs under an arbitrary alternative. -/
noncomputable def popOmegaBarSqDFull (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] : ℝ :=
  ∫ j : CvMIndex d, (popCvmMean P j - cornerCdf j.1 j.pt) ^ 2 ∂(cvmIndexMeasure d)

theorem measurable_popCvmMean (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] :
    Measurable (popCvmMean P) :=
  (measurable_cvmInd_joint.stronglyMeasurable.integral_prod_left' (μ := P)).measurable

theorem integrable_popOmegaBarSqDFull_integrand (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] :
    Integrable (fun j : CvMIndex d => (popCvmMean P j - cornerCdf j.1 j.pt) ^ 2)
      (cvmIndexMeasure d) := by
  apply Integrable.of_bound
    (((measurable_popCvmMean P).sub measurable_cornerCdf_apply).pow_const 2).aestronglyMeasurable
    1
  filter_upwards with j
  have h1 := popCvmMean_mem_Icc P j
  have h2 := cornerCdf_mem_Icc j.1 (x := j.pt) (fun k _ => j.pt_mem k)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.sub_apply]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The empirical integral representation -/

/-- **`omegaBarSqD X` as an integral over `cvmIndexMeasure d`**, matching the structural form
`popOmegaBarSqDFull` uses — derived from `integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD` and
`cvmRawProcess_sq_eq` by cancelling the shared factor `n`. -/
theorem omegaBarSqD_eq_integral_sq {n : ℕ} (hn : 0 < n) (X : Fin n → Fin d → ℝ) :
    omegaBarSqD X
      = ∫ j : CvMIndex d, (edf j.1 X j.pt - cornerCdf j.1 j.pt) ^ 2 ∂(cvmIndexMeasure d) := by
  have h1 := integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD X
  have h2 : (fun j : CvMIndex d => cvmRawProcess n j X ^ 2)
      = fun j => (n : ℝ) * (edf j.1 X j.pt - cornerCdf j.1 j.pt) ^ 2 :=
    funext (fun j => cvmRawProcess_sq_eq j X)
  rw [h2, integral_const_mul] at h1
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (mul_left_cancel₀ hnne h1).symm

theorem measurable_edf_apply {n : ℕ} (X0 : Fin n → Fin d → ℝ) :
    Measurable (fun j : CvMIndex d => edf j.1 X0 j.pt) := by
  simp_rw [edf_eq_sum_cvmInd]
  apply Measurable.div_const
  exact Finset.univ.measurable_sum (fun i _ =>
    measurable_cvmInd_joint.comp (measurable_const.prodMk measurable_id))

/-! ### The headline: a.s. convergence to the population functional -/

/-- **`omegaBarSqD` converges a.s. to its population value `popOmegaBarSqDFull P`,
unconditionally** — no `hconv` hypothesis. Combines the empirical/population integral
representations (`omegaBarSqD_eq_integral_sq`, `popOmegaBarSqDFull`'s definition) with
`cornerEdf_uniform_tendsto_ae`'s uniform a.s. convergence and `abs_sq_sub_sq_le`'s pointwise
`[0,1]`-bound, integrated over the probability measure `cvmIndexMeasure d` via a two-sided
`integral_mono` sandwich. -/
theorem omegaBarSqD_tendsto_popOmegaBarSqD_ae {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => omegaBarSqD (fun i : Fin n => X i ω)) atTop
      (𝓝 (popOmegaBarSqDFull P)) := by
  filter_upwards [cornerEdf_uniform_tendsto_ae X hXm hindep hident hlaw] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω (ε / 4) (by linarith))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hnpos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right N 1) hn)
  have hbound := hN n hnN
  set A : CvMIndex d → ℝ := fun j => edf j.1 (fun i : Fin n => X i ω) j.pt with hAdef
  set B : CvMIndex d → ℝ := fun j => cornerCdf j.1 j.pt with hBdef
  set C : CvMIndex d → ℝ := popCvmMean P with hCdef
  have hAmeas : Measurable A := measurable_edf_apply (fun i : Fin n => X i ω)
  have hBmeas : Measurable B := measurable_cornerCdf_apply
  have hCmeas : Measurable C := measurable_popCvmMean P
  have hintA : Integrable (fun j => (A j - B j) ^ 2) (cvmIndexMeasure d) := by
    apply Integrable.of_bound ((hAmeas.sub hBmeas).pow_const 2).aestronglyMeasurable 1
    filter_upwards with j
    have h1 := edf_mem_Icc hnpos j.1 (fun i : Fin n => X i ω) j.pt
    have h2 := cornerCdf_mem_Icc j.1 (x := j.pt) (fun k _ => j.pt_mem k)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.sub_apply]; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hintC := integrable_popOmegaBarSqDFull_integrand P
  have hkey : ∀ j : CvMIndex d, |(A j - B j) ^ 2 - (C j - B j) ^ 2| ≤ 2 * (ε / 4) := by
    intro j
    have h1 := edf_mem_Icc hnpos j.1 (fun i : Fin n => X i ω) j.pt
    have h2 := cornerCdf_mem_Icc j.1 (x := j.pt) (fun k _ => j.pt_mem k)
    have h3 := popCvmMean_mem_Icc P j
    have hCeq : C j = ∫ x, cvmInd j x ∂P := rfl
    calc |(A j - B j) ^ 2 - (C j - B j) ^ 2| ≤ 2 * |A j - C j| := abs_sq_sub_sq_le h1 h2 h3
      _ ≤ 2 * (ε / 4) := by rw [hCeq]; linarith [hbound j]
  have hupper : ∀ j : CvMIndex d, (A j - B j) ^ 2 ≤ (C j - B j) ^ 2 + 2 * (ε / 4) := fun j =>
    by linarith [(abs_le.mp (hkey j)).2]
  have hlower : ∀ j : CvMIndex d, (C j - B j) ^ 2 ≤ (A j - B j) ^ 2 + 2 * (ε / 4) := fun j =>
    by linarith [(abs_le.mp (hkey j)).1]
  have hintCshift : Integrable (fun j => (C j - B j) ^ 2 + 2 * (ε / 4)) (cvmIndexMeasure d) :=
    hintC.add (integrable_const _)
  have hintAshift : Integrable (fun j => (A j - B j) ^ 2 + 2 * (ε / 4)) (cvmIndexMeasure d) :=
    hintA.add (integrable_const _)
  have hAle : ∫ j, (A j - B j) ^ 2 ∂(cvmIndexMeasure d)
      ≤ ∫ j, (C j - B j) ^ 2 ∂(cvmIndexMeasure d) + 2 * (ε / 4) := by
    have := integral_mono hintA hintCshift hupper
    rwa [integral_add hintC (integrable_const _), integral_const, probReal_univ,
      one_smul] at this
  have hCle : ∫ j, (C j - B j) ^ 2 ∂(cvmIndexMeasure d)
      ≤ ∫ j, (A j - B j) ^ 2 ∂(cvmIndexMeasure d) + 2 * (ε / 4) := by
    have := integral_mono hintC hintAshift hlower
    rwa [integral_add hintA (integrable_const _), integral_const, probReal_univ,
      one_smul] at this
  rw [Real.dist_eq, omegaBarSqD_eq_integral_sq hnpos]
  unfold popOmegaBarSqDFull
  rw [abs_lt]
  constructor
  · linarith [hCle]
  · linarith [hAle]

/-! ### Concrete positivity: a Dirac alternative at an interior point -/

/-- Helper: a finite product of real numbers in `[0,1]` is itself at most `1`. -/
private lemma prod_le_one_of_nonneg_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine le_trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h1 j (Finset.mem_insert_of_mem hj))) (h0 i (Finset.mem_insert_self _ _))) ?_
    rw [mul_one]
    exact h1 i (Finset.mem_insert_self _ _)

/-- **Concrete positivity**: for a Dirac alternative at an interior point `p ∈ (0,1)^d`,
the population quadratic functional is strictly positive, so the consistency theorem
`rejectCvM_consistent_full` is non-vacuous against this explicit alternative. The proof
exhibits a positive-measure subset `{c₀} × B` of the support of the integrand, where `c₀`
is the all-low corner and `B` is the open box `{pt : ∀ k, p k < pt k < (p k + 1)/2}`; on
this box `cvmInd = 1` while `cornerCdf = ∏ pt k < 1`, so the integrand is strictly positive. -/
theorem popOmegaBarSqDFull_pos_of_dirac (hd : 1 ≤ d) (p : Fin d → ℝ)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) :
    0 < popOmegaBarSqDFull (Measure.dirac p) := by
  -- Step 1: reduce `popCvmMean (dirac p) j` to `cvmInd j p` via `integral_dirac'`.
  have hmean : ∀ j : CvMIndex d, popCvmMean (Measure.dirac p) j = cvmInd j p := by
    intro j
    unfold popCvmMean
    rw [integral_dirac' _ _ (cvmInd_meas j).stronglyMeasurable]
  -- Step 2: set up the open box `B` between `p` and `q := (p + 1)/2`.
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  set j0 : Fin d := ⟨0, hd0⟩
  set q : Fin d → ℝ := fun k => (p k + 1) / 2
  have hq0 : ∀ k, 0 < q k := fun k => by unfold q; linarith [hp0 k]
  have hqp : ∀ k, p k < q k := fun k => by unfold q; linarith [hp1 k]
  have hq1 : ∀ k, q k < 1 := fun k => by unfold q; linarith [hp1 k]
  let pSub : ∀ k, Set.Icc (0:ℝ) 1 := fun k => ⟨p k, le_of_lt (hp0 k), le_of_lt (hp1 k)⟩
  let qSub : ∀ k, Set.Icc (0:ℝ) 1 := fun k => ⟨q k, le_of_lt (hq0 k), le_of_lt (hq1 k)⟩
  set c0 : Corner d := fun _ => false
  set B : Set (Fin d → Set.Icc (0:ℝ) 1) := Set.pi Set.univ (fun k => Set.Ioo (pSub k) (qSub k))
  have hpt_nn : ∀ pt : Fin d → Set.Icc (0:ℝ) 1, ∀ k, 0 ≤ (pt k : ℝ) := fun pt k => (pt k).prop.1
  have hpt_le : ∀ pt : Fin d → Set.Icc (0:ℝ) 1, ∀ k, (pt k : ℝ) ≤ 1 := fun pt k => (pt k).prop.2
  -- Step 3: `{c0} × B` is a subset of the support.  We keep `j : CvMIndex d` whole to
  -- avoid transparency issues from destructuring the `def CvMIndex d`.
  have hsub : ({c0} : Set (Corner d)) ×ˢ B
      ⊆ Function.support (fun j : CvMIndex d => (cvmInd j p - cornerCdf j.1 j.pt) ^ 2) := by
    rintro j hj
    obtain ⟨hc, hpt⟩ := Set.mem_prod.mp hj
    rw [Set.mem_singleton_iff] at hc
    have hj1 : j.1 = c0 := hc
    have hB : ∀ k, j.2 k ∈ Set.Ioo (pSub k) (qSub k) := fun k => hpt k (Set.mem_univ k)
    have hBp : ∀ k, p k < (j.2 k : ℝ) := fun k => by
      have h := (Set.mem_Ioo.mp (hB k)).1
      exact mod_cast h
    have hBq : ∀ k, (j.2 k : ℝ) < q k := fun k => by
      have h := (Set.mem_Ioo.mp (hB k)).2
      exact mod_cast h
    have hcorner : cornerLe c0 p (CvMIndex.pt j) := fun k => (hBp k).le
    have hind : cvmInd j p = 1 := by unfold cvmInd; rw [hj1]; exact ite_eq_left hcorner
    have hcdf : cornerCdf c0 (CvMIndex.pt j) = ∏ k, (j.2 k : ℝ) := by
      rfl
    have hpt0_lt : (j.2 j0 : ℝ) < 1 := lt_of_lt_of_le (hBq j0) (le_of_lt (hq1 j0))
    have hrest_le : ∏ k ∈ (Finset.univ : Finset (Fin d)).erase j0, (j.2 k : ℝ) ≤ 1 :=
      prod_le_one_of_nonneg_le_one _ _ (fun k _ => hpt_nn j.2 k) (fun k _ => hpt_le j.2 k)
    have hprod_eq : ∏ k, (j.2 k : ℝ)
        = (j.2 j0 : ℝ) * ∏ k ∈ (Finset.univ : Finset (Fin d)).erase j0, (j.2 k : ℝ) := by
      rw [Finset.mul_prod_erase Finset.univ (fun k => (j.2 k : ℝ)) (Finset.mem_univ j0)]
    have hprod_le : ∏ k, (j.2 k : ℝ) ≤ (j.2 j0 : ℝ) := by
      rw [hprod_eq]
      refine le_trans (mul_le_mul_of_nonneg_left hrest_le (hpt_nn j.2 j0)) ?_
      rw [mul_one]
    have hprod_lt : ∏ k, (j.2 k : ℝ) < 1 := lt_of_le_of_lt hprod_le hpt0_lt
    show (cvmInd j p - cornerCdf j.1 (CvMIndex.pt j)) ^ 2 ≠ 0
    rw [hj1, hind, hcdf]
    simp only [ne_eq, sq_eq_zero_iff, sub_eq_zero]
    linarith
  -- Step 4: the integrand is nonneg and integrable.
  have hint : Integrable (fun j : CvMIndex d => (cvmInd j p - cornerCdf j.1 j.pt) ^ 2)
      (cvmIndexMeasure d) := by
    have := integrable_popOmegaBarSqDFull_integrand (P := Measure.dirac p)
    simpa [popOmegaBarSqDFull, popCvmMean, hmean] using this
  have hnn : ∀ j : CvMIndex d, 0 ≤ (cvmInd j p - cornerCdf j.1 j.pt) ^ 2 := fun j => sq_nonneg _
  -- Step 5: rewrite the functional as the integral of `cvmInd j p - cornerCdf j.1 j.pt`.
  unfold popOmegaBarSqDFull
  rw [show (fun j : CvMIndex d => (popCvmMean (Measure.dirac p) j - cornerCdf j.1 j.pt) ^ 2)
      = fun j => (cvmInd j p - cornerCdf j.1 j.pt) ^ 2 by
    funext j; rw [hmean j]]
  have hnnf : 0 ≤ (fun j : CvMIndex d => (cvmInd j p - cornerCdf j.1 j.pt) ^ 2) := fun j => hnn j
  rw [integral_pos_iff_support_of_nonneg hnnf hint]
  -- Step 6: `{c0} × B` has positive `cvmIndexMeasure d`-measure.
  have hvolB : volume B = ∏ k, ENNReal.ofReal (q k - p k) := by
    show volume (Set.pi Set.univ (fun k => Set.Ioo (pSub k) (qSub k))) = _
    rw [volume_pi_pi]
    simp_rw [unitInterval.volume_Ioo]
    congr 1 with k
    try rfl
  have hprod_pos : 0 < ∏ k, ENNReal.ofReal (q k - p k) := by
    refine Finset.prod_induction (fun k => ENNReal.ofReal (q k - p k)) (fun x => 0 < x)
        (fun a b ha hb => ENNReal.mul_pos (ne_of_gt ha) (ne_of_gt hb)) zero_lt_one
        (fun k _ => ?_)
    rw [ENNReal.ofReal_pos]
    exact sub_pos.mpr (hqp k)
  have hcm : cornerMeasure d {c0} = (2 ^ d : ℝ≥0∞)⁻¹ := cornerMeasure_singleton c0
  have hcm_pos : 0 < cornerMeasure d {c0} := by
    rw [hcm, ENNReal.inv_pos]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top 2)
  have hmeas : (cvmIndexMeasure d) (({c0} : Set (Corner d)) ×ˢ B)
      = cornerMeasure d {c0} * volume B := by
    show (cornerMeasure d).prod volume (({c0} : Set (Corner d)) ×ˢ B) = cornerMeasure d {c0} * volume B
    exact Measure.prod_prod _ _
  have hS_pos : 0 < (cvmIndexMeasure d) (({c0} : Set (Corner d)) ×ˢ B) := by
    rw [hmeas, hvolB]
    exact ENNReal.mul_pos (ne_of_gt hcm_pos) (ne_of_gt hprod_pos)
  -- Step 7: the support contains `{c0} × B`, so it has positive measure.
  exact lt_of_lt_of_le hS_pos (measure_mono hsub)

/-! ### Unconditional consistency, a.s. and in probability -/

/-- **A.s. divergence, unconditionally.** No `hconv` hypothesis: the a.s. convergence of
`omegaBarSqD` to `popOmegaBarSqDFull P` is proved (`omegaBarSqD_tendsto_popOmegaBarSqD_ae`),
not assumed. -/
theorem consistency_ae_full {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (hpos : 0 < popOmegaBarSqDFull P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => normStat X n ω) atTop atTop := by
  filter_upwards [omegaBarSqD_tendsto_popOmegaBarSqD_ae X hXm hindep hident hlaw] with ω hω
  exact diverges_atTop_of_tendsto_pos hpos hω

/-- **Consistency in probability, unconditionally.** The manuscript's Proposition 12,
without the `hconv` hypothesis: for every threshold `C`, `P*{C ≤ n·ω̄²_{n,d}} → 1`. -/
theorem consistency_tendstoProb_full {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω' => normStat X n ω))
    (hpos : 0 < popOmegaBarSqDFull P) :
    ∀ C : ℝ, Tendsto (fun n : ℕ => μ.real {ω : Ω' | C ≤ normStat X n ω}) atTop (𝓝 1) :=
  tendstoProb_of_ae_divergence μ X hmeas
    (consistency_ae_full X hXm hindep hident hlaw hpos)

end SteinGate
