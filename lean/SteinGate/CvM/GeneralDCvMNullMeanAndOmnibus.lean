/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Exact null mean, EDF centering/variance, omnibus consistency, PIT invariance, and singular-copula counterexample

Assembles five downstream components on top of `GeneralDCvMProductFormula.lean` and the
general-`d` CvM test infrastructure:

1. **Exact null mean & EDF moments:** `E[edf c X x] = cornerCdf c x`,
   `Var(edf c X x) = cornerCdf c x * (1 - cornerCdf c x) / n`,
   `E[cvmAtCorner c X] = n⁻¹ ∫_{[0,1]^d} cornerCdf c x (1 - cornerCdf c x) dx`, and
   `E[n · ω̄²_d] = 2⁻ᵈ − 3⁻ᵈ` under `dataMeasure n d` for every `n ≥ 1` and `d`.
2. **Omnibus positivity and consistency on `[0,1]^d`:** if `P` is any probability measure on
   `unitCube d` distinct from `cvmUnitNu d`, then `0 < popOmegaBarSqDFull P`, discharging the
   positivity hypothesis of `consistency_ae_full` (`CvMConsistencyFull.lean`) and
   `rejectCvM_consistent_full` (`GeneralDCvMTest.lean`).
3. **Assembled origin-invariant test theorem:** `exists_origin_invariant_cvm_test` bundles
   measurability, all-corner reflection invariance, exact asymptotic size `α`, positive-distance
   consistency, omnibus consistency on `unitCube d`, and Dirac non-triviality.
4. **Probability integral transform (PIT) for product laws:** atomless coordinate laws on `ℝ`
   push forward via their continuous marginal CDFs to `uniformOnUnitInterval`, `cvmUnitNu d`,
   and `dataMeasure n d`, making `omegaBarSqD` distribution-free over continuous product laws.
5. **Singular-copula counterexample:** `∫₀¹ ∫₀¹ (max(x+y-1,0) - xy)² dy dx = 1/90`, showing
   a bivariate distribution with uniform marginals yet positive `L²` discrepancy from independence.

## Roadmap

- ✔ `dataMeasure_eq_cvmSampleMeasure` — equality of `dataMeasure n d` and `cvmSampleMeasure d n`
- ✔ `integral_cross_factor`, `integral_pair_factor_ne`, `integral_pair_factor_eq` — product-formula expectations
- ✔ `integral_edf_eq_pCorner`, `integral_edf_sq_eq`, `integral_cvmAtCorner_eq`, `exact_null_mean` — exact null moments
- ✔ `cvmUnif_Iic`, `measure_Iic_inter_G`, `measure_Iic_eq_prod`, `eq_nu_of_cdf_agree`,
  `cdfAt`, `cdfAt_mono`, `cdfAt_nonneg`, `cdfAt_le_prod`, `prod_le_cdfAt`, `cdfAt_eq_prod`,
  `popCvmMean_lowCorner`, `cornerMeasure_ae_apply`, `lowCorner_ae_of_pop_eq_zero`,
  `popOmegaBarSqDFull_pos_of_ne_uniform`, `consistency_ae_of_ne_uniform`,
  `rejectCvM_consistent_of_ne_uniform` — omnibus positivity & consistency on `[0,1]^d`
- ✔ `exists_origin_invariant_cvm_test` — upgraded existential test theorem with omnibus consistency
- ✔ `continuous_cdf_of_noAtoms`, `map_cdf_eq_uniform`, `pi_map_cdf_eq_nu`,
  `sample_pit_eq_dataMeasure`, `pit_rejection_prob_eq`, `pit_cvm_tail_eq`,
  `nullSingletonClass_of_absolutelyContinuous` — continuous-product PIT invariance
- ✔ `frechetW`, `indepProd`, `copulaDiffSq`, `copula_inner_integral`,
  `copula_counterexample_integral` — Fréchet lower bound vs. independence copula integral
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProductFormula
import SteinGate.CvM.GeneralDCvMTest
import SteinGate.CvM.CvMConsistency
import SteinGate.CvM.CvMConsistencyFull
import SteinGate.CvM.GeneralDCvMReflectionInvariance

open MeasureTheory ProbabilityTheory Set Filter SteinGate
open scoped Topology ENNReal NNReal

universe u

namespace SteinGate

/-! ### Measure identification and exact null mean / EDF moments -/

/-- `dataMeasure n d` coincides with `cvmSampleMeasure d n`. -/
theorem dataMeasure_eq_cvmSampleMeasure (n d : ℕ) :
    dataMeasure n d = cvmSampleMeasure d n := by
  unfold dataMeasure cvmSampleMeasure
  congr 1
  funext _
  exact cvmUnitNu_eq_cvmP d

/-- Unbiasedness of the corner-oriented EDF at every point `x ∈ [0,1]^d` under CSR. -/
theorem integral_edf_eq_pCorner {n d : ℕ} (hn : 0 < n) (c : Corner d) (x : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ X : Fin n → Fin d → ℝ, edf c X x ∂(dataMeasure n d) = cornerCdf c x := by
  let φ : (Fin d → ℝ) → ℝ := fun a => if cornerLe c a x then 1 else 0
  have hφ_meas : Measurable φ := cornerLe_indicator_measurable c x
  have hφ_mean : ∫ a, φ a ∂(cvmUnitNu d) = cornerCdf c x := by
    rw [cvmUnitNu_eq_cvmP d]
    exact integral_cornerInd_eq_cornerCdf c x hx
  have hedf_eq : ∀ X : Fin n → Fin d → ℝ, edf c X x = (1 / (n : ℝ)) * ∑ i : Fin n, φ (X i) := by
    intro X
    unfold edf
    rw [Finset.card_filter]
    push_cast
    ring
  have hint : ∀ i : Fin n, Integrable (fun X : Fin n → Fin d → ℝ => φ (X i)) (dataMeasure n d) := by
    intro i
    refine Integrable.of_bound (hφ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
    filter_upwards with X
    dsimp only [φ]
    split_ifs <;> norm_num
  simp_rw [hedf_eq]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  have hterm : ∀ i : Fin n, ∫ X : Fin n → Fin d → ℝ, φ (X i) ∂(dataMeasure n d) = cornerCdf c x := by
    intro i
    rw [cvmIntegral_eval_dataMeasure i φ hφ_meas.aestronglyMeasurable, hφ_mean]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel_left₀ hn']

/-- Pointwise variance of the corner-oriented EDF at `x ∈ [0,1]^d` under CSR. -/
theorem integral_edf_sq_eq {n d : ℕ} (hn : 0 < n) (c : Corner d) (x : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ X : Fin n → Fin d → ℝ, (edf c X x - cornerCdf c x) ^ 2 ∂(dataMeasure n d) =
      cornerCdf c x * (1 - cornerCdf c x) / (n : ℝ) := by
  let p : ℝ := cornerCdf c x
  let φ : (Fin d → ℝ) → ℝ := fun a => if cornerLe c a x then 1 else 0
  let ψ : (Fin d → ℝ) → ℝ := fun a => φ a - p
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := cornerCdf_mem_Icc c (fun k _ => hx k)
  have hφ_meas : Measurable φ := cornerLe_indicator_measurable c x
  have hψ_meas : Measurable ψ := hφ_meas.sub measurable_const
  have hψ_bound : ∀ a : Fin d → ℝ, |ψ a| ≤ 1 := by
    intro a
    dsimp only [ψ, φ]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [hp_mem.1, hp_mem.2]
  have hφ_int : Integrable φ (cvmUnitNu d) := by
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
    filter_upwards with a
    dsimp only [φ]
    split_ifs <;> norm_num
  have hφ_mean : ∫ a, φ a ∂(cvmUnitNu d) = p := by
    rw [cvmUnitNu_eq_cvmP d]
    exact integral_cornerInd_eq_cornerCdf c x hx
  have hψ_mean : ∫ a, ψ a ∂(cvmUnitNu d) = 0 := by
    dsimp only [ψ]
    rw [integral_sub hφ_int (integrable_const p), hφ_mean, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hψ_sq_mean : ∫ a, (ψ a) ^ 2 ∂(cvmUnitNu d) = p * (1 - p) := by
    have hsq : ∀ a : Fin d → ℝ, (ψ a) ^ 2 = (1 - 2 * p) * φ a + p ^ 2 := by
      intro a
      dsimp only [ψ, φ]
      split_ifs <;> ring
    simp_rw [hsq]
    rw [integral_add (hφ_int.const_mul _) (integrable_const _), integral_const_mul, hφ_mean,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hdiff_eq : ∀ X : Fin n → Fin d → ℝ,
      (edf c X x - p) ^ 2 = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ψ (X i) * ψ (X j) := by
    intro X
    have hedf : edf c X x - p = (1 / (n : ℝ)) * ∑ i : Fin n, ψ (X i) := by
      unfold edf
      simp only [ψ, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.card_filter]
      push_cast
      field_simp
    rw [hedf, mul_pow, sq (∑ i : Fin n, ψ (X i)), Finset.sum_mul_sum]
    ring
  have hint : ∀ i j : Fin n,
      Integrable (fun X : Fin n → Fin d → ℝ => ψ (X i) * ψ (X j)) (dataMeasure n d) := by
    intro i j
    refine Integrable.of_bound
      ((hψ_meas.comp (measurable_pi_apply i)).mul (hψ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      1 ?_
    filter_upwards with X
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hψ_bound (X i)) (hψ_bound (X j)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hpair_ne : ∀ i j : Fin n, i ≠ j →
      ∫ X : Fin n → Fin d → ℝ, ψ (X i) * ψ (X j) ∂(dataMeasure n d) = 0 := by
    intro i j hij
    have h := cvmIntegral_pair_dataMeasure hij (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ψ q.1 * ψ q.2)
      ((hψ_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)).aestronglyMeasurable
    dsimp only at h
    rw [h, integral_prod_mul, hψ_mean, mul_zero]
  have hpair_eq : ∀ i : Fin n,
      ∫ X : Fin n → Fin d → ℝ, ψ (X i) * ψ (X i) ∂(dataMeasure n d) = p * (1 - p) := by
    intro i
    have h := cvmIntegral_eval_dataMeasure i (fun a => ψ a * ψ a)
      (hψ_meas.mul hψ_meas).aestronglyMeasurable
    rw [h]
    simpa [sq] using hψ_sq_mean
  change ∫ X : Fin n → Fin d → ℝ, (edf c X x - p) ^ 2 ∂(dataMeasure n d) = p * (1 - p) / (n : ℝ)
  simp_rw [hdiff_eq]
  rw [integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  have hinner : ∀ i : Fin n,
      ∫ X : Fin n → Fin d → ℝ, (∑ j : Fin n, ψ (X i) * ψ (X j)) ∂(dataMeasure n d) = p * (1 - p) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    rw [Finset.sum_eq_single i]
    · exact hpair_eq i
    · intro j _ hji
      exact hpair_ne i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Null expectation of the per-corner CvM functional `cvmAtCorner c X`. -/
theorem integral_cvmAtCorner_eq {n d : ℕ} (hn : 0 < n) (c : Corner d) :
    ∫ X : Fin n → Fin d → ℝ, cvmAtCorner c X ∂(dataMeasure n d) =
      (1 / (n : ℝ)) * ∫ x in unitCube d, cornerCdf c x * (1 - cornerCdf c x) := by
  let F : (Fin n → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun X x => (edf c X x - cornerCdf c x) ^ 2
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (edf c q.1 q.2 - cornerCdf c q.2) ^ 2)
    exact ((measurable_edf_prod c).sub ((measurable_cornerCdf c).comp measurable_snd)).pow_const 2
  have hcube_meas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hx_ae : ∀ᵐ q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) ∂((dataMeasure n d).prod (cvmP d)),
      q.2 ∈ unitCube d := by
    have h : ∀ᵐ x : Fin d → ℝ ∂(cvmP d), x ∈ unitCube d := ae_restrict_mem hcube_meas
    exact (Measure.quasiMeasurePreserving_snd).tendsto_ae.eventually h
  have hF_int : Integrable (Function.uncurry F) ((dataMeasure n d).prod (cvmP d)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hx_ae] with q hq
    have h1 : edf c q.1 q.2 ∈ Set.Icc (0 : ℝ) 1 := edf_mem_Icc hn c q.1 q.2
    have h2 : cornerCdf c q.2 ∈ Set.Icc (0 : ℝ) 1 := cornerCdf_mem_Icc c hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (edf c q.1 q.2 - cornerCdf c q.2) ^ 2 ≤ 1
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hswap : ∫ X : Fin n → Fin d → ℝ, (∫ x : Fin d → ℝ, F X x ∂(cvmP d)) ∂(dataMeasure n d)
      = ∫ x : Fin d → ℝ, (∫ X : Fin n → Fin d → ℝ, F X x ∂(dataMeasure n d)) ∂(cvmP d) :=
    integral_integral_swap hF_int
  have hLHS : (∫ X : Fin n → Fin d → ℝ, cvmAtCorner c X ∂(dataMeasure n d))
      = ∫ X : Fin n → Fin d → ℝ, (∫ x : Fin d → ℝ, F X x ∂(cvmP d)) ∂(dataMeasure n d) := rfl
  rw [hLHS, hswap]
  have hae_x : ∀ᵐ x : Fin d → ℝ ∂(cvmP d),
      (∫ X : Fin n → Fin d → ℝ, F X x ∂(dataMeasure n d))
        = cornerCdf c x * (1 - cornerCdf c x) / (n : ℝ) := by
    filter_upwards [ae_restrict_mem hcube_meas] with x hx
    exact integral_edf_sq_eq hn c x (fun k => hx k (Set.mem_univ k))
  rw [integral_congr_ae hae_x, integral_div (n : ℝ) (fun x => cornerCdf c x * (1 - cornerCdf c x))]
  ring

/-! ### Omnibus positivity and consistency for every non-uniform alternative on the cube -/

/-- Lower-ray measure of `uniformOnUnitInterval` on `Iic t` for `t ∈ [0, ∞)`. -/
theorem cvmUnif_Iic (t : ℝ) : uniformOnUnitInterval (Iic t) = ENNReal.ofReal (min t 1) := by
  unfold uniformOnUnitInterval
  rw [Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [hinter, Real.volume_Icc, sub_zero]

/-- Continuity from below on `Iic a ∩ {s | ∀ k, s k < 1}` when `P` agrees with `∏ xₖ` on `[0,1)^d`. -/
theorem measure_Iic_inter_G {d : ℕ} (P : Measure (Fin d → ℝ))
    (H0 : ∀ x : Fin d → ℝ, (∀ k, 0 ≤ x k ∧ x k < 1) → P (Iic x) = ENNReal.ofReal (∏ k, x k))
    (a : Fin d → ℝ) (ha : ∀ k, 0 ≤ a k) :
    P (Iic a ∩ {s | ∀ k, s k < 1}) = ENNReal.ofReal (∏ k, min (a k) 1) := by
  set b : ℕ → Fin d → ℝ := fun m k => min (a k) (1 - 1 / ((m : ℝ) + 1)) with hb
  have hq0 : ∀ m : ℕ, 0 ≤ 1 - 1 / ((m : ℝ) + 1) := fun m => by
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  have hq1 : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 1) < 1 := fun m => by
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hb_mem : ∀ m k, 0 ≤ b m k ∧ b m k < 1 := fun m k =>
    ⟨le_min (ha k) (hq0 m), lt_of_le_of_lt (min_le_right _ _) (hq1 m)⟩
  have hqmono : ∀ m m' : ℕ, m ≤ m' → 1 - 1 / ((m : ℝ) + 1) ≤ 1 - 1 / ((m' : ℝ) + 1) := by
    intro m m' h
    have hh : (m : ℝ) + 1 ≤ (m' : ℝ) + 1 := by
      have hm : (m : ℝ) ≤ m' := by exact_mod_cast h
      linarith
    have hinv : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hh
    linarith
  have hmono : Monotone (fun m => Iic (b m)) := fun m m' h =>
    Iic_subset_Iic.2 (fun k => min_le_min le_rfl (hqmono m m' h))
  have hU : (⋃ m, Iic (b m)) = Iic a ∩ {s | ∀ k, s k < 1} := by
    ext s
    simp only [mem_iUnion, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨fun k => (hm k).trans (min_le_left _ _),
        fun k => lt_of_le_of_lt ((hm k).trans (min_le_right _ _)) (hq1 m)⟩
    · rintro ⟨hsa, hs1⟩
      have hex : ∀ k, ∃ m : ℕ, s k ≤ 1 - 1 / ((m : ℝ) + 1) := fun k => by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hs1 k))
        exact ⟨m, by linarith⟩
      choose m hm using hex
      exact ⟨Finset.univ.sup m, fun k => le_min (hsa k)
        ((hm k).trans (hqmono _ _ (Finset.le_sup (Finset.mem_univ k))))⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at h1
  have hlim : Tendsto (fun m : ℕ => P (Iic (b m))) atTop
      (𝓝 (ENNReal.ofReal (∏ k, min (a k) 1))) := by
    have heq : ∀ m, P (Iic (b m)) = ENNReal.ofReal (∏ k, b m k) := fun m => H0 (b m) (hb_mem m)
    simp_rw [heq]
    refine ENNReal.tendsto_ofReal ?_
    refine tendsto_finsetProd _ (fun k _ => ?_)
    have h0 : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    exact tendsto_const_nhds.min h0
  exact tendsto_nhds_unique h1 hlim

/-- A probability measure supported on `unitCube d` whose CDF matches `∏ xₖ` on `[0,1)^d` agrees
with `∏ k, uniformOnUnitInterval (Iic (a k))` on every lower orthant `Iic a`. -/
theorem measure_Iic_eq_prod {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (hcube : P (unitCube d)ᶜ = 0)
    (H0 : ∀ x : Fin d → ℝ, (∀ k, 0 ≤ x k ∧ x k < 1) → P (Iic x) = ENNReal.ofReal (∏ k, x k))
    (a : Fin d → ℝ) :
    P (Iic a) = ∏ k, uniformOnUnitInterval (Iic (a k)) := by
  simp_rw [cvmUnif_Iic]
  by_cases hneg : ∃ k, a k < 0
  · obtain ⟨k0, hk0⟩ := hneg
    have h1 : P (Iic a) = 0 := by
      refine measure_mono_null ?_ hcube
      intro s hs hcu
      have h2 := (hcu k0 (Set.mem_univ k0)).1
      have h3 := hs k0
      linarith
    rw [h1]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    rw [ENNReal.ofReal_eq_zero]
    exact (min_le_left _ _).trans hk0.le
  · have hnn : ∀ k, 0 ≤ a k := fun k => not_lt.1 (fun h => hneg ⟨k, h⟩)
    set G : Set (Fin d → ℝ) := {s | ∀ k, s k < 1} with hGdef
    have hGeq : G = Set.pi Set.univ (fun _ => Iio (1 : ℝ)) := by
      ext s; simp [hGdef]
    have hGmeas : MeasurableSet G := by
      rw [hGeq]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Iio)
    have hGsub : G ⊆ Iic (fun _ => (1 : ℝ)) := fun s hs k => (hs k).le
    have hG1 : P G = 1 := by
      have hsub := measure_Iic_inter_G P H0 (fun _ => 1) (fun _ => zero_le_one)
      rw [Set.inter_eq_right.2 hGsub] at hsub
      rw [hsub]
      simp
    have hGc : P Gᶜ = 0 := (prob_compl_eq_zero_iff hGmeas).2 hG1
    have h5 : P (Iic a) = P (Iic a ∩ G) := (measure_inter_conull hGc).symm
    rw [h5, measure_Iic_inter_G P H0 a hnn]
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro k _
    exact le_min (hnn k) zero_le_one

/-- **Distribution functions on `[0,1)^d` determine the law.** -/
theorem eq_nu_of_cdf_agree {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (hcube : P (unitCube d)ᶜ = 0)
    (H0 : ∀ x : Fin d → ℝ, (∀ k, 0 ≤ x k ∧ x k < 1) → P (Iic x) = ENNReal.ofReal (∏ k, x k)) :
    cvmUnitNu d = P := by
  show Measure.pi (fun _ : Fin d => uniformOnUnitInterval) = P
  refine Measure.pi_eq_generateFrom (C := fun _ => range (Iic : ℝ → Set ℝ)) ?_
    (fun _ => isPiSystem_Iic) ?_ ?_
  · intro _
    exact ((borel_eq_generateFrom_Iic ℝ).symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm)
  · intro _
    exact { set := fun n => Iic (n : ℝ)
            set_mem := fun n => mem_range_self _
            finite := fun n => measure_lt_top _ _
            spanning := by
              ext x
              simp only [mem_iUnion, mem_Iic, Set.mem_univ, iff_true]
              exact exists_nat_ge x }
  · intro s hs
    choose a ha using hs
    have hs' : s = fun i => Iic (a i) := funext (fun i => (ha i).symm)
    subst hs'
    rw [Set.pi_univ_Iic]
    exact measure_Iic_eq_prod P hcube H0 a

private theorem cvm_exists_good_point {d : ℕ} (good : (Fin d → Set.Icc (0 : ℝ) 1) → Prop)
    (hae : ∀ᵐ pt ∂(volume : Measure (Fin d → Set.Icc (0 : ℝ) 1)), good pt)
    (a b : Fin d → ℝ) (hab : ∀ k, 0 ≤ a k ∧ a k < b k ∧ b k ≤ 1) :
    ∃ pt : Fin d → Set.Icc (0 : ℝ) 1, (∀ k, a k < (pt k : ℝ) ∧ (pt k : ℝ) < b k) ∧ good pt := by
  by_contra hcon
  have hcon' : ∀ pt : Fin d → Set.Icc (0 : ℝ) 1, (∀ k, a k < (pt k : ℝ) ∧ (pt k : ℝ) < b k) →
      ¬ good pt := fun pt h hg => hcon ⟨pt, h, hg⟩
  let aS : ∀ _ : Fin d, Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨a k, (hab k).1, ((hab k).2.1.le.trans (hab k).2.2)⟩
  let bS : ∀ _ : Fin d, Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨b k, ((hab k).1.trans (hab k).2.1.le), (hab k).2.2⟩
  set B : Set (Fin d → Set.Icc (0 : ℝ) 1) := Set.pi Set.univ (fun k => Set.Ioo (aS k) (bS k))
  have hvolB : volume B = ∏ k, ENNReal.ofReal (b k - a k) := by
    show volume (Set.pi Set.univ (fun k => Set.Ioo (aS k) (bS k))) = _
    rw [volume_pi_pi]
    simp_rw [unitInterval.volume_Ioo]
    congr 1 with k
    try rfl
  have hpos : 0 < volume B := by
    rw [hvolB]
    refine Finset.prod_induction (fun k => ENNReal.ofReal (b k - a k)) (fun x => 0 < x)
      (fun x y hx hy => ENNReal.mul_pos (ne_of_gt hx) (ne_of_gt hy)) zero_lt_one
      (fun k _ => ?_)
    rw [ENNReal.ofReal_pos]
    exact sub_pos.mpr (hab k).2.1
  have hnull : volume B = 0 := by
    have h0 := ae_iff.1 hae
    refine measure_mono_null (fun pt hpt => hcon' pt (fun k => ?_)) h0
    have hk := hpt k (Set.mem_univ k)
    exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  exact absurd hnull hpos.ne'

/-- The real-valued distribution function of `P` at `x`. -/
noncomputable def cdfAt {d : ℕ} (P : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ := P.real (Iic x)

/-- `cdfAt P` is monotone in the coordinatewise order. -/
theorem cdfAt_mono {d : ℕ} (P : Measure (Fin d → ℝ)) [IsFiniteMeasure P] {x y : Fin d → ℝ}
    (h : x ≤ y) : cdfAt P x ≤ cdfAt P y :=
  measureReal_mono (Iic_subset_Iic.2 h)

/-- `cdfAt P` is nonnegative everywhere. -/
theorem cdfAt_nonneg {d : ℕ} (P : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : 0 ≤ cdfAt P x :=
  measureReal_nonneg

/-- If `F_P = ∏ xₖ` for a.e. point of the cube, then `F_P ≤ ∏ xₖ` on `[0,1)^d`. -/
theorem cdfAt_le_prod {d : ℕ} (P : Measure (Fin d → ℝ)) [IsFiniteMeasure P]
    (hae : ∀ᵐ pt ∂(volume : Measure (Fin d → Set.Icc (0 : ℝ) 1)),
      cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ))
    (x : Fin d → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k < 1) : cdfAt P x ≤ ∏ k, x k := by
  by_contra hlt
  have hlt' : ∏ k, x k < cdfAt P x := not_le.1 hlt
  have hcont : Continuous (fun ε : ℝ => ∏ k, (x k + ε)) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ => ∏ k, (x k + ε)) (𝓝 0) (𝓝 (∏ k, (x k + 0))) :=
    hcont.tendsto 0
  simp only [add_zero] at h0
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∏ k, (x k + ε) < cdfAt P x := h0.eventually (gt_mem_nhds hlt')
  have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, x k + ε < 1 := by
    rw [Filter.eventually_all]
    intro k
    have hc : Tendsto (fun ε : ℝ => x k + ε) (𝓝 0) (𝓝 (x k + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at hc
    exact hc.eventually (gt_mem_nhds (hx k).2)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∏ k, (x k + ε) < cdfAt P x ∧ ∀ k, x k + ε < 1) ∧ ε ∈ Ioi (0 : ℝ) :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (e1.and e2)).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hε1, hε2⟩, hεpos⟩ := e3.exists
  have hεpos' : 0 < ε := hεpos
  obtain ⟨pt, hpt, hgood⟩ := cvm_exists_good_point
    (fun pt => cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ)) hae x (fun k => x k + ε)
    (fun k => ⟨(hx k).1, by linarith, (hε2 k).le⟩)
  have h3 : cdfAt P x ≤ cdfAt P (fun k => (pt k : ℝ)) :=
    cdfAt_mono P (fun k => (hpt k).1.le)
  have h4 : ∏ k, (pt k : ℝ) ≤ ∏ k, (x k + ε) :=
    Finset.prod_le_prod₀ (fun k _ => (pt k).2.1) (fun k _ => (hpt k).2.le)
  linarith [hgood]

/-- Lower bound `∏ xₖ ≤ F_P(x)` on `(0,1)^d` from a.e. equality on the cube. -/
theorem prod_le_cdfAt {d : ℕ} (P : Measure (Fin d → ℝ)) [IsFiniteMeasure P]
    (hae : ∀ᵐ pt ∂(volume : Measure (Fin d → Set.Icc (0 : ℝ) 1)),
      cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ))
    (x : Fin d → ℝ) (hx : ∀ k, 0 < x k ∧ x k < 1) : ∏ k, x k ≤ cdfAt P x := by
  by_contra hlt
  have hlt' : cdfAt P x < ∏ k, x k := not_le.1 hlt
  have hcont : Continuous (fun ε : ℝ => ∏ k, (x k - ε)) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ => ∏ k, (x k - ε)) (𝓝 0) (𝓝 (∏ k, (x k - 0))) :=
    hcont.tendsto 0
  simp only [sub_zero] at h0
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), cdfAt P x < ∏ k, (x k - ε) := h0.eventually (lt_mem_nhds hlt')
  have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, 0 < x k - ε := by
    rw [Filter.eventually_all]
    intro k
    have hc : Tendsto (fun ε : ℝ => x k - ε) (𝓝 0) (𝓝 (x k - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at hc
    exact hc.eventually (lt_mem_nhds (hx k).1)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (cdfAt P x < ∏ k, (x k - ε) ∧ ∀ k, 0 < x k - ε) ∧ ε ∈ Ioi (0 : ℝ) :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (e1.and e2)).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hε1, hε2⟩, hεpos⟩ := e3.exists
  have hεpos' : 0 < ε := hεpos
  obtain ⟨pt, hpt, hgood⟩ := cvm_exists_good_point
    (fun pt => cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ)) hae (fun k => x k - ε) x
    (fun k => ⟨(hε2 k).le, by linarith, (hx k).2.le⟩)
  have h3 : cdfAt P (fun k => (pt k : ℝ)) ≤ cdfAt P x :=
    cdfAt_mono P (fun k => (hpt k).2.le)
  have h4 : ∏ k, (x k - ε) ≤ ∏ k, (pt k : ℝ) :=
    Finset.prod_le_prod₀ (fun k _ => (hε2 k).le) (fun k _ => (hpt k).1.le)
  linarith [hgood]

/-- Exact equality `cdfAt P x = ∏ xₖ` on `[0,1)^d` from a.e. equality on the cube. -/
theorem cdfAt_eq_prod {d : ℕ} (P : Measure (Fin d → ℝ)) [IsFiniteMeasure P]
    (hae : ∀ᵐ pt ∂(volume : Measure (Fin d → Set.Icc (0 : ℝ) 1)),
      cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ))
    (x : Fin d → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k < 1) : cdfAt P x = ∏ k, x k := by
  by_cases hz : ∃ k, x k = 0
  · obtain ⟨k0, hk0⟩ := hz
    have hprod : ∏ k, x k = 0 := Finset.prod_eq_zero (Finset.mem_univ k0) hk0
    have hle := cdfAt_le_prod P hae x hx
    rw [hprod] at hle ⊢
    exact le_antisymm hle (cdfAt_nonneg P x)
  · have hpos : ∀ k, 0 < x k := fun k =>
      lt_of_le_of_ne (hx k).1 (fun h => hz ⟨k, h.symm⟩)
    exact le_antisymm (cdfAt_le_prod P hae x hx) (prod_le_cdfAt P hae x (fun k => ⟨hpos k, (hx k).2⟩))

/-- `popCvmMean` at the all-low corner is the distribution function `cdfAt P`. -/
theorem popCvmMean_lowCorner {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (pt : Fin d → Set.Icc (0 : ℝ) 1) :
    popCvmMean P ((fun _ => false : Corner d), pt) = cdfAt P (fun k => (pt k : ℝ)) := by
  unfold popCvmMean cdfAt
  have hfun : (cvmInd ((fun _ => false : Corner d), pt))
      = (Iic (fun k => (pt k : ℝ))).indicator (fun _ => (1 : ℝ)) := by
    funext a
    unfold cvmInd
    have hiff : cornerLe (fun _ => false : Corner d) a (fun k => (pt k : ℝ))
        ↔ a ≤ (fun k => (pt k : ℝ)) := by
      constructor
      · intro h k; simpa using h k
      · intro h k; simpa using h k
    show (if cornerLe (fun _ => false : Corner d) a (fun k => (pt k : ℝ)) then (1 : ℝ) else 0)
      = (Iic (fun k => (pt k : ℝ))).indicator (fun _ => (1 : ℝ)) a
    by_cases h : a ≤ (fun k => (pt k : ℝ))
    · rw [Set.indicator_of_mem (by exact h), ite_eq_left (hiff.2 h)]
    · rw [Set.indicator_of_notMem (by exact h), ite_eq_right (fun h' => h (hiff.1 h'))]
  rw [hfun, integral_indicator_const _ measurableSet_Iic]
  simp

/-- Any `cornerMeasure d`-a.e. property holds at every corner `c0`. -/
theorem cornerMeasure_ae_apply {d : ℕ} {c0 : Corner d} {p : Corner d → Prop}
    (h : ∀ᵐ c ∂(cornerMeasure d), p c) : p c0 := by
  by_contra hn
  have h0 := ae_iff.1 h
  have hm : cornerMeasure d {c0} = 0 :=
    measure_mono_null (singleton_subset_iff.2 hn) h0
  rw [cornerMeasure_singleton c0] at hm
  simp at hm

/-- **If `Δ(P) = 0` then `F_P = ∏ xₖ` almost everywhere in the cube.** -/
theorem lowCorner_ae_of_pop_eq_zero {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (h0 : popOmegaBarSqDFull P = 0) :
    ∀ᵐ pt ∂(volume : Measure (Fin d → Set.Icc (0 : ℝ) 1)),
      cdfAt P (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ) := by
  have hint := integrable_popOmegaBarSqDFull_integrand P
  have hnn : 0 ≤ᵐ[cvmIndexMeasure d]
      (fun j : CvMIndex d => (popCvmMean P j - cornerCdf j.1 j.pt) ^ 2) :=
    Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  have hae2 : ∀ᵐ z ∂((cornerMeasure d).prod (volume : Measure (Fin d → Set.Icc (0 : ℝ) 1))),
      (popCvmMean P z - cornerCdf z.1 (CvMIndex.pt z)) ^ 2 = 0 := hae
  have hae3 := Measure.ae_ae_of_ae_prod hae2
  have hae4 := cornerMeasure_ae_apply (c0 := fun _ => false) hae3
  filter_upwards [hae4] with pt hpt
  have h1 : (popCvmMean P ((fun _ => false : Corner d), pt) -
      cornerCdf (fun _ => false : Corner d) (fun k => (pt k : ℝ))) ^ 2 = 0 := hpt
  have h2 := sq_eq_zero_iff.1 h1
  rw [popCvmMean_lowCorner P pt] at h2
  have h3 : cornerCdf (fun _ => false : Corner d) (fun k => (pt k : ℝ)) = ∏ k, (pt k : ℝ) := rfl
  rw [h3] at h2
  exact sub_eq_zero.1 h2

/-- **Positivity of the population functional for every non-uniform alternative on the cube.** -/
theorem popOmegaBarSqDFull_pos_of_ne_uniform {d : ℕ} (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] (hcube : P (unitCube d)ᶜ = 0) (hne : P ≠ cvmUnitNu d) :
    0 < popOmegaBarSqDFull P := by
  by_contra hle
  have hge : 0 ≤ popOmegaBarSqDFull P :=
    integral_nonneg (fun _ => sq_nonneg _)
  have h0 : popOmegaBarSqDFull P = 0 := le_antisymm (not_lt.1 hle) hge
  have hae := lowCorner_ae_of_pop_eq_zero P h0
  have H0 : ∀ x : Fin d → ℝ, (∀ k, 0 ≤ x k ∧ x k < 1) →
      P (Iic x) = ENNReal.ofReal (∏ k, x k) := by
    intro x hx
    have hcdf := cdfAt_eq_prod P hae x hx
    unfold cdfAt at hcdf
    rw [← hcdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact hne (eq_nu_of_cdf_agree P hcube H0).symm

/-- **Unconditional a.s. divergence on the cube.** For i.i.d. data with a law `P` on `unitCube d`
different from `cvmUnitNu d`, `n · ω̄²_{n,d} → ∞` almost surely. -/
theorem consistency_ae_of_ne_uniform {d : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω' → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (hcube : P (unitCube d)ᶜ = 0) (hne : P ≠ cvmUnitNu d) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => normStat X n ω) atTop atTop :=
  consistency_ae_full X hXm hindep hident hlaw (popOmegaBarSqDFull_pos_of_ne_uniform P hcube hne)

/-- **Omnibus power consistency on the cube.** For every non-uniform probability law `P` supported
on `unitCube d`, the rejection probability of `rejectCvM hd α` converges to `1`. -/
theorem rejectCvM_consistent_of_ne_uniform {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (hXm : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P)
    (hmeas : ∀ n : ℕ, Measurable fun ω => normStat X n ω)
    (hcube : P (unitCube d)ᶜ = 0) (hne : P ≠ cvmUnitNu d) :
    Tendsto (fun n : ℕ => μ.real {ω : Ω | rejectCvM hd α (fun i : Fin n => X (i : ℕ) ω)})
      atTop (𝓝 1) :=
  rejectCvM_consistent_full hd α μ X hXm hindep hident hlaw hmeas
    (popOmegaBarSqDFull_pos_of_ne_uniform P hcube hne)

/-! ### Assembled general-`d` origin-invariant CvM test theorem -/

/-- **Existence of a general-`d`, origin-invariant, omnibus-consistent Cramér–von Mises test.**
For every dimension `d ≥ 1` and level `0 < α < 1`, there exists a sequence of measurable
rejection regions invariant under all `2^d` corner reflections on the cube, with asymptotic null
size `α`, consistency against every alternative with positive `popOmegaBarSqDFull P`, omnibus
consistency against every non-uniform probability law supported on `unitCube d`, and non-trivial
power against interior Dirac point masses. -/
theorem exists_origin_invariant_cvm_test {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ R : (n : ℕ) → Set (Fin n → Fin d → ℝ),
      -- 1. measurability
      (∀ n, MeasurableSet (R n)) ∧
      -- 2. invariance under every corner reflection (change of origin) for samples in the cube
      (∀ (n : ℕ) (b : Corner d) (X : Fin n → Fin d → ℝ), InCube X →
        (reflectSample b X ∈ R n ↔ X ∈ R n)) ∧
      -- 3. exact asymptotic size α under complete spatial randomness
      Tendsto (fun n => (cvmSampleMeasure d n).real (R n)) atTop (𝓝 α) ∧
      -- 4a. consistency against every fixed alternative with positive population distance
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ),
        (∀ i, Measurable (X i)) →
        (Pairwise fun i j => IndepFun (X i) (X j) μ) →
        (∀ i, IdentDistrib (X i) (X 0) μ μ) →
        Measure.map (X 0) μ = P →
        (∀ n, Measurable fun ω => normStat X n ω) →
        0 < popOmegaBarSqDFull P →
        Tendsto (fun n => μ.real {ω | (fun i : Fin n => X (↑i) ω) ∈ R n}) atTop (𝓝 1)) ∧
      -- 4b. omnibus consistency against every non-uniform alternative on the unit cube
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ),
        (∀ i, Measurable (X i)) →
        (Pairwise fun i j => IndepFun (X i) (X j) μ) →
        (∀ i, IdentDistrib (X i) (X 0) μ μ) →
        Measure.map (X 0) μ = P →
        (∀ n, Measurable fun ω => normStat X n ω) →
        P (unitCube d)ᶜ = 0 →
        P ≠ cvmUnitNu d →
        Tendsto (fun n => μ.real {ω | (fun i : Fin n => X (↑i) ω) ∈ R n}) atTop (𝓝 1)) ∧
      -- 5. non-triviality: Dirac alternatives at interior points are detected
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Fin d → ℝ),
        (∀ i, Measurable (X i)) →
        (Pairwise fun i j => IndepFun (X i) (X j) μ) →
        (∀ i, IdentDistrib (X i) (X 0) μ μ) →
        ∀ (p : Fin d → ℝ), (∀ k, 0 < p k) → (∀ k, p k < 1) →
        Measure.map (X 0) μ = Measure.dirac p →
        (∀ n, Measurable fun ω => normStat X n ω) →
        Tendsto (fun n => μ.real {ω | (fun i : Fin n => X (↑i) ω) ∈ R n}) atTop (𝓝 1)) := by
  have : Nonempty (CvMIndex d) :=
    ⟨((fun _ => false : Corner d),
      (fun _ => ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ : Fin d → Set.Icc (0 : ℝ) 1))⟩
  refine ⟨fun n => {X | rejectCvM (n := n) hd α X}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact rejectCvM_measurableSet hd α
  · intro n b X hX
    exact rejectCvM_reflection_invariant hd α b X hX
  · exact rejectCvM_asymptotic_size hd h0 h1
  · intro Ω _ μ _ P _ X hm hind hid hlaw hnorm hpos
    exact rejectCvM_consistent_full hd α μ X hm hind hid hlaw hnorm hpos
  · intro Ω _ μ _ P _ X hm hind hid hlaw hnorm hcube hne
    exact rejectCvM_consistent_of_ne_uniform hd α μ X hm hind hid hlaw hnorm hcube hne
  · intro Ω _ μ _ X hm hind hid p hp0 hp1 hlaw hnorm
    exact rejectCvM_consistent_of_dirac hd α μ X hm hind hid p hp0 hp1 hlaw hnorm

/-! ### Probability integral transform for continuous product laws -/

/-- Any atomless probability measure on `ℝ` has a continuous CDF. -/
theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmono : Monotone (cdf μ) := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h0 : (cdf μ).measure {x} = 0 := by
    rw [measure_cdf]; exact measure_singleton x
  rw [StieltjesFunction.measure_singleton] at h0
  have h1 : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h0
  have h2 : Function.leftLim (cdf μ) x ≤ cdf μ x := hmono.leftLim_le le_rfl
  linarith

/-- **Probability integral transform, one dimension.** `cdf μ` pushes any atomless probability
measure `μ` on `ℝ` forward to `uniformOnUnitInterval`. -/
theorem map_cdf_eq_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ) = uniformOnUnitInterval := by
  have hF : Continuous (cdf μ) := continuous_cdf_of_noAtoms μ
  have hmeas : Measurable (cdf μ) := hF.measurable
  have : IsProbabilityMeasure (μ.map (cdf μ)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic]
  unfold uniformOnUnitInterval
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases ht0 : t < 0
  · have e1 : cdf μ ⁻¹' Iic t = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (cdf_nonneg μ x)
    have e2 : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      linarith
    rw [e1, e2]; simp
  by_cases ht1 : 1 ≤ t
  · have e1 : cdf μ ⁻¹' Iic t = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, Set.mem_univ, iff_true]
      exact (cdf_le_one μ x).trans ht1
    have e2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.2.trans ht1, h⟩
    rw [e1, e2]; simp
  have ht0 := not_lt.1 ht0
  have ht1 := not_le.1 ht1
  have e2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht1.le⟩
  rw [e2, Real.volume_Icc, sub_zero]
  by_cases hS : (cdf μ ⁻¹' Iic t).Nonempty
  · have hclosed : IsClosed (cdf μ ⁻¹' Iic t) := isClosed_Iic.preimage hF
    have hbdd : BddAbove (cdf μ ⁻¹' Iic t) := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1))
      refine ⟨N, fun x hx => ?_⟩
      by_contra h
      have h' := not_le.1 h
      have hlt := hN x h'.le
      have hx' : cdf μ x ≤ t := hx
      linarith
    set a := sSup (cdf μ ⁻¹' Iic t)
    have haS : a ∈ cdf μ ⁻¹' Iic t := hclosed.csSup_mem hS hbdd
    have hSeq : cdf μ ⁻¹' Iic t = Iic a := by
      ext x
      constructor
      · intro hx; exact le_csSup hbdd hx
      · intro hx
        have hle : cdf μ x ≤ cdf μ a := monotone_cdf μ hx
        exact hle.trans haS
    have hgt : ∀ x, a < x → t < cdf μ x := by
      intro x hx
      by_contra h
      have h' := not_lt.1 h
      have hmem : x ∈ cdf μ ⁻¹' Iic t := h'
      exact absurd (le_csSup hbdd hmem) (not_le.2 hx)
    have hFa_le : cdf μ a ≤ t := haS
    have hT : Tendsto (cdf μ) (𝓝[>] a) (𝓝 (cdf μ a)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in 𝓝[>] a, t ≤ cdf μ x :=
      eventually_nhdsWithin_of_forall (fun x hx => (hgt x hx).le)
    have hFa_ge : t ≤ cdf μ a := ge_of_tendsto hT hev
    have hFa : cdf μ a = t := le_antisymm hFa_le hFa_ge
    rw [hSeq, ← ofReal_cdf μ a, hFa]
  · have ht : t = 0 := by
      by_contra hne
      have tpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
      obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds tpos)).exists
      exact hS ⟨x, le_of_lt hx⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hS]
    simp [ht]

/-- **Product-law PIT.** Coordinatewise marginal CDF transformation sends a product of atomless
probability measures on `ℝ` to `cvmUnitNu d`. -/
theorem pi_map_cdf_eq_nu {d : ℕ} (μ : Fin d → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, NullSingletonClass (μ k)] :
    (Measure.pi μ).map (fun x k => cdf (μ k) (x k)) = cvmUnitNu d := by
  have : ∀ k, SigmaFinite ((μ k).map (cdf (μ k))) := fun k => by
    rw [map_cdf_eq_uniform (μ k)]; infer_instance
  have h := Measure.pi_map_pi (μ := μ) (f := fun k => cdf (μ k))
    (fun k => (continuous_cdf_of_noAtoms (μ k)).measurable.aemeasurable)
  rw [h]
  simp_rw [map_cdf_eq_uniform]

/-- **Sample-level PIT.** Applying coordinatewise marginal CDFs to `n` i.i.d. draws from a
continuous product law yields `dataMeasure n d`. -/
theorem sample_pit_eq_dataMeasure {n d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, NullSingletonClass (μ k)] :
    (Measure.pi fun _ : Fin n => Measure.pi μ).map
        (fun X i k => cdf (μ k) (X i k)) = dataMeasure n d := by
  have : ∀ _ : Fin n, SigmaFinite ((Measure.pi μ).map (fun x k => cdf (μ k) (x k))) :=
    fun _ => by rw [pi_map_cdf_eq_nu μ]; infer_instance
  have hmeas : Measurable (fun (x : Fin d → ℝ) (k : Fin d) => cdf (μ k) (x k)) :=
    Measurable.of_eval (fun k => (continuous_cdf_of_noAtoms (μ k)).measurable.comp
      (measurable_pi_apply k))
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi μ)
    (f := fun _ => fun (x : Fin d → ℝ) (k : Fin d) => cdf (μ k) (x k))
    (fun _ => hmeas.aemeasurable)
  rw [h]
  simp_rw [pi_map_cdf_eq_nu μ]
  rfl

/-- **Rejection probabilities coincide.** Any measurable event of transformed datasets has the same
probability under a continuous product law as under complete spatial randomness `dataMeasure n d`. -/
theorem pit_rejection_prob_eq {n d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, NullSingletonClass (μ k)]
    (A : Set (Fin n → Fin d → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => Measure.pi μ)
        {X | (fun i k => cdf (μ k) (X i k)) ∈ A} = dataMeasure n d A := by
  have hmeas : Measurable (fun (X : Fin n → Fin d → ℝ) (i : Fin n) (k : Fin d) =>
      cdf (μ k) (X i k)) :=
    Measurable.of_eval (fun i => Measurable.of_eval (fun k =>
      (continuous_cdf_of_noAtoms (μ k)).measurable.comp
        ((measurable_pi_apply k).comp (measurable_pi_apply i))))
  rw [← sample_pit_eq_dataMeasure (n := n) μ, Measure.map_apply hmeas hA]
  rfl

/-- **Distribution-freeness of `omegaBarSqD` over continuous product laws.** -/
theorem pit_cvm_tail_eq {n d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, NullSingletonClass (μ k)] (c : ℝ) :
    (Measure.pi fun _ : Fin n => Measure.pi μ)
        {X | c ≤ omegaBarSqD (fun i k => cdf (μ k) (X i k))}
      = dataMeasure n d {X | c ≤ omegaBarSqD X} :=
  pit_rejection_prob_eq μ {X | c ≤ omegaBarSqD X}
    (measurableSet_le measurable_const measurable_omegaBarSqD)

/-- Any measure on `ℝ` absolutely continuous with respect to Lebesgue measure has no atoms. -/
theorem nullSingletonClass_of_absolutelyContinuous (μ : Measure ℝ) (h : μ ≪ volume) :
    NullSingletonClass μ :=
  ⟨fun x => h (Real.volume_singleton (a := x))⟩

/-! ### Singular-copula counterexample: `∫₀¹ ∫₀¹ (W(x,y) - xy)² dy dx = 1/90` -/

/-- The bivariate Fréchet–Hoeffding lower bound copula `W(x, y) = max(x + y - 1, 0)`. -/
def frechetW (x y : ℝ) : ℝ := max (x + y - 1) 0

/-- The bivariate independence copula `Π(x, y) = x * y`. -/
def indepProd (x y : ℝ) : ℝ := x * y

/-- Squared pointwise discrepancy `(W(x, y) - x * y)²` between the Fréchet lower bound and
independence. -/
def copulaDiffSq (x y : ℝ) : ℝ := (frechetW x y - indepProd x y) ^ 2

/-- Inner integral `∫₀¹ (W(x,y) - xy)² dy = x²(1-x)² / 3` for `x ∈ [0,1]`. -/
theorem copula_inner_integral (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, copulaDiffSq x y = x ^ 2 * (1 - x) ^ 2 / 3 := by
  simp only [copulaDiffSq, frechetW, indepProd]
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun y => (max (x + y - 1) 0 - x * y) ^ 2) volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - x)) (hint (1 - x) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 - x), (max (x + y - 1) 0 - x * y) ^ 2
      = ∫ y in (0 : ℝ)..(1 - x), x ^ 2 * y ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only
    rw [max_eq_right (by linarith [hy.2])]
    ring
  have h2 : ∫ y in (1 - x)..1, (max (x + y - 1) 0 - x * y) ^ 2
      = ∫ y in (1 - x)..1, (1 - x) ^ 2 * (y - 1) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only
    rw [max_eq_left (by linarith [hy.1])]
    ring
  rw [h1, h2]
  have h3 : ∫ y in (0 : ℝ)..(1 - x), x ^ 2 * y ^ 2 = x ^ 2 * (1 - x) ^ 3 / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have h4 : ∫ y in (1 - x)..1, (1 - x) ^ 2 * (y - 1) ^ 2 = (1 - x) ^ 2 * x ^ 3 / 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t => t ^ 2)]
    rw [integral_pow]
    ring_nf
  rw [h3, h4]
  ring

/-- **Counterexample integral.** `∫₀¹ ∫₀¹ (W(x,y) - xy)² dy dx = 1/90`. -/
theorem copula_counterexample_integral :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, copulaDiffSq x y = 1 / 90 := by
  have h : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, copulaDiffSq x y
      = ∫ x in (0 : ℝ)..1, (x ^ 2 - 2 * x ^ 3 + x ^ 4) / 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [copula_inner_integral x hx.1 hx.2]
    ring
  rw [h]
  have e : ∀ x : ℝ,
      (x ^ 2 - 2 * x ^ 3 + x ^ 4) / 3 = (1 / 3) * x ^ 2 - (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4 :=
    fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  all_goals first
    | exact (Continuous.intervalIntegrable (by fun_prop) _ _)

end SteinGate
