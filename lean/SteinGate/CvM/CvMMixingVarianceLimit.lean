/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-P11-M1: Cesàro variance limit for the mixing long-run covariance

Under second-order stationarity and mixing summability, the normalized partial-sum
variance converges to the long-run covariance.

## Roadmap
* cesaro_limit_of_summable — ✔
* cov_cesaro_eq_weighted_sum — ✔
* cvmMixingVarianceLimit — ✔
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.CvM.GeneralDCvMMixingEmbedding
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology SteinGate

/-!
### Cesàro limit for absolutely summable sequences over ℤ
-/

/-- If `γ : ℤ → ℝ` is absolutely summable, then the Cesàro-weighted partial sum
`∑_{r=-(n-1)}^{n-1} (1 - |r|/n) · γ r` converges to `∑_{r : ℤ} γ r`. -/
theorem cesaro_limit_of_summable
    (γ : ℤ → ℝ) (hγ : Summable (fun r => |γ r|)) :
    Tendsto
      (fun n : ℕ => ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ),
          (1 - (r.natAbs : ℝ) / n) * γ r)
      atTop
      (nhds (∑' r : ℤ, γ r)) := by
  have hγs : Summable γ := hγ.of_abs
  set S := ∑' r : ℤ, γ r
  have hSn : Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc (-(n-1 : ℤ)) (n-1 : ℤ), γ r)
      atTop (nhds S) := by
    have h_exhaust : Tendsto (fun n : ℕ => Finset.Icc (-(n-1 : ℤ)) (n-1 : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro s
      filter_upwards [eventually_ge_atTop (s.sup (fun x => x.natAbs) + 1)] with n hn
      intro x hx
      rw [Finset.mem_Icc]
      have hx_le : x.natAbs ≤ s.sup (fun x => x.natAbs) := Finset.le_sup hx
      constructor <;> omega
    exact hγs.hasSum.comp h_exhaust
  have hdec : ∀ (n : ℕ) (hn : 0 < n),
      ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (1 - (r.natAbs : ℝ) / n) * γ r
      = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), γ r
        - (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r := by
    intro n hn
    have h1 : (fun r : ℤ => (1 - (r.natAbs : ℝ) / n) * γ r)
        = (fun r : ℤ => γ r - (1 / (n : ℝ)) * ((r.natAbs : ℝ) * γ r)) := by
      ext r; ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcorr : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ),
        (r.natAbs : ℝ) * γ r) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_tail_pos : 0 < ε / 2 := by linarith
    have htail_nhds : Tendsto (fun M : ℕ => (∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) atTop (nhds 0) := by
      have h1 : Tendsto (fun M : ℕ => ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) atTop (nhds (∑' r, |γ r|)) := by
        have h_exhaust : Tendsto (fun M : ℕ => Finset.Icc (-(M:ℤ)) (M:ℤ)) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro s
          filter_upwards [eventually_ge_atTop (s.sup (fun x => x.natAbs))] with n hn
          intro x hx
          rw [Finset.mem_Icc]
          have hx_le : x.natAbs ≤ s.sup (fun x => x.natAbs) := Finset.le_sup hx
          constructor <;> omega
        exact hγ.hasSum.comp h_exhaust
      have h2 : Tendsto (fun M : ℕ => (∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|)
          atTop (nhds ((∑' r, |γ r|) - ∑' r, |γ r|)) := tendsto_const_nhds.sub h1
      rw [sub_self] at h2
      exact h2
    rw [Metric.tendsto_atTop] at htail_nhds
    rcases htail_nhds (ε / 2) h_tail_pos with ⟨M, hM⟩
    let C_M := (M : ℝ) * (∑' r, |γ r|) + 1
    have hC_M_pos : 0 < C_M := by positivity
    let N := M + 1 + Nat.ceil (2 * C_M / ε)
    use N
    intro n hn
    have hn_gt_M : M < n := by
      have : M + 1 ≤ N := Nat.le_add_right _ _
      omega
    have hn_pos_nat : 0 < n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hn_inv : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn0
    have h_abs_sum : |∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r|
        ≤ ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r| := by
      calc |∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r|
          ≤ ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), |(r.natAbs : ℝ) * γ r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r| := by
            congr 1; ext r
            rw [abs_mul, abs_of_nonneg (by positivity)]
    have h_subset : Finset.Icc (-(M:ℤ)) (M:ℤ) ⊆ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) := by
      rw [Finset.subset_iff]; intro x hx; rw [Finset.mem_Icc] at *
      constructor <;> omega
    have h_sdiff_sum : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r|
        = (∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r|)
          + ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) \ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r| := by
      rw [← Finset.sum_sdiff h_subset, add_comm]
    have h_subset_bdd : ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r|
        ≤ (M : ℝ) * ∑' r, |γ r| := by
      have h1 : ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r|
          ≤ ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (M : ℝ) * |γ r| := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_Icc] at hr
        gcongr
        have : r.natAbs ≤ M := by omega
        exact_mod_cast this
      rw [← Finset.mul_sum] at h1
      have h2 : ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| ≤ ∑' r, |γ r| :=
        hγ.sum_le_tsum (Finset.Icc (-(M:ℤ)) (M:ℤ)) (fun _ _ => abs_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h_sdiff_bdd : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) \ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r|
        ≤ (n : ℝ) * ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) := by
      have h1 : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) \ Finset.Icc (-(M:ℤ)) (M:ℤ), (r.natAbs : ℝ) * |γ r|
          ≤ ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) \ Finset.Icc (-(M:ℤ)) (M:ℤ), (n : ℝ) * |γ r| := by
        apply Finset.sum_le_sum
        intro r hr
        gcongr
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hr
        have : r.natAbs ≤ n := by omega
        exact_mod_cast this
      rw [← Finset.mul_sum] at h1
      have h2 : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) \ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|
          = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), |γ r| - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| := by
        linarith [Finset.sum_sdiff (f := fun r => |γ r|) h_subset]
      rw [h2] at h1
      have h3 : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), |γ r| ≤ ∑' r, |γ r| :=
        hγ.sum_le_tsum (Finset.Icc (-(n-1:ℤ)) (n-1:ℤ)) (fun _ _ => abs_nonneg _)
      have h4 : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), |γ r| - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|
          ≤ ∑' r, |γ r| - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h_total_sum_bdd : ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r|
        ≤ (M : ℝ) * ∑' r, |γ r| + (n : ℝ) * ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) := by
      rw [h_sdiff_sum]
      linarith
    have h_final_bdd : (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r|
        ≤ (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r|) + ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) := by
      calc (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r|
          ≤ (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r| + (n : ℝ) * ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|)) :=
            mul_le_mul_of_nonneg_left h_total_sum_bdd (by positivity)
        _ = (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r|) + ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) := by
            rw [mul_add]
            congr 1
            rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hn0), one_mul]
    have h_num_lt_CM : (M : ℝ) * ∑' r, |γ r| < C_M := by linarith
    have h_first_term : (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r|) < ε / 2 := by
      have h_n_gt : (n : ℝ) > 2 * C_M / ε := by
        have h_ceil : (Nat.ceil (2 * C_M / ε) : ℝ) ≥ 2 * C_M / ε := Nat.le_ceil _
        have h_N : (N : ℝ) > 2 * C_M / ε := by
          dsimp [N]
          push_cast
          linarith
        exact lt_of_lt_of_le h_N (by exact_mod_cast hn)
      have h_div : C_M / (n : ℝ) < ε / 2 := by
        have h_mult : 2 * C_M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h_n_gt
        rw [div_lt_iff₀ hn0]
        linarith
      calc (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r|)
          = ((M : ℝ) * ∑' r, |γ r|) / (n : ℝ) := by ring
        _ < C_M / (n : ℝ) := div_lt_div_of_pos_right h_num_lt_CM hn0
        _ < ε / 2 := h_div
    have h_second_term : (∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| < ε / 2 := by
      have hM' := hM M (le_refl M)
      rw [Real.dist_eq, sub_zero] at hM'
      have h_nonneg_tail : 0 ≤ (∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| := by
        have h_le : ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r| ≤ ∑' r, |γ r| :=
          hγ.sum_le_tsum (Finset.Icc (-(M:ℤ)) (M:ℤ)) (fun _ _ => abs_nonneg _)
        linarith
      rw [abs_of_nonneg h_nonneg_tail] at hM'
      exact hM'
    have h_calc : 1 / (n : ℝ) * |∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r| < ε := by
      calc 1 / (n : ℝ) * |∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r|
          ≤ 1 / (n : ℝ) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * |γ r| :=
            mul_le_mul_of_nonneg_left h_abs_sum (by positivity)
        _ ≤ (1 / (n : ℝ)) * ((M : ℝ) * ∑' r, |γ r|) + ((∑' r, |γ r|) - ∑ r ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |γ r|) := h_final_bdd
        _ < ε / 2 + ε / 2 := add_lt_add h_first_term h_second_term
        _ = ε := by ring
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hn_inv]
    exact h_calc
  have h_sub := hSn.sub hcorr
  rw [sub_zero] at h_sub
  have hmain : (fun n : ℕ => ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (1 - (r.natAbs : ℝ) / n) * γ r)
      =ᶠ[atTop] (fun n : ℕ => ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), γ r
        - (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), (r.natAbs : ℝ) * γ r) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hdec n hn
  exact h_sub.congr' hmain.symm

lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f P) (C : ℝ) (h_bdd : ∀ ω, |f ω| ≤ C) :
    Integrable f P := by
  have h_const : Integrable (fun _ : Ω => |C|) P := integrable_const |C|
  refine Integrable.mono h_const hf (Eventually.of_forall (fun ω => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  exact (h_bdd ω).trans (le_abs_self C)

/-- Algebraic identity expanding variance of sum as double sum of covariances. -/
theorem expectation_sum_sq_minus_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hZ : ∀ i ∈ s, Integrable (Z i) P)
    (hZZ : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => Z i ω * Z j ω) P) :
    ((∫ ω, (∑ i ∈ s, Z i ω)^2 ∂P) - (∫ ω, ∑ i ∈ s, Z i ω ∂P)^2)
    = ∑ i ∈ s, ∑ j ∈ s, ((∫ ω, Z i ω * Z j ω ∂P) - (∫ ω, Z i ω ∂P) * (∫ ω, Z j ω ∂P)) := by
  have h1 : (∫ ω, (∑ i ∈ s, Z i ω)^2 ∂P) = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, Z i ω * Z j ω ∂P := by
    have h_eq : (fun ω => (∑ i ∈ s, Z i ω)^2) = (fun ω => ∑ i ∈ s, ∑ j ∈ s, Z i ω * Z j ω) := by
      funext ω
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]
    rw [h_eq]
    rw [integral_finsetSum s (fun i hi => integrable_finsetSum s (fun j hj => hZZ i hi j hj))]
    apply Finset.sum_congr rfl; intro i hi
    rw [integral_finsetSum s (fun j hj => hZZ i hi j hj)]
  have h2 : (∫ ω, ∑ i ∈ s, Z i ω ∂P)^2 = ∑ i ∈ s, ∑ j ∈ s, (∫ ω, Z i ω ∂P) * (∫ ω, Z j ω ∂P) := by
    rw [integral_finsetSum s hZ]
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  rw [← Finset.sum_sub_distrib]

lemma sum_Icc_partition (f : ℤ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), f r
    = (∑ i ∈ Finset.range n, f (i + 1)) + (∑ j ∈ Finset.range n, f (- (j + 1 : ℤ))) + f 0 := by
  induction' n with n ih
  · simp
  · push_cast
    have h_subset : Finset.Icc (-(n:ℤ)) (n:ℤ) ⊆ Finset.Icc (-((n:ℤ)+1)) ((n:ℤ)+1) := by
      rw [Finset.subset_iff]; intro x hx; rw [Finset.mem_Icc] at *
      constructor <;> omega
    rw [← Finset.sum_sdiff h_subset]
    have h_diff : ∑ x ∈ Finset.Icc (-((n:ℤ)+1)) ((n:ℤ)+1) \ Finset.Icc (-(n:ℤ)) (n:ℤ), f x
        = f (n + 1) + f (-(n + 1 : ℤ)) := by
      have h_eq : Finset.Icc (-((n:ℤ)+1)) ((n:ℤ)+1) \ Finset.Icc (-(n:ℤ)) (n:ℤ)
          = {(n+1 : ℤ), -(n+1 : ℤ)} := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> intro h <;> omega
      rw [h_eq]
      have h_not_mem : (n + 1 : ℤ) ∉ ({- (n + 1 : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.sum_insert h_not_mem]
      rw [Finset.sum_singleton]
    rw [h_diff, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma double_sum_difference_reindex (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((j : ℤ) - (i : ℤ))
    = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) ((n-1:ℤ)), ((n : ℝ) - (r.natAbs : ℝ)) * f r := by
  induction' n with n ih
  · simp
  · have h_LHS_succ : ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), f ((j : ℤ) - (i : ℤ))
        = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((j : ℤ) - (i : ℤ)))
          + (∑ i ∈ Finset.range n, f ((n : ℤ) - (i : ℤ)))
          + (∑ j ∈ Finset.range n, f ((j : ℤ) - (n : ℤ)))
          + f 0 := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
      ring_nf
    have h_ref1 : ∑ i ∈ Finset.range n, f ((n : ℤ) - (i : ℤ)) = ∑ i ∈ Finset.range n, f (i + 1) := by
      have h_sum : ∑ i ∈ Finset.range n, f ((n : ℤ) - (i : ℤ)) = ∑ i ∈ Finset.range n, f (n - 1 - (i : ℤ) + 1) := by
        congr 1; ext i; rw [show (n : ℤ) - (i : ℤ) = n - 1 - (i : ℤ) + 1 by omega]
      rw [h_sum]
      have h_eq : ∑ i ∈ Finset.range n, f (n - 1 - (i : ℤ) + 1)
          = ∑ i ∈ Finset.range n, f (↑(n - 1 - i) + 1) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        congr 1
        omega
      rw [h_eq]
      have := Finset.sum_range_reflect (fun i => f (i + 1)) n
      exact this
    have h_ref2 : ∑ j ∈ Finset.range n, f ((j : ℤ) - (n : ℤ)) = ∑ j ∈ Finset.range n, f (- (j + 1 : ℤ)) := by
      have h_sum : ∑ j ∈ Finset.range n, f ((j : ℤ) - (n : ℤ)) = ∑ j ∈ Finset.range n, f (- (n - 1 - (j : ℤ) + 1 : ℤ)) := by
        congr 1; ext j; rw [show (j : ℤ) - (n : ℤ) = - (n - 1 - (j : ℤ) + 1 : ℤ) by omega]
      rw [h_sum]
      have h_eq : ∑ j ∈ Finset.range n, f (- (n - 1 - (j : ℤ) + 1 : ℤ))
          = ∑ j ∈ Finset.range n, f (- (↑(n - 1 - j) + 1 : ℤ)) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [Finset.mem_range] at hj
        congr 1
        omega
      rw [h_eq]
      have := Finset.sum_range_reflect (fun j => f (- (j + 1 : ℤ))) n
      exact this
    have h_RHS_succ : ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), (↑(n + 1) - (r.natAbs : ℝ)) * f r
        = (∑ r ∈ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), ((n : ℝ) - (r.natAbs : ℝ)) * f r)
          + ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), f r := by
      have h1 : ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), (↑(n + 1) - (r.natAbs : ℝ)) * f r
          = ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), (((n : ℝ) - (r.natAbs : ℝ)) * f r + f r) := by
        congr 1; ext r
        push_cast
        ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have h_subset : Finset.Icc (-(n-1:ℤ)) (n-1:ℤ) ⊆ Finset.Icc (-(n:ℤ)) (n:ℤ) := by
          rw [Finset.subset_iff]; intro x hx; rw [Finset.mem_Icc] at *
          constructor <;> omega
        rw [← Finset.sum_sdiff h_subset]
        have h_zero : ∑ x ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) \ Finset.Icc (-(n-1:ℤ)) (n-1:ℤ), ((n : ℝ) - (x.natAbs : ℝ)) * f x = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hx
          have hx_abs : x.natAbs = n := by omega
          rw [hx_abs]
          simp
        rw [h_zero, zero_add]
    have h_eq_RHS : ∑ r ∈ Finset.Icc (-(↑(n + 1) - 1 : ℤ)) (↑(n + 1) - 1 : ℤ), (↑(n + 1) - (r.natAbs : ℝ)) * f r
        = ∑ r ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), (↑(n + 1) - (r.natAbs : ℝ)) * f r := by
      congr 1
      · simp
    rw [h_LHS_succ, ih, h_ref1, h_ref2, h_eq_RHS, h_RHS_succ, sum_Icc_partition f n]
    ring

/-- `(1/n)·Var(∑_{i<n} Xᵢ) = ∑_{r=-(n-1)}^{n-1} (1 - |r|/n) · γ(r)`,
where `γ r = Cov(X₀, Xᵣ)` under second-order stationarity. -/
theorem cov_cesaro_eq_weighted_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ)
    (γ : ℤ → ℝ)
    (h_stationary2 : ∀ i j : ℕ,
        (∫ ω, X i ω * X j ω ∂P) - (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P)
        = γ ((j : ℤ) - (i : ℤ)))
    (n : ℕ) (hn : 0 < n)
    (hX : ∀ i < n, Integrable (X i) P)
    (hXX : ∀ i < n, ∀ j < n, Integrable (fun ω => X i ω * X j ω) P) :
    (1 / (n : ℝ)) * ((∫ ω, (∑ i ∈ Finset.range n, X i ω)^2 ∂P)
        - (∫ ω, ∑ i ∈ Finset.range n, X i ω ∂P)^2)
    = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) ((n-1:ℤ)),
        (1 - (r.natAbs : ℝ) / n) * γ r := by
  rw [expectation_sum_sq_minus_sq_sum (Finset.range n) X (fun i hi => hX i (Finset.mem_range.mp hi)) (fun i hi j hj => hXX i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))]
  have h_sum_eq : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((∫ ω, X i ω * X j ω ∂P) - (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P))
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, γ ((j : ℤ) - (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; exact h_stationary2 i j
  rw [h_sum_eq]
  rw [double_sum_difference_reindex γ n]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  have hn_real : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Summability of γ_t follows from mixing decay bounds via the bilinear covariance expansion. -/
lemma summable_gamma_t
    {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    (t : ι → ℝ)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
        @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
          ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (γ_t : ℤ → ℝ)
    (h_stat : ∀ i j : ℕ,
        (∫ ω, (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
            * (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω)) ∂P)
        - (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)
          * (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω) ∂P)
        = γ_t ((j : ℤ) - (i : ℤ))) :
    Summable (fun r => |γ_t r|) := by
  set C := ∑ a : ι, |t a|
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have C2_nn : 0 ≤ C ^ 2 := sq_nonneg C
  have hcov_bdd : ∀ i j : ℕ, i ≠ j →
      |(∫ ω, (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
            * (∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω)) ∂P)
          - (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)
            * (∫ ω, ∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω) ∂P)|
      ≤ 4 * C ^ 2 * φ (((i:ℤ) - (j:ℤ)).natAbs) := by
    intro i j hij
    have hZmeas_i : @Measurable Ω ℝ (sampleSigma Y i) _ (fun ω =>
        ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)) := by
      apply Finset.measurable_sum
      intro a _
      apply Measurable.const_mul
      apply (measurable_indicatorCentered (cs a) (pts a)).comp
      exact measurable_sampleSigma Y i
    have hZmeas_j : @Measurable Ω ℝ (sampleSigma Y j) _ (fun ω =>
        ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω)) := by
      apply Finset.measurable_sum
      intro a _
      apply Measurable.const_mul
      apply (measurable_indicatorCentered (cs a) (pts a)).comp
      exact measurable_sampleSigma Y j
    have hZbdd_i : ∀ ω, |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)| ≤ C := by
      intro ω
      have h1 : |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)|
          ≤ ∑ a : ι, |t a * indicatorCentered (cs a) (pts a) (Y i ω)| := Finset.abs_sum_le_sum_abs _ _
      have h2 : (fun a => |t a * indicatorCentered (cs a) (pts a) (Y i ω)|)
          = (fun a => |t a| * |indicatorCentered (cs a) (pts a) (Y i ω)|) := by
        ext a; rw [abs_mul]
      rw [h2] at h1
      have h3 : ∑ a : ι, |t a| * |indicatorCentered (cs a) (pts a) (Y i ω)|
          ≤ ∑ a : ι, |t a| * 1 := by
        apply Finset.sum_le_sum
        intro a _
        gcongr
        exact abs_indicatorCentered_le_one (cs a) (pts a) (hpts a) (Y i ω)
      have h4 : (∑ a : ι, |t a| * 1) = C := by
        simp only [mul_one]; rfl
      rw [h4] at h3
      exact h1.trans h3
    have hZbdd_j : ∀ ω, |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω)| ≤ C := by
      intro ω
      have h1 : |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω)|
          ≤ ∑ a : ι, |t a * indicatorCentered (cs a) (pts a) (Y j ω)| := Finset.abs_sum_le_sum_abs _ _
      have h2 : (fun a => |t a * indicatorCentered (cs a) (pts a) (Y j ω)|)
          = (fun a => |t a| * |indicatorCentered (cs a) (pts a) (Y j ω)|) := by
        ext a; rw [abs_mul]
      rw [h2] at h1
      have h3 : ∑ a : ι, |t a| * |indicatorCentered (cs a) (pts a) (Y j ω)|
          ≤ ∑ a : ι, |t a| * 1 := by
        apply Finset.sum_le_sum
        intro a _
        gcongr
        exact abs_indicatorCentered_le_one (cs a) (pts a) (hpts a) (Y j ω)
      have h4 : (∑ a : ι, |t a| * 1) = C := by
        simp only [mul_one]; rfl
      rw [h4] at h3
      exact h1.trans h3
    calc |(∫ ω, (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
                * (∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω)) ∂P)
              - (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)
                * (∫ ω, ∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω) ∂P)|
        ≤ 4 * C * C * @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j) :=
          @abs_cov_le_four_mul_alphaMixCoef Ω m0 P _
            (sampleSigma Y i) (sampleSigma Y j)
            (sampleSigma_le Y i (hYm i)) (sampleSigma_le Y j (hYm j))
            _ _ hZmeas_i hZmeas_j C C hZbdd_i hZbdd_j hC0 hC0
      _ ≤ 4 * C ^ 2 * φ (((i:ℤ) - (j:ℤ)).natAbs) := by
          have := hmix i j hij
          nlinarith [sq_nonneg C]
  have h_phi_int : Summable (fun r : ℤ => φ (r.natAbs)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have heq : (fun n : ℕ => φ ((n : ℤ).natAbs)) = (fun n => φ n) := by
        ext n; simp
      rw [heq]
      exact (summable_nat_add_iff 1).mp (summable_phi_shift hφ0 hφsum)
    · have heq : (fun n : ℕ => φ ((-(n : ℤ)).natAbs)) = (fun n => φ n) := by
        ext n; simp
      rw [heq]
      exact (summable_nat_add_iff 1).mp (summable_phi_shift hφ0 hφsum)
  have h_single : Summable (fun r : ℤ => if r = 0 then |γ_t 0| else (0:ℝ)) :=
    (hasSum_ite_eq (0 : ℤ) (|γ_t 0|)).summable
  have h_mul : Summable (fun r : ℤ => 4 * C ^ 2 * φ (r.natAbs)) :=
    h_phi_int.mul_left (4 * C ^ 2)
  have h_g : Summable (fun r : ℤ => (if r = 0 then |γ_t 0| else (0:ℝ)) + 4 * C ^ 2 * φ (r.natAbs)) :=
    h_single.add h_mul
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ h_g
  intro r
  by_cases hr : r = 0
  · simp [hr]
    have hphi0 : 0 ≤ φ 0 := hφ0 0
    have : 0 ≤ 4 * C ^ 2 * φ 0 := by positivity
    linarith
  · simp [hr]
    have h_ne : 0 ≠ r.natAbs := by omega
    by_cases hr_pos : 0 < r
    · have hr_eq : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg (le_of_lt hr_pos)
      have hcov := hcov_bdd 0 r.natAbs h_ne
      rw [h_stat 0 r.natAbs] at hcov
      have h_eq1 : (((0 : ℕ) : ℤ) - (r.natAbs : ℤ)).natAbs = r.natAbs := by
        have : ((0 : ℕ) : ℤ) = 0 := rfl
        rw [this, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
      have h_eq2 : (r.natAbs : ℤ) - ((0 : ℕ) : ℤ) = r := by
        have : ((0 : ℕ) : ℤ) = 0 := rfl
        rw [this, sub_zero, hr_eq]
      rw [h_eq1, h_eq2] at hcov
      exact hcov
    · push Not at hr_pos
      have hr_neg : r < 0 := lt_of_le_of_ne hr_pos hr
      have hr_eq : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos (le_of_lt hr_neg)
      have hcov := hcov_bdd r.natAbs 0 h_ne.symm
      rw [h_stat r.natAbs 0] at hcov
      have h_eq1 : ((r.natAbs : ℤ) - ((0 : ℕ) : ℤ)).natAbs = r.natAbs := by
        have : ((0 : ℕ) : ℤ) = 0 := rfl
        rw [this, sub_zero, Int.natAbs_natCast]
      have h_eq2 : ((0 : ℕ) : ℤ) - (r.natAbs : ℤ) = r := by
        have : ((0 : ℕ) : ℤ) = 0 := rfl
        rw [this, zero_sub, hr_eq, neg_neg]
      rw [h_eq1, h_eq2] at hcov
      exact hcov

/-- Under second-order stationarity and mixing summability, the normalized partial-sum
variance converges to the long-run covariance. -/
theorem cvmMixingVarianceLimit
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (cs : ι → Corner d) (pts : ι → Fin d → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0:ℝ) 1)
    (t : ι → ℝ)
    -- Mixing rate
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
        @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
          ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    -- Second-order stationarity for the t-weighted sum
    (γ_t : ℤ → ℝ)
    (h_stat : ∀ i j : ℕ,
        (∫ ω, (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
            * (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω)) ∂P)
        - (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)
          * (∫ ω, ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y j ω) ∂P)
        = γ_t ((j : ℤ) - (i : ℤ))) :
    Tendsto
      (fun n : ℕ =>
          (1 / (n:ℝ)) *
            ((∫ ω, (∑ i ∈ Finset.range n,
                ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))^2 ∂P)
              - (∫ ω, ∑ i ∈ Finset.range n,
                    ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)^2))
      atTop
      (nhds (∑' r : ℤ, γ_t r)) := by
  set C := ∑ a : ι, |t a|
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hX_bdd : ∀ i ω, |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)| ≤ C := by
    intro i ω
    have h1 : |∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)|
        ≤ ∑ a : ι, |t a * indicatorCentered (cs a) (pts a) (Y i ω)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : (fun a => |t a * indicatorCentered (cs a) (pts a) (Y i ω)|)
        = (fun a => |t a| * |indicatorCentered (cs a) (pts a) (Y i ω)|) := by
      ext a; rw [abs_mul]
    rw [h2] at h1
    have h3 : ∑ a : ι, |t a| * |indicatorCentered (cs a) (pts a) (Y i ω)|
        ≤ ∑ a : ι, |t a| * 1 := by
      apply Finset.sum_le_sum
      intro a _
      gcongr
      exact abs_indicatorCentered_le_one (cs a) (pts a) (hpts a) (Y i ω)
    have h4 : (∑ a : ι, |t a| * 1) = C := by
      simp only [mul_one]; rfl
    rw [h4] at h3
    exact h1.trans h3
  have hX_meas : ∀ i, AEStronglyMeasurable (fun ω => ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)) P := by
    intro i
    have : Measurable (fun ω => ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)) := by
      apply Finset.measurable_sum
      intro a _
      apply Measurable.const_mul
      apply (measurable_indicatorCentered (cs a) (pts a)).comp
      exact hYm i
    exact this.aestronglyMeasurable
  have hX_int : ∀ i, Integrable (fun ω => ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω)) P := by
    intro i
    exact integrable_of_bounded _ (hX_meas i) C (hX_bdd i)
  have hXX_bdd : ∀ i j ω, |(∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
      * (∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω))| ≤ C ^ 2 := by
    intro i j ω
    rw [abs_mul, sq]
    exact mul_le_mul (hX_bdd i ω) (hX_bdd j ω) (abs_nonneg _) hC0
  have hXX_int : ∀ i j, Integrable (fun ω => (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
      * (∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω))) P := by
    intro i j
    have h_meas : AEStronglyMeasurable (fun ω => (∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
        * (∑ b : ι, t b * indicatorCentered (cs b) (pts b) (Y j ω))) P := by
      exact (hX_meas i).mul (hX_meas j)
    exact integrable_of_bounded _ h_meas (C ^ 2) (hXX_bdd i j)
  have hγ_t_summable : Summable (fun r => |γ_t r|) :=
    summable_gamma_t Y hYm cs pts hpts t hφ0 hφsum hmix γ_t h_stat
  have h_eq : ∀ n : ℕ, 0 < n →
      (1 / (n:ℝ)) *
        ((∫ ω, (∑ i ∈ Finset.range n,
            ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))^2 ∂P)
          - (∫ ω, ∑ i ∈ Finset.range n,
                ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω) ∂P)^2)
      = ∑ r ∈ Finset.Icc (-(n-1:ℤ)) ((n-1:ℤ)),
          (1 - (r.natAbs : ℝ) / n) * γ_t r := by
    intro n hn
    exact cov_cesaro_eq_weighted_sum
      (fun i ω => ∑ a : ι, t a * indicatorCentered (cs a) (pts a) (Y i ω))
      γ_t h_stat n hn (fun i _ => hX_int i) (fun i _ j _ => hXX_int i j)
  refine (tendsto_congr' ?_).mpr (cesaro_limit_of_summable γ_t hγ_t_summable)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact h_eq n hn

end SteinGate
