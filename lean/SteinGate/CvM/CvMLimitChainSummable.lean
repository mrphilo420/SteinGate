/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Summability of the Gaussian-chaining thresholds and their tail probabilities

Step 3 (continued) / setup for step 5 of the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7, §7.1): the explicit chaining threshold `cvmLimitChainThreshold d K` and the two facts
a Borel–Cantelli argument needs — the per-level bad-event tail probabilities are summable
(`cvmLimitBadLevel_tail_summable`), and the thresholds themselves are summable
(`cvmLimitChainThreshold_summable`, needed for the Cauchy-sequence step: a sequence whose
consecutive gaps are eventually below `tK` is Cauchy once `∑ tK < ∞`).

`cvmLimitChainThreshold d K := √(2d(K+1)L)/2^K` for the explicit constant `L := 3d·log4 +
log2 + 1` is chosen so that `t_K²·4^K = 2d(K+1)L` grows *linearly* in `K` in the exponent
of `cvmLimitBadLevel_tail`'s Chernoff bound — comfortably faster than the (also linear-in-
the-exponent) growth of `|fixedNet d (4^(K+1))|`'s cardinality, since `L` was chosen with
enough slack (`3d·log4`, three times the minimal coefficient needed) that the resulting
log-inequality holds unconditionally for every `K ≥ 0`, not just eventually.
-/
import Mathlib
import SteinGate.CvM.CvMLimitLevelTail

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The explicit chaining threshold at level `K`, chosen so both `∑ tK` and
`∑ P(cvmLimitBadLevel K (tK K))` converge. -/
noncomputable def cvmLimitChainThreshold (d K : ℕ) : ℝ :=
  Real.sqrt (2 * d * (K + 1) * (3 * d * Real.log 4 + Real.log 2 + 1)) / 2 ^ K

theorem cvmLimitChainThreshold_pos {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    0 < cvmLimitChainThreshold d K := by
  unfold cvmLimitChainThreshold
  apply div_pos _ (by positivity)
  apply Real.sqrt_pos.mpr
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have h4 : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  positivity

/-- **The per-level tail probability is summable.** -/
theorem cvmLimitBadLevel_tail_summable {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∑' K : ℕ, (cvmLimitProcess d) (cvmLimitBadLevel K (cvmLimitChainThreshold d K)) ≠ ⊤ := by
  set L : ℝ := 3 * d * Real.log 4 + Real.log 2 + 1 with hLdef
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hL_pos : 0 < L := by
    have h4 : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hbound : ∀ K : ℕ,
      (cvmLimitProcess d) (cvmLimitBadLevel K (cvmLimitChainThreshold d K))
        ≤ ENNReal.ofReal (2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) := by
    intro K
    have htpos := cvmLimitChainThreshold_pos hd K
    have hbase := cvmLimitBadLevel_tail hd K htpos
    have hpos : (cvmLimitChainThreshold d K) ^ 2 * 4 ^ K / (2 * d) = (K + 1 : ℝ) * L := by
      unfold cvmLimitChainThreshold
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have h2K : ((2:ℝ) ^ K) ^ 2 = 4 ^ K := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h2K, hLdef]
      field_simp
    have htsq : -cvmLimitChainThreshold d K ^ 2 * 4 ^ K / (2 * (d:ℝ)) = -((K + 1 : ℝ) * L) := by
      rw [← hpos]; ring
    rw [htsq] at hbase
    refine hbase.trans ?_
    have hcard : ((fixedNet d (4 ^ (K + 1))).card : ℝ) ≤ 4 ^ (d * (K + 2)) := by
      have h1 : (fixedNet d (4 ^ (K + 1))).card ≤ 2 ^ d * (4 ^ (K + 1) + 1) ^ d :=
        fixedNet_card_le d (4 ^ (K + 1))
      have h2 : (4:ℕ) ^ (K + 1) + 1 ≤ 2 * 4 ^ (K + 1) := by
        have : (1:ℕ) ≤ 4 ^ (K + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      have h3 : (2:ℕ) ^ d * (2 * 4 ^ (K + 1)) ^ d = 4 ^ (d * (K + 2)) := by
        rw [mul_pow, ← pow_mul]
        have h4 : (2:ℕ) ^ d * 2 ^ d = 4 ^ d := by
          rw [← mul_pow]; norm_num
        rw [show d * (K + 2) = d + d * (K + 1) from by ring, pow_add,
          show (4:ℕ) ^ d = 2 ^ d * 2 ^ d from h4.symm]
        ring
      calc ((fixedNet d (4 ^ (K + 1))).card : ℝ)
          ≤ (2 ^ d * (4 ^ (K + 1) + 1) ^ d : ℕ) := by exact_mod_cast h1
        _ ≤ (2 ^ d * (2 * 4 ^ (K + 1)) ^ d : ℕ) := by
            gcongr
        _ = (4 ^ (d * (K + 2)) : ℕ) := by exact_mod_cast h3
        _ = ((4:ℝ) ^ (d * (K + 2))) := by push_cast; ring
    have hkey : (4:ℝ) ^ (d * (K + 2)) * (2 * Real.exp (-((K + 1 : ℝ) * L)))
        ≤ 2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K := by
      have h4n : (4:ℝ) ^ (d * (K + 2)) = Real.exp ((d:ℝ) * (K + 2) * Real.log 4) := by
        rw [show (d:ℝ) * (K + 2) = ((d * (K + 2) : ℕ) : ℝ) from by push_cast; ring,
          ← Real.log_pow, Real.exp_log (by positivity)]
      have hK2 : (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K
          = Real.exp (Real.log (K + 1) + (K : ℝ) * Real.log (1 / 2)) := by
        rw [Real.exp_add, Real.exp_log (by positivity : (0:ℝ) < (K:ℝ) + 1)]
        congr 1
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have hexp_le : (d:ℝ) * (K + 2) * Real.log 4 + -((K + 1 : ℝ) * L)
          ≤ Real.log (K + 1) + (K : ℝ) * Real.log (1 / 2) := by
        rw [hLdef]
        have hlogK1 : 0 ≤ Real.log ((K:ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
        have hlog2 : Real.log (1/2 : ℝ) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        have hlog2nonneg : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
        have h4log : Real.log (4:ℝ) = 2 * Real.log 2 := by
          rw [show (4:ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]; push_cast; ring
        rw [hlog2, h4log]
        have hdK : (0:ℝ) ≤ (d:ℝ) * (K:ℝ) * Real.log 2 :=
          mul_nonneg (mul_nonneg hdR.le (Nat.cast_nonneg K)) hlog2nonneg
        have hdlog2 : (0:ℝ) ≤ (d:ℝ) * Real.log 2 := mul_nonneg hdR.le hlog2nonneg
        nlinarith [hlogK1, hlog2nonneg, hdR, hdK, hdlog2]
      calc (4:ℝ) ^ (d * (K + 2)) * (2 * Real.exp (-((K + 1 : ℝ) * L)))
          = 2 * Real.exp ((d:ℝ) * (K + 2) * Real.log 4 + -((K + 1 : ℝ) * L)) := by
            rw [h4n, Real.exp_add]; ring
        _ ≤ 2 * Real.exp (Real.log (K + 1) + (K : ℝ) * Real.log (1 / 2)) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K := by rw [← hK2]; ring
    calc (↑(fixedNet d (4 ^ (K + 1))).card)
          * ENNReal.ofReal (2 * Real.exp (-((K + 1 : ℝ) * L)))
        ≤ ENNReal.ofReal ((4:ℝ) ^ (d * (K + 2)))
            * ENNReal.ofReal (2 * Real.exp (-((K + 1 : ℝ) * L))) := by
          gcongr
          rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
          simp only [ENNReal.toReal_natCast]
          exact hcard
      _ = ENNReal.ofReal ((4:ℝ) ^ (d * (K + 2)) * (2 * Real.exp (-((K + 1 : ℝ) * L)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) :=
          ENNReal.ofReal_le_ofReal hkey
  have hsum_le : ∑' K : ℕ, (cvmLimitProcess d) (cvmLimitBadLevel K (cvmLimitChainThreshold d K))
      ≤ ∑' K : ℕ, ENNReal.ofReal (2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) :=
    ENNReal.tsum_le_tsum hbound
  have hreal_summable : Summable (fun K : ℕ => 2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) := by
    have h1 : Summable (fun K : ℕ => (K : ℝ) ^ 1 * (1 / 2 : ℝ) ^ K) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2 : ℝ)‖ < 1)
    have h2 : Summable (fun K : ℕ => (1 / 2 : ℝ) ^ K) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum := (h1.add h2).mul_left 2
    apply hsum.congr
    intro K
    simp only [pow_one]
    ring
  have htop_ne : ∑' K : ℕ, ENNReal.ofReal (2 * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) hreal_summable]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htop_ne hsum_le

/-- **The chaining thresholds themselves are summable** — needed for the Cauchy-sequence
argument (a sample whose consecutive-level gaps are eventually below `tK` has a Cauchy,
hence convergent, sequence of level-`K` roundings, once `∑ tK < ∞`). -/
theorem cvmLimitChainThreshold_summable {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun K : ℕ => cvmLimitChainThreshold d K) := by
  set L : ℝ := 3 * d * Real.log 4 + Real.log 2 + 1 with hLdef
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hL_pos : 0 < L := by
    have h4 : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hbound : ∀ K : ℕ,
      cvmLimitChainThreshold d K ≤ Real.sqrt (2 * d * L) * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K := by
    intro K
    unfold cvmLimitChainThreshold
    rw [hLdef.symm]
    have hsplit : 2 * (d:ℝ) * (K + 1) * L = (2 * d * L) * (K + 1) := by ring
    rw [hsplit, Real.sqrt_mul (by positivity)]
    have hKb : Real.sqrt ((K:ℝ) + 1) ≤ (K:ℝ) + 1 := by
      have h1 : (0:ℝ) ≤ (K:ℝ) + 1 := by positivity
      have h2 : (K:ℝ) + 1 ≤ ((K:ℝ) + 1) ^ 2 := by nlinarith
      calc Real.sqrt ((K:ℝ) + 1) ≤ Real.sqrt (((K:ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (K:ℝ) + 1 := Real.sqrt_sq h1
    have hmain : Real.sqrt (2 * d * L) * Real.sqrt ((K:ℝ) + 1)
        ≤ Real.sqrt (2 * d * L) * ((K:ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hKb (Real.sqrt_nonneg _)
    calc Real.sqrt (2 * (d:ℝ) * L) * Real.sqrt ((K:ℝ) + 1) / 2 ^ K
        ≤ Real.sqrt (2 * (d:ℝ) * L) * ((K:ℝ) + 1) / 2 ^ K := by
          gcongr
      _ = Real.sqrt (2 * (d:ℝ) * L) * ((K:ℝ) + 1) * (1 / 2 : ℝ) ^ K := by
          rw [div_eq_mul_inv, ← inv_pow]; ring
  have hcomp : Summable (fun K : ℕ => Real.sqrt (2 * d * L) * (K + 1 : ℝ) * (1 / 2 : ℝ) ^ K) := by
    have h1 : Summable (fun K : ℕ => (K : ℝ) ^ 1 * (1 / 2 : ℝ) ^ K) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2 : ℝ)‖ < 1)
    have h2 : Summable (fun K : ℕ => (1 / 2 : ℝ) ^ K) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have := (h1.add h2).mul_left (Real.sqrt (2 * d * L))
    apply this.congr
    intro K
    simp only [pow_one]
    ring
  exact Summable.of_nonneg_of_le (fun K => (cvmLimitChainThreshold_pos hd K).le) hbound hcomp

/-- **The tail of the chaining-threshold series vanishes** as the starting level `k0 → ∞`:
needed so that Step 8's assembly can choose `k0` large enough to simultaneously satisfy the
`hktail` hypothesis of `cvmLimitHatRel_outerExpectation_h_diff_le` at any target `ρ`. -/
theorem tendsto_cvmLimitChainThreshold_tail_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun k0 : ℕ => ∑' m : ℕ, cvmLimitChainThreshold d (m + k0)) atTop (𝓝 0) := by
  have hsum := cvmLimitChainThreshold_summable hd
  have hnn : Summable (fun k => (cvmLimitChainThreshold d k).toNNReal) := by
    rw [← NNReal.summable_coe]
    apply hsum.congr
    intro k
    exact (Real.coe_toNNReal _ (cvmLimitChainThreshold_pos hd k).le).symm
  have htail := NNReal.tendsto_sum_nat_add (fun k => (cvmLimitChainThreshold d k).toNNReal)
  have hcast : Tendsto (fun k0 : ℕ =>
      ((∑' m : ℕ, (cvmLimitChainThreshold d (m + k0)).toNNReal : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have := NNReal.tendsto_coe.mpr htail
    simpa using this
  have heq : ∀ k0 : ℕ, ((∑' m : ℕ, (cvmLimitChainThreshold d (m + k0)).toNNReal : ℝ≥0) : ℝ)
      = ∑' m : ℕ, cvmLimitChainThreshold d (m + k0) := by
    intro k0
    rw [NNReal.coe_tsum]
    apply tsum_congr
    intro m
    exact Real.coe_toNNReal _ (cvmLimitChainThreshold_pos hd (m + k0)).le
  simpa [heq] using hcast

end SteinGate
