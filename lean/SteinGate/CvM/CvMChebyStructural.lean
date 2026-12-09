/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Structural facts for `cvmRatPairSup_tail_master`'s hypotheses

The remaining pieces flagged in `OPEN_OBLIGATIONS.md`'s Obligation #11 final-assembly plan:
`tkClosed`'s strict positivity (`htk`), and the two "Chebyshev-threshold" facts `hchebyC`/
`hchebyL` `cvmRatPairSup_tail_master` needs. `hchebyL` (`tkClosed_cheby`) turns out to hold
*unconditionally* — the inner `log(2·cardBound)+2log(k+1)` term is always `≥ log 2 > 1/8`,
independent of `k`, `d`, `n`, `η`. `hchebyC` (`tC_cheby`) does *not* — it needs `k₀` large enough
relative to `η` (the analogous inner-log-argument bound can be made arbitrarily negative for
`k₀` too small relative to `η`, discovered while trying to prove it unconditionally as originally
assumed) — `tC_cheby_bound_eventually` supplies this as a fourth "`k₀` large enough" condition,
to be folded into the final `k₀`-choice alongside `CvMK0ChoiceFull.lean`'s three.
-/
import Mathlib
import SteinGate.CvM.CvMTcTendstoZero

namespace SteinGate

open Real

/-- **`tkClosed` is strictly positive** (not just nonnegative), for `d ≥ 1`. -/
theorem tkClosed_pos {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : 0 < tkClosed d k := by
  unfold tkClosed
  have hcardpos : (1:ℕ) ≤ 2 ^ d * (4 ^ (k + 1) + 1) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlog2 : (0:ℝ) < Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : (1:ℝ) ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcardpos
    linarith
  have hlog2k : (0:ℝ) ≤ 2 * Real.log ((k:ℝ) + 1) := by
    have : (0:ℝ) ≤ Real.log ((k:ℝ) + 1) := by
      apply Real.log_nonneg
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    linarith
  have hinner_pos : (0:ℝ) < Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1) := by
    linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdiv_pos : (0:ℝ) < (d:ℝ) / 4 ^ k := by positivity
  apply mul_pos
  apply mul_pos (by norm_num : (0:ℝ) < 8)
  exact Real.sqrt_pos.mpr hdiv_pos
  exact Real.sqrt_pos.mpr hinner_pos

/-- **`hchebyL` for `tkClosed`**: `d/4^k ≤ (tkClosed d k / 2)²/2`, unconditionally. -/
theorem tkClosed_cheby {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (d:ℝ) / 4 ^ k ≤ (tkClosed d k / 2) ^ 2 / 2 := by
  unfold tkClosed
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdiv_pos : (0:ℝ) < (d:ℝ) / 4 ^ k := by positivity
  have hcardpos : (1:ℕ) ≤ 2 ^ d * (4 ^ (k + 1) + 1) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlog2 : (0:ℝ) < Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : (1:ℝ) ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcardpos
    linarith
  have hlog2gt : (0.6:ℝ) < Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) := by
    calc (0.6:ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
      _ ≤ Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) := by
          apply Real.log_le_log (by norm_num)
          have : (1:ℝ) ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcardpos
          nlinarith
  have hlog2k : (0:ℝ) ≤ 2 * Real.log ((k:ℝ) + 1) := by
    have : (0:ℝ) ≤ Real.log ((k:ℝ) + 1) := by
      apply Real.log_nonneg
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    linarith
  have hinner_ge : (1/8:ℝ) ≤ Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1) := by
    linarith
  have hsq : (8 * Real.sqrt ((d:ℝ) / 4 ^ k)
      * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1))) ^ 2
      = 64 * ((d:ℝ) / 4 ^ k)
        * (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1)) := by
    have hs1 : Real.sqrt ((d:ℝ) / 4 ^ k) ^ 2 = (d:ℝ) / 4 ^ k := Real.sq_sqrt hdiv_pos.le
    have hs2 : Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1)) ^ 2
        = Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1) := by
      apply Real.sq_sqrt; linarith
    rw [mul_pow, mul_pow, hs1, hs2]
    ring
  rw [show (8 * Real.sqrt ((d:ℝ) / 4 ^ k)
      * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1)) / 2) ^ 2
      = (8 * Real.sqrt ((d:ℝ) / 4 ^ k)
      * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1))) ^ 2 / 4
      from by ring]
  rw [hsq]
  nlinarith [hinner_ge, hdiv_pos]

/-- **`hchebyC` for the `tC` formula**, given the inner log-argument is large enough
(`log(2·cardBound(4^{k₀})²) + log(24·cardBound(4^{k₀})²/η) ≥ 1/8`) — this extra hypothesis is
*not* unconditionally true (it fails if `k₀` is too small relative to `η`), so it needs its own
"`k₀` large enough" condition (`tC_cheby_bound_eventually`), folded into the final `k₀`-choice. -/
theorem tC_cheby {d k₀ : ℕ} {η : ℝ}
    (hbig : (1/8:ℝ) ≤ Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) :
    (Real.sqrt ((d:ℝ) / 4 ^ k₀) + 2 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) ^ 2
      ≤ ((8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) *
          Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
            + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))) / 2) ^ 2 / 2 := by
  set δ' : ℝ := Real.sqrt ((d:ℝ) / 4 ^ k₀) with hδ'def
  set L : ℝ := Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η) with hLdef
  have hδ'nn : (0:ℝ) ≤ δ' := Real.sqrt_nonneg _
  have hLnn : (0:ℝ) ≤ L := by linarith [hbig]
  have hsqrtL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLnn
  have heq3 : δ' + 2 * δ' = 3 * δ' := by ring
  rw [heq3]
  have hexpand : (8 * (3 * δ') * Real.sqrt L / 2) ^ 2
      = 144 * δ'^2 * L := by
    rw [show (8 * (3 * δ') * Real.sqrt L / 2 : ℝ) = 12 * δ' * Real.sqrt L from by ring]
    rw [mul_pow, mul_pow, hsqrtL]
    ring
  rw [hexpand]
  nlinarith [hbig, sq_nonneg δ']

/-- **The `k₀`-large-enough condition `hchebyC` needs**: `log(2·cardBound(4^{k₀})²) +
log(24·cardBound(4^{k₀})²/η) ≥ 1/8` holds eventually in `k₀`, since `cardBound(4^{k₀}) → ∞`. -/
theorem tC_cheby_bound_eventually {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k₀ : ℕ in Filter.atTop,
      (1/8:ℝ) ≤ Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
        + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η) := by
  have h1 : Filter.Tendsto (fun k₀ : ℕ => (2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℕ → ℝ) Filter.atTop Filter.atTop := by
    have hb : Filter.Tendsto (fun k₀ : ℕ => (4:ℝ)^k₀) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hb2 : Filter.Tendsto (fun k₀ : ℕ => (4:ℝ)^k₀ + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 hb
    have hb3 : Filter.Tendsto (fun k₀ : ℕ => ((4:ℝ)^k₀+1)^d) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : d ≠ 0)).comp hb2
    have hb4 : Filter.Tendsto (fun k₀ : ℕ => (2:ℝ)^d * ((4:ℝ)^k₀+1)^d) Filter.atTop Filter.atTop :=
      hb3.const_mul_atTop (by positivity)
    have heq : ∀ k₀ : ℕ, ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) = (2:ℝ)^d * ((4:ℝ)^k₀+1)^d := by
      intro k₀; push_cast; ring
    simpa only [heq] using hb4
  have h2 : Filter.Tendsto (fun k₀ : ℕ => Real.log (48 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^4 / η))
      Filter.atTop Filter.atTop := by
    have hp4 : Filter.Tendsto (fun k₀ : ℕ => (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^4)
        Filter.atTop Filter.atTop := (Filter.tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp h1
    have hm : Filter.Tendsto (fun k₀ : ℕ => 48 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^4 / η)
        Filter.atTop Filter.atTop := (hp4.const_mul_atTop (by norm_num)).atTop_div_const hη
    exact Real.tendsto_log_atTop.comp hm
  have hev := h2.eventually_ge_atTop (1/8:ℝ)
  filter_upwards [hev] with k₀ hk₀
  have heq2 : Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)
      = Real.log (48 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^4 / η) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [heq2]
  exact hk₀

/-- **`lamC ≥ 0` eventually in `k₀`**: `coarse_subgaussian_piece_le`'s `hlamC` hypothesis needs
this, and `24·cardBound(4^{k₀})²/η → ∞` as `k₀ → ∞` gives it for `k₀` large enough — a genuine
extra condition, since `hkcheby`/`tC_cheby_bound_eventually`'s bound on the *sum* `log(2·
cardBound²)+lamC` does not by itself pin down the sign of `lamC`. -/
theorem lamC_nonneg_eventually {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k₀ : ℕ in Filter.atTop,
      (0:ℝ) ≤ Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η) := by
  have h1 : Filter.Tendsto (fun k₀ : ℕ => (2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℕ → ℝ) Filter.atTop Filter.atTop := by
    have hb : Filter.Tendsto (fun k₀ : ℕ => (4:ℝ)^k₀) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hb2 : Filter.Tendsto (fun k₀ : ℕ => (4:ℝ)^k₀ + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 hb
    have hb3 : Filter.Tendsto (fun k₀ : ℕ => ((4:ℝ)^k₀+1)^d) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : d ≠ 0)).comp hb2
    have hb4 : Filter.Tendsto (fun k₀ : ℕ => (2:ℝ)^d * ((4:ℝ)^k₀+1)^d) Filter.atTop Filter.atTop :=
      hb3.const_mul_atTop (by positivity)
    have heq : ∀ k₀ : ℕ, ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) = (2:ℝ)^d * ((4:ℝ)^k₀+1)^d := by
      intro k₀; push_cast; ring
    simpa only [heq] using hb4
  have h2 : Filter.Tendsto (fun k₀ : ℕ => 24 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^2 / η)
      Filter.atTop Filter.atTop := by
    have hp2 : Filter.Tendsto (fun k₀ : ℕ => (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^2)
        Filter.atTop Filter.atTop := (Filter.tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h1
    exact (hp2.const_mul_atTop (by norm_num)).atTop_div_const hη
  have hev := h2.eventually_ge_atTop (1:ℝ)
  filter_upwards [hev] with k₀ hk₀
  exact Real.log_nonneg hk₀

end SteinGate
