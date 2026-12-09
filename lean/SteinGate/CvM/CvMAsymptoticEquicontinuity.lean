/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Asymptotic equicontinuity of `cvmRatPairSup` (Step H)

Step H of the Obligation #11 steps 2–3 assembly (design doc
`2026-07-21-obligation11-steps23-fixed-net-design.md`, §8): instantiate the free
thresholds of `CvMTightnessAssembly.lean::cvmRatPairSup_tail_master` (Step G2) and
take the `δ → 0`, `n → ∞` limits to obtain the **asymptotic equicontinuity in
probability** of the countable rational-pair oscillation sup `cvmRatPairSup l0 δ`,
then transport it to the continuum oscillation modulus `cvmOscillationModulus` via
`CvMOscillationModulus.lean::cvmOscillationModulus_eq_cvmRatPairSup`.

This is the analytic content of tightness-in-`ℓ∞(I_d)` (van der Vaart & Wellner 1996,
condition 2.1.8 / Theorem 1.5.4): together with the already-proven finite-dimensional
convergence (Parts J–L of the CvM cluster) and the totally-bounded index set
(`CvMIndexDyadicNets.lean`), it characterizes weak convergence of the empirical
process in `ℓ∞(I_d)` — the Obligation-#11 endgame. The `ℓ∞`-space packaging
(Prokhorov / Arzelà–Ascoli) is a separate, later step; this file is the analytic
content.

## Threshold instantiation (the three-regime budget of §8)

The master bound `cvmRatPairSup_tail_master` is parametric in `(tR, tC, tk, ℓ, lam)`
with hypothesis-side inequalities. The instantiation that makes every tail vanish:

- **Coarse level `k₀(δ)` and link thresholds `tk k`** (n-independent): set
  `tk k := 8·√(d/4^k)·√(log(2·|H_{4^{k+1}}|) + 2·log(k+1))` so the per-link
  sub-Gaussian piece is `2·exp(−(tk k)²/(64·(d/4^k))) ≤ 1/(k+1)²`, and
  `Σ_{k ≥ k₀} tk k → 0` as `k₀ → ∞` (geometric `√(d/4^k)` × `√(log|H| + 2log k)`,
  summable). The coarse threshold `tC := 8·δ'·√(log(2·|H_{4^{k₀}}|²) + λC)` (with
  `λC` a fixed slack) makes the coarse sub-Gaussian piece `≤ 4·e^{−λC}`.
- **Residual level `K(n)` and count threshold `ℓ(n)`**: set `4^{K(n)} ~ n/(C·log n)`
  for a large constant `C`, and `lam := log n + log(3d/η)`; then the residual
  Chernoff tail `d·(4^K+1)·e^{−lam} → 0`, and `tR := d·(ℓ−1)/√n + √n·d/4^K → 0`
  with `ℓ ~ 3·C·log n + log n`.
- **Link Chernoff pieces** `|H_{4^{k+1}}|·e^{−n·(d/4^k)/32}`: at the finest level
  `k = K−1`, `n·(d/4^{K−1})/32 ~ n·d·4/(32·n/(C log n)) = d·C·log n/8 ≫ log|H|`
  for `C` large, so the sum `→ 0`.

The total budget `2·tR + 2·Σ_{k₀≤k<K} tk + tC` is `< t` for `k₀` chosen from `t`
(the n-independent part `2·Σ tk + tC < t/2` for `k₀` large) and `n` chosen from
`η` (the n-dependent tails each `< η/3` and `2·tR < t/2`).

## Honest rate and scope statement

The output is the standard "asymptotically uniformly `δ`-equicontinuous in
probability" condition — a `δ → 0`, `n → ∞` limit with **no** `|F|^{-1/54}`,
`|F|^{-1/72}`, or any other `|F|`-power rate. This is a different scale of result
from the lattice local-CLT chain (paper #4); no rate-contrast framing is implied.
The `ℓ∞(I_d)`-valued weak-convergence packaging (Prokhorov + Arzelà–Ascoli) is
out of scope for this file and recorded as a separate obligation.

Roadmap:
- ✔ `cvmRatPairSup_asymptoticEquicontinuity` — the master εδ statement on
  `cvmRatPairSup` (the countable rational-pair sup).
- ✔ `cvmOscillationModulus_asymptoticEquicontinuity` — the same statement
  transported to the continuum modulus via `cvmOscillationModulus_eq_cvmRatPairSup`.
-/
import Mathlib
import SteinGate.CvM.CvMTightnessAssembly
import SteinGate.CvM.CvMBernsteinTails
import SteinGate.CvM.CvMOscillationModulus
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMK0ChoiceSix
import SteinGate.CvM.CvMResidualTendstoZero
import SteinGate.CvM.CvMMiddleLinkVanishes
import SteinGate.CvM.CvMExpNegRateTendstoZero

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Classical Topology

set_option maxHeartbeats 4000000

/-! ## Auxiliary real-analysis facts for the threshold choices -/

/-- **The per-link sub-Gaussian piece is `≤ 1/(|H_{4^{k+1}}|·(k+1)²)`** for the chosen `tk k` —
the *cardinality-canceling* form, sharper than the lossy `≤ 1/(k+1)²` bound, needed so that
`Σ_k |H_{4^{k+1}}| · [this bound]` telescopes down to the summable `Σ_k 1/(k+1)²` instead of
diverging (the master bound's per-level failure term is *weighted* by `|H_{4^{k+1}}|`, which
grows exponentially in `k`, so the lossy bound alone is not enough to keep the level-sum
controlled as `K → ∞`).
With `tk k := 8·√(d/4^k)·√(log(2·|H_{4^{k+1}}|) + 2·log(k+1))`, the exponent
`(tk k)²/(64·(d/4^k)) = log(2·|H_{4^{k+1}}|) + 2·log(k+1))`, so
`2·exp(−(tk k)²/(64·(d/4^k))) = 2·exp(−log(2|H|))·exp(−2log(k+1)) = (1/|H|)·(1/(k+1)²)`. -/
private theorem link_subgaussian_piece_le {d k : ℕ} (hd : 1 ≤ d) :
    2 * Real.exp (-((8 * Real.sqrt ((d : ℝ) / 4 ^ k)
        * Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
          + 2 * Real.log (k + 1))) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))
      ≤ 1 / (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) * ((k:ℝ) + 1) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hk : (0 : ℝ) < 4 ^ k := by positivity
  have hρ : (0 : ℝ) < (d : ℝ) / 4 ^ k := by positivity
  have hρsq : (0 : ℝ) < 64 * ((d : ℝ) / 4 ^ k) := by positivity
  -- The exponent simplifies to `-(log(...) + 2 log(k+1))`.
  have htk_sq : (8 * Real.sqrt ((d : ℝ) / 4 ^ k)
      * Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        + 2 * Real.log (k + 1))) ^ 2
      = 64 * ((d : ℝ) / 4 ^ k)
        * (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) + 2 * Real.log (k + 1)) := by
    have hs1 : Real.sqrt ((d:ℝ) / 4 ^ k) ^ 2 = (d:ℝ) / 4 ^ k := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        + 2 * Real.log (k + 1)) ^ 2
        = Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) + 2 * Real.log (k + 1) := by
      apply Real.sq_sqrt
      have hlog1 : 0 ≤ Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by
        apply Real.log_nonneg
        have hpos : 0 < 2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d) := by positivity
        exact_mod_cast (hpos : (1:ℕ) ≤ 2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d))
      have hlog2 : 0 ≤ 2 * Real.log ((k:ℝ) + 1) := by
        have hnn : (0:ℝ) ≤ Real.log ((k:ℝ) + 1) := by
          apply Real.log_nonneg
          have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          linarith
        linarith
      linarith
    rw [mul_pow, mul_pow, hs1, hs2]
    ring
  rw [htk_sq]
  have hdiv : 64 * ((d : ℝ) / 4 ^ k) * (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
      + 2 * Real.log (k + 1)) / (64 * ((d : ℝ) / 4 ^ k))
    = Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) + 2 * Real.log (k + 1) := by
    field_simp
  rw [hdiv]
  have hApos : (0 : ℝ) < 2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) := by positivity
  have hBpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlogpow : 2 * Real.log ((k : ℝ) + 1) = Real.log (((k : ℝ) + 1) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlogpow, ← Real.log_mul (ne_of_gt hApos) (ne_of_gt (by positivity : (0:ℝ) < ((k:ℝ)+1)^2))]
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((k:ℝ)+1)]

/-- **The coarse sub-Gaussian piece is `≤ e^{−lamC}`** for the chosen `tC`.
With `tC := 8·δ'·√(log(2·|H_{4^{k₀}}|²) + lamC)`, the exponent
`tC²/(64·δ'²) = log(2·|H_{4^{k₀}}|²) + lamC`, so
`2·exp(−tC²/(64·δ'²)) = 2·(2·|H_{4^{k₀}}|²)^{-1}·e^{−lamC} ≤ e^{−lamC}`. -/
private theorem coarse_subgaussian_piece_le {d k₀ : ℕ} (hd : 1 ≤ d) {δ' : ℝ} (hδ' : 0 < δ')
    {lamC : ℝ} (hlamC : 0 ≤ lamC) :
    2 * Real.exp (-((8 * δ' * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
        + lamC)) ^ 2 / (64 * δ' ^ 2)))
      ≤ Real.exp (-lamC) := by
  have hδ'sq : (0 : ℝ) < 64 * δ' ^ 2 := by positivity
  have hcardpos : (0:ℝ) < ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) := by positivity
  have htc_sq : (8 * δ' * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + lamC)) ^ 2
      = 64 * δ' ^ 2 * (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) + lamC) := by
    have hs1 : Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) + lamC) ^ 2
        = Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) + lamC := by
      apply Real.sq_sqrt
      have hlog1 : 0 ≤ Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) := by
        apply Real.log_nonneg
        have h1 : (1:ℕ) ≤ 2 ^ d * (4 ^ k₀ + 1) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h1' : (1:ℝ) ≤ ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
        nlinarith [h1']
      linarith
    rw [mul_pow, mul_pow, hs1]
    ring
  rw [htc_sq]
  have hdiv : 64 * δ' ^ 2 * (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) + lamC)
      / (64 * δ' ^ 2) = Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) + lamC := by
    field_simp
  rw [hdiv]
  have hApos : (0 : ℝ) < 2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 := by positivity
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hApos, Real.exp_neg]
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (Real.exp_pos lamC)]
  have hA_ge : (2:ℝ) ≤ 2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 := by
    have h1 : (1:ℕ) ≤ 2 ^ d * (4 ^ k₀ + 1) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1' : (1:ℝ) ≤ ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    nlinarith [Real.exp_pos lamC]
  nlinarith [hA_ge, Real.exp_pos lamC]

/-! ## The master εδ statement on `cvmRatPairSup` -/

/-- **Asymptotic equicontinuity in probability of `cvmRatPairSup`**: for every
`t > 0` and `η > 0`, there exist `δ > 0` and `N` such that for all `n ≥ N`,
`P_ω(t < cvmRatPairSup l0 δ ω) ≤ η`.

This is the standard "asymptotically uniformly `δ`-equicontinuous in probability"
condition (van der Vaart & Wellner 1996, condition 2.1.8). The proof instantiates
the free thresholds of `cvmRatPairSup_tail_master` (Step G2) per the three-regime
budget of the design doc §8: n-independent link/coarse thresholds chosen so the
n-independent budget `2·Σ tk + tC < t/2` for `k₀` large (with `δ = √(d/4^k₀)`),
and n-dependent residual/Chernoff parameters chosen so each n-dependent tail
`< η/3` and `2·tR < t/2` for `n` large. -/
theorem cvmRatPairSup_asymptoticEquicontinuity {d : ℕ} (hd : 1 ≤ d) (l0 : CvMIndex d)
    (t : ℝ) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (cvmSampleMeasure d n) {ω | t < cvmRatPairSup l0 δ hδ.le ω} ≤ ENNReal.ofReal η := by
  obtain ⟨k₀, hkbudget, hkC, hksub, hkcheby, hklamC⟩ := exists_k0_for_stepH_six hd ht hη
  set δ : ℝ := Real.sqrt ((d:ℝ) / 4 ^ k₀) with hδdef
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hδpos : (0:ℝ) < δ := Real.sqrt_pos.mpr (by positivity)
  set tC : ℝ := 8 * (3 * δ) * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) with hTCdef
  have htCpos : (0:ℝ) < tC := by
    rw [hTCdef]
    have h1 : (0:ℝ) < 8 * (3 * δ) := by positivity
    have h2 : (0:ℝ) < Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
      + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η) := by linarith [hkcheby]
    exact mul_pos h1 (Real.sqrt_pos.mpr h2)
  have hchebyC2 : (δ + 2 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) ^ 2 ≤ (tC / 2) ^ 2 / 2 := by
    rw [hTCdef]
    have := tC_cheby (d := d) (k₀ := k₀) (η := η) hkcheby
    rw [← hδdef] at this
    convert this using 2
  -- n-dependent thresholds, "eventually" facts
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hev_Kge : ∀ᶠ n : ℕ in atTop, k₀ ≤ Kn n := Kn_tendsto_atTop.eventually_ge_atTop k₀
  have hev_lam : ∀ᶠ n : ℕ in atTop, 0 ≤ lamRes d η n := lamRes_nonneg_eventually hd hη
  have hev_mid : ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.Ico k₀ (Kn n), ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)) < η / 6 :=
    (middleLink_sum_tendsto_zero hd k₀).eventually_lt_const (by linarith)
  have hev_coarse : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n:ℝ) * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32) < η / (12 * ((4 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^2))) := by
    have hbase : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ) * ((δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32)))
        atTop (𝓝 0) := exp_neg_rate_mul_n_tendsto_zero (c := (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32) (by positivity)
    have heq : (fun n : ℕ => Real.exp (-(n:ℝ) * ((δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32)))
        = (fun n : ℕ => Real.exp (-(n:ℝ) * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32)) := by
      funext n; congr 1; ring
    rw [heq] at hbase
    exact hbase.eventually_lt_const (by positivity)
  have hev_tR : ∀ᶠ n : ℕ in atTop,
      (d:ℝ) * (((ellRes d η n - 1 : ℕ)):ℝ) / Real.sqrt n + Real.sqrt n * ((d:ℝ) / (4:ℝ)^(Kn n)) < t / 4 :=
    (tRes_tendsto_zero hd hη).eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((((hev_n1.and hev_Kge).and hev_lam).and hev_mid).and hev_coarse).and hev_tR)
  refine ⟨δ, hδpos, N, fun n hn => ?_⟩
  obtain ⟨⟨⟨⟨⟨hn1, hKge⟩, hlamnn⟩, hmidlt⟩, hcoarselt⟩, htRlt⟩ := hN n hn
  set K : ℕ := Kn n with hKdef
  set tk : ℕ → ℝ := tkClosed d with htkdef
  set ℓ : ℕ := ellRes d η n with hℓdef
  set lam : ℝ := lamRes d η n with hlamdef
  set tR : ℝ := (d:ℝ) * (((ℓ - 1 : ℕ)):ℝ) / Real.sqrt n + Real.sqrt n * ((d:ℝ) / (4:ℝ)^K) with htRdef2
  have htRnn : 0 ≤ tR := by rw [htRdef2]; positivity
  have hbudget_lt : 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC < t := by
    have h1 : ∑ k ∈ Finset.Ico k₀ K, tk k < t / 8 := hkbudget K hKge
    have h2 : tR < t / 4 := htRlt
    linarith [hkC]
  have hmaster := cvmRatPairSup_tail_master (d := d) (n := n) (by omega) hn1 l0 hδpos k₀ K hKge
    tR tC tk htRnn htCpos (fun k => tkClosed_pos hd k) hchebyC2
    (fun k _ => tkClosed_cheby hd k)
    (ℓ := ℓ) (lam := lam) hlamnn
    (by rw [hℓdef, hlamdef, hKdef]; exact (ellRes_spec d η n).1)
    (by rw [hℓdef]; exact (ellRes_spec d η n).2)
    (le_of_eq htRdef2.symm)
  have hincl : {ω : Fin n → (Fin d → ℝ) | t < cvmRatPairSup l0 δ hδpos.le ω}
      ⊆ {ω : Fin n → (Fin d → ℝ) | 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC < cvmRatPairSup l0 δ hδpos.le ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [hbudget_lt]
  calc (cvmSampleMeasure d n) {ω | t < cvmRatPairSup l0 δ hδpos.le ω}
      ≤ (cvmSampleMeasure d n)
          {ω | 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC < cvmRatPairSup l0 δ hδpos.le ω} :=
        measure_mono hincl
    _ ≤ _ := hmaster
    _ ≤ ENNReal.ofReal η := by
      -- Term 1: residual, exact identity = ENNReal.ofReal (η/6)
      have hcardK_pos : (0:ℝ) < ((d * (4 ^ K + 1) : ℕ):ℝ) := by positivity
      have hexp_log_id : ∀ (A B : ℝ), 0 < A → 0 < B →
          A * Real.exp (-(Real.log (A * 6 / B))) = B / 6 := by
        intro A B hA hB
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
      have hlam_eq : lam = Real.log (((d * (4 ^ K + 1) : ℕ):ℝ) * 6 / η) := by
        rw [hlamdef]
        show lamRes d η n = _
        rw [hKdef] at *
        simp only [lamRes]
        push_cast
        ring_nf
      have hterm1 : ((d * (4 ^ K + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam))
          = ENNReal.ofReal (η / 6) := by
        rw [show ((d * (4 ^ K + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((d * (4 ^ K + 1) : ℕ)):ℝ) from
          (ENNReal.ofReal_natCast _).symm]
        rw [← ENNReal.ofReal_mul hcardK_pos.le]
        congr 1
        rw [hlam_eq]
        exact hexp_log_id _ η hcardK_pos hη
      -- Term 2: mid-link, split Chernoff + sub-Gaussian
      have hterm2_chernoff : ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
          * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)) < η / 6 := hmidlt
      have hterm2_subgauss : ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
          * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))) < η / 24 := by
        calc ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
              * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))
            ≤ ∑ k ∈ Finset.Ico k₀ K, 4 / ((k:ℝ)+1)^2 := by
              apply Finset.sum_le_sum
              intro k _
              have hle := link_subgaussian_piece_le (d := d) (k := k) hd
              have hcardpos : (0:ℝ) < ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by positivity
              have hmul := mul_le_mul_of_nonneg_left hle hcardpos.le
              have htk_eq : tk k = 8 * Real.sqrt ((d : ℝ) / 4 ^ k)
                  * Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                    + 2 * Real.log (k + 1)) := by
                rw [htkdef]; rfl
              rw [htk_eq]
              calc ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                    * (4 * (2 * Real.exp (-(8 * Real.sqrt ((d : ℝ) / 4 ^ k)
                        * Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                          + 2 * Real.log (k + 1))) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))
                  = ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                    * (2 * Real.exp (-((8 * Real.sqrt ((d : ℝ) / 4 ^ k)
                        * Real.sqrt (Real.log (2 * (2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                          + 2 * Real.log (k + 1))) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))) * 4 := by
                    rw [neg_div]; ring
                _ ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                    * (1 / (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) * ((k:ℝ) + 1) ^ 2)) * 4 := by
                    apply mul_le_mul_of_nonneg_right _ (by norm_num)
                    exact hmul
                _ = 4 / ((k:ℝ)+1)^2 := by
                    field_simp
          _ < η / 24 := hksub K hKge
      -- Term 3: coarse, split Chernoff + sub-Gaussian
      have hδ'eq : δ + 2 * Real.sqrt ((d:ℝ) / 4 ^ k₀) = 3 * δ := by rw [hδdef]; ring
      have hcardk0_pos : (0:ℝ) < ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) := by positivity
      have hterm3_chernoff : ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
          * (4 * Real.exp (-(n:ℝ) * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32)) < η / 12 := by
        have h1 := hcoarselt
        have h2 : ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
            * (4 * Real.exp (-(n:ℝ) * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32))
            < ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
              * (4 * (η / (12 * ((4 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^2))))) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          apply mul_lt_mul_of_pos_left h1 (by norm_num)
        calc ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
              * (4 * Real.exp (-(n:ℝ) * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀))^2 / 32))
            < ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
              * (4 * (η / (12 * ((4 * (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ))^2))))) := h2
          _ = η / 12 := by field_simp
      have hterm3_subgauss : ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
          * (4 * (2 * Real.exp (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d:ℝ)/4^k₀)) ^ 2)))) ≤ η / 6 := by
        rw [hδ'eq]
        have hle := coarse_subgaussian_piece_le (d := d) (k₀ := k₀) hd
          (δ' := 3 * δ) (by positivity)
          (lamC := Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) hklamC
        have htC_eq : tC = 8 * (3 * δ) * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
            + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)) := hTCdef
        rw [← htC_eq] at hle
        have hexp_eq : Real.exp (-Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))
            = η / (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
        rw [hexp_eq] at hle
        calc ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
              * (4 * (2 * Real.exp (-tC ^ 2 / (64 * (3*δ) ^ 2))))
            ≤ ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
              * (4 * (η / (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2))) := by
              gcongr
              rw [neg_div]
              exact hle
          _ = η / 6 := by field_simp; ring
      -- Combine everything: convert Term2 and Term3 into ENNReal.ofReal of real sums
      have hterm2_eq : ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
              + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))
          = ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
            + ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
        have hstep1 : ∀ k, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
              * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
                + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))
            = ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
              + ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
          intro k
          rw [mul_add]
          rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num]
          rw [show (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞))
              = ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) from
            (ENNReal.ofReal_natCast _).symm]
          rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
            ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
          rw [mul_add]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        calc ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
              * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
                + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))
            = ∑ k ∈ Finset.Ico k₀ K, (ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
                + ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))) :=
              Finset.sum_congr rfl (fun k _ => hstep1 k)
          _ = (∑ k ∈ Finset.Ico k₀ K, ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))))
              + (∑ k ∈ Finset.Ico k₀ K, ENNReal.ofReal (((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))) :=
              Finset.sum_add_distrib
          _ = ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
              + ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
                ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
      have hterm3_eq : ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞) ^ 2
            * (4 * (ENNReal.ofReal
                (Real.exp (-(n : ℝ) * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp
                (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2)))))
          = ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                * (4 * Real.exp (-(n : ℝ) * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 / 32)))
            + ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                * (4 * (2 * Real.exp (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2))))) := by
        rw [mul_add]
        rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num]
        rw [show (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞))
            = ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)) from
          (ENNReal.ofReal_natCast _).symm]
        rw [← ENNReal.ofReal_pow (by positivity)]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
        rw [mul_add]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [hterm1, hterm2_eq, hterm3_eq]
      have hb1 : ENNReal.ofReal (η/6) ≤ ENNReal.ofReal (η/6) := le_refl _
      have hb2 : ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
          ≤ ENNReal.ofReal (η/6) := ENNReal.ofReal_le_ofReal hterm2_chernoff.le
      have hb3 : ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))))
          ≤ ENNReal.ofReal (η/24) := ENNReal.ofReal_le_ofReal hterm2_subgauss.le
      have hb4 : ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                * (4 * Real.exp (-(n : ℝ) * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 / 32)))
          ≤ ENNReal.ofReal (η/12) := ENNReal.ofReal_le_ofReal hterm3_chernoff.le
      have hb5 : ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                * (4 * (2 * Real.exp (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2)))))
          ≤ ENNReal.ofReal (η/6) := ENNReal.ofReal_le_ofReal hterm3_subgauss
      calc ENNReal.ofReal (η / 6)
            + (ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32)))
              + ENNReal.ofReal (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
                  * (4 * (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))))
            + (ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                  * (4 * Real.exp (-(n : ℝ) * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 / 32)))
              + ENNReal.ofReal (((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)^2
                  * (4 * (2 * Real.exp (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2))))))
          ≤ ENNReal.ofReal (η/6) + (ENNReal.ofReal (η/6) + ENNReal.ofReal (η/24))
            + (ENNReal.ofReal (η/12) + ENNReal.ofReal (η/6)) := by
            gcongr
        _ = ENNReal.ofReal (η/6 + (η/6 + η/24) + (η/12 + η/6)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal η := by
            apply ENNReal.ofReal_le_ofReal
            linarith

/-! ## Transport to the continuum oscillation modulus -/

/-- **Asymptotic equicontinuity in probability of the continuum oscillation modulus**:
for every `t > 0` and `η > 0`, there exist `δ > 0` and `N` such that for all `n ≥ N`,
`P_ω(t < cvmOscillationModulus l0 δ ω) ≤ η`.

Transported from `cvmRatPairSup_asymptoticEquicontinuity` via the exact equality
`cvmOscillationModulus_eq_cvmRatPairSup` (which holds `cvmSampleMeasure`-a.e. via
`cvmSampleMeasure_ae_mem_cube`). -/
theorem cvmOscillationModulus_asymptoticEquicontinuity {d : ℕ} (hd : 1 ≤ d)
    (l0 : CvMIndex d) (t : ℝ) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (cvmSampleMeasure d n) {ω | t < cvmOscillationModulus l0 δ hδ.le ω}
        ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    cvmRatPairSup_asymptoticEquicontinuity hd l0 t ht η hη
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn
  have hbound := hN n hn
  -- On the a.e. cube-valued set, the two moduli are equal; transport the bound.
  apply le_trans ?_ hbound
  apply measure_mono_ae
  filter_upwards [cvmSampleMeasure_ae_mem_cube (d := d) (n := n)] with ω hω hω'
  have hω'' : t < cvmOscillationModulus l0 δ hδ.le ω := hω'
  rw [cvmOscillationModulus_eq_cvmRatPairSup l0 δ hδ.le ω hω] at hω''
  exact hω''

end SteinGate