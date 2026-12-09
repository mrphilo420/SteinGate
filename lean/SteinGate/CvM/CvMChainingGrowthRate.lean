/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The explicit growth rate of `netCard(k)`, and its consequence for `log netCard(k)`

`Chaining.netCard_le` / `cvmExplicitDyadicNets_card_le` bound `card (dn.nets k) ≤ 2^d ·
(cvmDyadicNetSize D k d + 1)^d`, but `cvmDyadicNetSize D k d = ⌈d / dyadicScale(D,k)²⌉₊ + 1`
is stated in terms of a ceiling of a quotient — not yet in the "`log(card) ≤ A + B·k`"
(linear-in-`k`) shape Obligation #11's `K(n)`-coupling plan (`OPEN_OBLIGATIONS.md`) needs to
choose `K(n)` and show the resulting finite chaining sum vanishes. This file derives that
explicit linear bound.

**Derivation.** `dyadicScale(D,k) = D·2^{-k}`, so `dyadicScale(D,k)² = D²·4^{-k}`, giving
`d / dyadicScale(D,k)² = (d/D²)·4^k`. Since `⌈x⌉₊ ≤ x + 1` for `x ≥ 0`, `cvmDyadicNetSize D k
d ≤ (d/D²)·4^k + 2`. Setting `C := d/D² + 3` (so `(d/D²)·4^k + 3 ≤ C·4^k` for every `k`, since
`3 ≤ 3·4^k`), `netCard(k) ≤ 2^d·C^d·4^{kd}`, hence `log netCard(k) ≤ log(2^d·C^d) + k·d·log 4`.
-/
import Mathlib
import SteinGate.CvM.CvMExplicitDyadicNets
import SteinGate.CvM.CvMChainingAssembly

namespace SteinGate

open MeasureTheory ProbabilityTheory Real

/-- **The explicit polynomial-in-`4^k` bound on `netCard(k)`.** -/
theorem cvmExplicitDyadicNets_card_le_pow4 {d : ℕ} {D : ℝ} (hD : 0 < D) (k : ℕ) :
    (((cvmExplicitDyadicNets hD d).nets k).card : ℝ)
      ≤ (2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d * (4 : ℝ) ^ (k * d) := by
  set C : ℝ := (d : ℝ) / D ^ 2 + 3 with hCdef
  have hC_pos : 0 < C := by positivity
  have hDk_pos : 0 < dyadicScale D k := dyadicScale_pos hD k
  have hcard_nat : ((cvmExplicitDyadicNets hD d).nets k).card
      ≤ 2 ^ d * (cvmDyadicNetSize D k d + 1) ^ d :=
    cvmExplicitDyadicNets_card_le hD d k
  have hcard_real : (((cvmExplicitDyadicNets hD d).nets k).card : ℝ)
      ≤ (2 : ℝ) ^ d * ((cvmDyadicNetSize D k d : ℝ) + 1) ^ d := by
    have := hcard_nat
    calc (((cvmExplicitDyadicNets hD d).nets k).card : ℝ)
        ≤ ((2 ^ d * (cvmDyadicNetSize D k d + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast this
      _ = (2 : ℝ) ^ d * ((cvmDyadicNetSize D k d : ℝ) + 1) ^ d := by push_cast; ring
  refine hcard_real.trans ?_
  have hceil_le : (cvmDyadicNetSize D k d : ℝ) ≤ (d : ℝ) / (dyadicScale D k) ^ 2 + 2 := by
    unfold cvmDyadicNetSize
    push_cast
    have := Nat.ceil_lt_add_one (a := (d : ℝ) / (dyadicScale D k) ^ 2) (by positivity)
    linarith [this]
  have hDk : dyadicScale D k = D / (2 : ℝ) ^ k := by
    unfold dyadicScale
    rw [zpow_neg, zpow_natCast]; ring
  have hscale_eq : (d : ℝ) / (dyadicScale D k) ^ 2 = (d : ℝ) / D ^ 2 * (4 : ℝ) ^ k := by
    rw [hDk]
    have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, h4k]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    field_simp
  have h1le : (1:ℝ) ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  have hnetsize_le : (cvmDyadicNetSize D k d : ℝ) + 1 ≤ C * (4 : ℝ) ^ k := by
    rw [hCdef]
    calc (cvmDyadicNetSize D k d : ℝ) + 1
        ≤ ((d:ℝ)/(dyadicScale D k)^2 + 2) + 1 := by linarith [hceil_le]
      _ = (d:ℝ)/D^2 * (4:ℝ)^k + 3 := by rw [hscale_eq]; ring
      _ ≤ ((d:ℝ)/D^2 + 3) * (4:ℝ)^k := by nlinarith [h1le]
  have hpow_mono : ((cvmDyadicNetSize D k d : ℝ) + 1) ^ d ≤ (C * (4:ℝ)^k) ^ d :=
    pow_le_pow_left₀ (by positivity) hnetsize_le d
  calc (2 : ℝ) ^ d * ((cvmDyadicNetSize D k d : ℝ) + 1) ^ d
      ≤ (2 : ℝ) ^ d * (C * (4:ℝ)^k) ^ d := by gcongr
    _ = (2 : ℝ) ^ d * C ^ d * (4 : ℝ) ^ (k * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc]

/-- **The linear-in-`k` bound on `log netCard(k)`**: `log netCard(k) ≤ A + B·k`, with
`A := log(2^d·C^d)` and `B := d·log 4`, `C := d/D²+3` — the shape Obligation #11's `K(n)`
choice needs. Requires `d ≥ 1` so `netCard(k) ≥ 1` (hence `log` behaves; for `d = 0`,
`CvMIndex 0` is a single point and the whole chaining problem is trivial). -/
theorem log_netCard_le_linear {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 0 < D) (k : ℕ) :
    Real.log (((cvmExplicitDyadicNets hD d).nets k).card : ℝ)
      ≤ Real.log ((2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d) + (d : ℝ) * Real.log 4 * k := by
  set A : ℝ := (2 : ℝ) ^ d * ((d : ℝ) / D ^ 2 + 3) ^ d with hAdef
  have hA_pos : 0 < A := by positivity
  have hcard_pos : (0 : ℝ) < (((cvmExplicitDyadicNets hD d).nets k).card : ℝ) := by
    have hne : ((cvmExplicitDyadicNets hD d).nets k).Nonempty :=
      cvmExplicitDyadicNets_nets_nonempty hD d k
    exact_mod_cast Finset.card_pos.mpr hne
  have hcard_le := cvmExplicitDyadicNets_card_le_pow4 (d := d) hD k
  have hrhs_pos : (0 : ℝ) < A * (4 : ℝ) ^ (k * d) := by positivity
  have hlog_mono : Real.log (((cvmExplicitDyadicNets hD d).nets k).card : ℝ)
      ≤ Real.log (A * (4 : ℝ) ^ (k * d)) := Real.log_le_log hcard_pos hcard_le
  refine hlog_mono.trans ?_
  rw [Real.log_mul hA_pos.ne' (by positivity), Real.log_pow]
  push_cast
  nlinarith [Real.log_pos (show (1:ℝ) < 4 by norm_num)]

end SteinGate
