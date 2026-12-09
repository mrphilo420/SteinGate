/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `tC(k₀) → 0` as `k₀ → ∞`

Step H's `k₀`-choice (`OPEN_OBLIGATIONS.md` Obligation #11, the "(H) — what remains" plan, steps
1-2) needs *two* n-independent facts to hold simultaneously for a single, large-enough `k₀`: the
tail of the link-threshold series is small (`CvMTailSumVanishes.lean` applied to `tkClosed`,
`CvMTkClosedSummable.lean`) *and* the coarse threshold `tC(k₀)` is small. This file supplies the
second: with `lamC(k₀,η) := log(24·cardBound(4^{k₀})²/η)` coupled to `k₀` and `η` so that the
coarse Chernoff failure term is exactly `η/6` (`cardBound(4^{k₀})²·4·exp(−lamC) = η/6` — the
bookkeeping for *that* equality is a separate, later step; this file only needs the resulting
`tC` formula), `tC(k₀) := 8·3·√(d/4^{k₀})·√(log(2·cardBound(4^{k₀})²) + lamC(k₀,η)) → 0` as
`k₀ → ∞`, for any *fixed* `η > 0`.

**Proof idea**, the same pattern as `CvMTkClosedSummable.lean`'s termwise bound: bound
`cardBound(4^{k₀}) ≤ C·(4^d)^{k₀}` (crude, `4^{k₀}+1 ≤ 2·4^{k₀}`), giving `log(2·cardBound²) +
log(24·cardBound²/η) = log(48·cardBound⁴/η) ≤ L + B·k₀` for constants `L := |log(48C⁴/η)|` (using
absolute value so the bound is genuinely `≥ 0` regardless of how large `η` is — `log` itself has
no uniform lower bound) and `B := 4d·log4`. Then, using `√Y ≤ Y` for `Y ≥ 1` on the whole inner
sum, `tC(k₀) ≤ (1/2)^{k₀}·(P + Q·k₀)` for constants `P, Q` — a term of the same "linear × geometric"
shape as `CvMTkClosedSummable.lean`'s summability bound, this time needing the *pointwise limit*
`(1/2)^{k₀}·(P+Q·k₀) → 0` (`tendsto_linear_mul_half_pow`, built here from
`Summable.tendsto_atTop_zero` applied to `CvMChainingSqrtTermSummable.lean::summable_succ_mul_half_pow`)
rather than summability itself.
-/
import SteinGate.CvM.CvMTkClosedSummable

namespace SteinGate

open Filter Topology

/-- **`(1/2)^k·(P+Q·k) → 0`** for any constants `P, Q : ℝ`. -/
theorem tendsto_linear_mul_half_pow (P Q : ℝ) :
    Tendsto (fun k : ℕ => (1/2:ℝ)^k * (P + Q*k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun k : ℕ => ((k:ℝ)+1) * (1/2:ℝ)^k) atTop (𝓝 0) :=
    summable_succ_mul_half_pow.tendsto_atTop_zero
  have h3 : Tendsto (fun k : ℕ => (k:ℝ) * (1/2:ℝ)^k) atTop (𝓝 0) := by
    have := h2.sub h1
    simpa [add_mul, sub_eq_iff_eq_add] using this
  have h4 : Tendsto (fun k : ℕ => P * (1/2:ℝ)^k + Q * ((k:ℝ) * (1/2:ℝ)^k)) atTop (𝓝 (P*0+Q*0)) :=
    (h1.const_mul P).add (h3.const_mul Q)
  simp only [mul_zero, add_zero] at h4
  convert h4 using 1
  ext k
  ring

/-- **`tC(k₀) → 0` as `k₀ → ∞`**, for `tC(k₀) := 8·3·√(d/4^{k₀})·√(log(2·cardBound(4^{k₀})²) +
log(24·cardBound(4^{k₀})²/η))` — the coarse threshold, with `lamC` coupled to `k₀` and `η` so
the coarse Chernoff failure term is exactly `η/6` (`cardBound(4^{k₀})²·4·exp(−lamC) = η/6`). -/
theorem tC_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k₀ : ℕ => 8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) *
        Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)))
      atTop (𝓝 0) := by
  set C : ℝ := (4:ℝ)^d with hCdef
  set L : ℝ := |Real.log (48 * C^4 / η)| with hLdef
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hCpos : (0:ℝ) < C := by rw [hCdef]; positivity
  have hL_nonneg : 0 ≤ L := abs_nonneg _
  have hL_ge : Real.log (48 * C^4 / η) ≤ L := le_abs_self _
  have hcardbound : ∀ k₀ : ℕ, ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ≤ C * ((4:ℝ)^d)^k₀ := by
    intro k₀
    have h1 : (4:ℕ)^k₀+1 ≤ 2 * 4^k₀ := by
      have h0 : (1:ℕ) ≤ 4^k₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h1' : ((4 ^ k₀ + 1 : ℕ):ℝ) ≤ ((2 * 4 ^ k₀ : ℕ):ℝ) := by exact_mod_cast h1
    have h2 : ((4 ^ k₀ + 1 : ℕ):ℝ)^d ≤ ((2 * 4 ^ k₀ : ℕ):ℝ)^d := by gcongr
    calc ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ)
        = (2:ℝ)^d * (((4 ^ k₀ + 1 : ℕ):ℝ))^d := by push_cast; ring
      _ ≤ (2:ℝ)^d * (((2 * 4 ^ k₀ : ℕ):ℝ))^d := by gcongr
      _ = (2:ℝ)^d * ((2:ℝ) * (4:ℝ)^k₀)^d := by push_cast; ring
      _ = C * ((4:ℝ)^d)^k₀ := by
          rw [hCdef, mul_pow]
          rw [show (2:ℝ)^d * (2^d * ((4:ℝ)^k₀)^d) = (2^d*2^d) * ((4:ℝ)^k₀)^d from by ring]
          rw [← pow_mul]
          rw [show (2:ℝ)^d*2^d = 4^d from by
            rw [← mul_pow]; norm_num]
          ring
  have hlog_arg_bound : ∀ k₀ : ℕ,
      Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
        + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)
      ≤ L + (4 * (d:ℝ) * Real.log 4) * k₀ := by
    intro k₀
    have hsum_eq : Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
        + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)
        = Real.log (48 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 4 / η) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [hsum_eq]
    have hcard4_bound : ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 4
        ≤ (C * ((4:ℝ)^d)^k₀)^4 := by
      gcongr
      exact hcardbound k₀
    have hexpand : (C * ((4:ℝ)^d)^k₀)^4 = C^4 * (((4:ℝ)^d)^4)^k₀ := by
      rw [mul_pow]
      congr 1
      rw [← pow_mul, mul_comm k₀ 4, pow_mul]
    rw [hexpand] at hcard4_bound
    have hstep1 : Real.log (48 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 4 / η)
        ≤ Real.log (48 * (C^4 * (((4:ℝ)^d)^4)^k₀) / η) := by
      apply Real.log_le_log (by positivity)
      gcongr
    have hstep2 : Real.log (48 * (C^4 * (((4:ℝ)^d)^4)^k₀) / η)
        = Real.log (48 * C^4 / η) + (4*(d:ℝ)*Real.log 4) * k₀ := by
      rw [show (48:ℝ) * (C^4 * (((4:ℝ)^d)^4)^k₀) / η
          = (48 * C^4 / η) * (((4:ℝ)^d)^4)^k₀ from by ring]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [show (((4:ℝ)^d)^4) = (4:ℝ)^(4*d) from by rw [← pow_mul]; ring_nf]
      rw [← pow_mul, Real.log_pow]
      push_cast
      ring
    calc Real.log (48 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 4 / η)
        ≤ Real.log (48 * (C^4 * (((4:ℝ)^d)^4)^k₀) / η) := hstep1
      _ = Real.log (48 * C^4 / η) + (4*(d:ℝ)*Real.log 4) * k₀ := hstep2
      _ ≤ L + (4*(d:ℝ)*Real.log 4) * k₀ := by linarith [hL_ge]
  refine squeeze_zero (f := fun k₀ : ℕ => 8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) *
        Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)))
      (g := fun k₀ : ℕ => (1/2:ℝ)^k₀ * (24*Real.sqrt d *
        ((L + 2) + ((4*(d:ℝ)*Real.log 4) + 2)) +
        24*Real.sqrt d * ((4*(d:ℝ)*Real.log 4) + 2) * (k₀:ℝ)))
      (fun k₀ => by positivity) ?_ ?_
  · intro k₀
    show 8 * (3 * Real.sqrt ((d:ℝ) / 4 ^ k₀)) *
        Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))
        ≤ (1/2:ℝ)^k₀ * (24*Real.sqrt d *
          ((L + 2) + ((4*(d:ℝ)*Real.log 4) + 2)) +
          24*Real.sqrt d * ((4*(d:ℝ)*Real.log 4) + 2) * (k₀:ℝ))
    rw [sqrt_d_div_four_pow]
    have hY_ge_one : (1:ℝ) ≤ (L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1) := by
      have h2 : (0:ℝ) ≤ (4*(d:ℝ)*Real.log 4) + 2 := by positivity
      have h3 : (0:ℝ) ≤ (k₀:ℝ) := Nat.cast_nonneg k₀
      nlinarith [hL_nonneg]
    have hsqrt_le : Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))
        ≤ (L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1) := by
      have hstep : Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η)
          ≤ (L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1) := by
        have := hlog_arg_bound k₀
        have hdnn : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
        have hknn : (0:ℝ) ≤ (k₀:ℝ) := Nat.cast_nonneg k₀
        have hlog4nn : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith [mul_nonneg hdnn hlog4nn]
      calc Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
            + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))
          ≤ Real.sqrt ((L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1)) :=
            Real.sqrt_le_sqrt hstep
        _ ≤ (L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1) :=
            sqrt_le_self_of_one_le hY_ge_one
    calc 8 * (3 * (Real.sqrt d * (1/2:ℝ)^k₀)) *
        Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2)
          + Real.log (24 * ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ) ^ 2 / η))
        ≤ 8 * (3 * (Real.sqrt d * (1/2:ℝ)^k₀)) *
          ((L+2) + ((4*(d:ℝ)*Real.log 4)+2)*((k₀:ℝ)+1)) := by
          gcongr
      _ = (1/2:ℝ)^k₀ * (24*Real.sqrt d *
          ((L + 2) + ((4*(d:ℝ)*Real.log 4) + 2)) +
          24*Real.sqrt d * ((4*(d:ℝ)*Real.log 4) + 2) * (k₀:ℝ)) := by ring
  · exact tendsto_linear_mul_half_pow
      (24*Real.sqrt d*((L+2)+((4*(d:ℝ)*Real.log 4)+2)))
      (24*Real.sqrt d*((4*(d:ℝ)*Real.log 4)+2))

end SteinGate
