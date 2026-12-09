/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `K(n)` schedule for Step H's n-dependent regime

Step H's Phase 2 (`OPEN_OBLIGATIONS.md` Obligation #11, the "(H) — what remains" plan, step 2)
needs a chaining depth `K(n) : ℕ`, growing with `n`, such that `4^{K(n)}` sits strictly between
`√n` and `n` — specifically `4^{K(n)} ≫ √n` (so `tR`'s `√n·d/4^K` term vanishes) and `4^{K(n)} =
o(n)` fast enough that `n/4^{K(n)}` beats the (only logarithmically many) middle-link terms'
polynomial cardinality growth. Any exponent in `(1/2, 1)` for `4^{K(n)} ~ n^r` works; `r = 2/3` is
used here (no special significance beyond being a convenient midpoint).

**Definition.** `Kn n := ⌊(2/3)·log_4(n)⌋₊`, built from `Real.logb` (not `Nat.log`) so the rich
`Real.rpow`/`Filter.Tendsto` asymptotic-comparison lemma library (`tendsto_rpow_atTop`,
`tendsto_rpow_neg_atTop`, `tendsto_logb_atTop`) is available for the growth-rate proofs, converting
to `ℕ` only via the final `⌊·⌋₊`.

**Core bridging facts** (`Kn_le`, `Kn_gt`, hence `Kn_four_pow_ge`): `4^{Kn n} ∈ (n^{2/3}/4,
n^{2/3}]`, from the standard floor sandwich `⌊x⌋₊ ≤ x < ⌊x⌋₊+1` combined with monotonicity of
`4^·`. Everything else (`Kn_four_pow_tendsto_atTop`, `Kn_tendsto_atTop`,
`sqrt_div_Kn_four_pow_tendsto_zero`, `Kn_four_pow_div_n_tendsto_zero`) is a routine `squeeze_zero'`
/ comparison argument against this sandwich, using `n^{2/3}/n^{1/2} = n^{1/6} → ∞` and
`n^{2/3}/n = n^{-1/3} → 0`.
-/
import Mathlib

namespace SteinGate

open Real Filter Topology

/-- **The chaining-depth schedule**: `Kn n := ⌊(2/3)·log_4(n)⌋₊`, giving `4^{Kn n} ~ n^{2/3}`. -/
noncomputable def Kn (n : ℕ) : ℕ := ⌊(2/3:ℝ) * Real.logb 4 n⌋₊

theorem four_rpow_two_third_logb (n : ℕ) (hn : 1 ≤ n) :
    (4:ℝ)^((2/3:ℝ) * Real.logb 4 n) = (n:ℝ)^(2/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn']

theorem Kn_le (n : ℕ) (hn : 1 ≤ n) :
    (4:ℝ)^(Kn n) ≤ (n:ℝ)^(2/3:ℝ) := by
  have hlogb_nonneg : (0:ℝ) ≤ Real.logb 4 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h1 : (Kn n : ℝ) ≤ (2/3:ℝ) * Real.logb 4 n := Nat.floor_le (by positivity)
  have h2 : (4:ℝ)^(Kn n : ℝ) ≤ (4:ℝ)^((2/3:ℝ) * Real.logb 4 n) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 4)).mpr h1
  rw [Real.rpow_natCast] at h2
  rw [four_rpow_two_third_logb n hn] at h2
  exact h2

theorem Kn_gt (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)^(2/3:ℝ) < (4:ℝ)^(Kn n + 1) := by
  have h1 : (2/3:ℝ) * Real.logb 4 n < (Kn n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (4:ℝ)^((2/3:ℝ) * Real.logb 4 n) < (4:ℝ)^((Kn n : ℝ)+1) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 4)).mpr h1
  rw [four_rpow_two_third_logb n hn] at h2
  have h3 : (4:ℝ)^((Kn n:ℝ)+1) = (4:ℝ)^(Kn n + 1) := by
    rw [← Real.rpow_natCast (4:ℝ) (Kn n + 1)]
    push_cast
    ring_nf
  rwa [h3] at h2

theorem Kn_four_pow_ge (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)^(2/3:ℝ) / 4 ≤ (4:ℝ)^(Kn n) := by
  have h := Kn_gt n hn
  have heq : (4:ℝ)^(Kn n + 1) = 4 * (4:ℝ)^(Kn n) := by
    rw [pow_succ]; ring
  rw [heq] at h
  linarith

/-- **`4^{Kn n} → ∞`** as `n → ∞`. -/
theorem Kn_four_pow_tendsto_atTop :
    Tendsto (fun n : ℕ => (4:ℝ)^(Kn n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn using Kn_four_pow_ge n hn
  · have h1 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp h1
    exact h3.atTop_div_const (by norm_num)

/-- **`Kn n → ∞`** as `n → ∞`. -/
theorem Kn_tendsto_atTop : Tendsto Kn atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (Real.logb 4) atTop atTop := tendsto_logb_atTop (by norm_num)
  have h3 : Tendsto (fun n : ℕ => Real.logb 4 (n:ℝ)) atTop atTop := h2.comp h1
  have h4 : Tendsto (fun n : ℕ => (2/3:ℝ) * Real.logb 4 (n:ℝ)) atTop atTop :=
    h3.const_mul_atTop (by norm_num)
  exact tendsto_nat_floor_atTop.comp h4

/-- **`√n / 4^{Kn n} → 0`** — the piece controlling `tR`'s `√n·d/4^K` term. -/
theorem sqrt_div_Kn_four_pow_tendsto_zero :
    Tendsto (fun n : ℕ => Real.sqrt n / (4:ℝ)^(Kn n)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop, Real.sqrt n / (4:ℝ)^(Kn n) ≤ 4 * (n:ℝ)^(-(1/6):ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    calc Real.sqrt n ≤ 4 * (n:ℝ)^(-(1/6):ℝ) * ((n:ℝ)^(2/3:ℝ)/4) := by
          have hsqrt_eq : Real.sqrt n = (n:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow n
          rw [hsqrt_eq]
          have hcombine : 4 * (n:ℝ)^(-(1/6):ℝ) * ((n:ℝ)^(2/3:ℝ)/4)
              = (n:ℝ)^(-(1/6):ℝ) * (n:ℝ)^(2/3:ℝ) := by ring
          rw [hcombine, ← Real.rpow_add hn']
          norm_num
      _ ≤ 4 * (n:ℝ)^(-(1/6):ℝ) * (4:ℝ)^(Kn n) :=
          mul_le_mul_of_nonneg_left (Kn_four_pow_ge n hn) (by positivity)
  have hnn : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ Real.sqrt n / (4:ℝ)^(Kn n) := by
    filter_upwards with n; positivity
  have hg_tendsto : Tendsto (fun n : ℕ => 4 * (n:ℝ)^(-(1/6):ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x:ℝ => x^(-(1/6):ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h3 := (h2.comp h1).const_mul (4:ℝ)
    simpa using h3
  exact squeeze_zero' hnn hbound hg_tendsto

/-- **`4^{Kn n} / n → 0`** — the piece controlling `ℓ(n)`'s vanishing and the residual's
`4^K·exp(−lam)` term. -/
theorem Kn_four_pow_div_n_tendsto_zero :
    Tendsto (fun n : ℕ => (4:ℝ)^(Kn n) / n) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop, (4:ℝ)^(Kn n) / n ≤ (n:ℝ)^(-(1/3):ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hkey : (n:ℝ)^(2/3:ℝ) / n = (n:ℝ)^(-(1/3):ℝ) := by
      have hstep : (n:ℝ)^(-(1/3):ℝ) * (n:ℝ)^(1:ℝ) = (n:ℝ)^(2/3:ℝ) := by
        rw [← Real.rpow_add hn']
        norm_num
      rw [Real.rpow_one] at hstep
      field_simp
      linarith [hstep]
    calc (4:ℝ)^(Kn n) / n ≤ (n:ℝ)^(2/3:ℝ) / n :=
          div_le_div_of_nonneg_right (Kn_le n hn) hn'.le
      _ = (n:ℝ)^(-(1/3):ℝ) := hkey
  have hnn : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ (4:ℝ)^(Kn n) / n := by
    filter_upwards with n; positivity
  have hg_tendsto : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' hnn hbound hg_tendsto

end SteinGate
