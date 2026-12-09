/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Summability of the closed-form link threshold `tkClosed`

`CvMAsymptoticEquicontinuity.lean`'s `link_subgaussian_piece_le` is stated for the closed-form
threshold `tk k := 8·√(d/4^k)·√(log(2·|H_{4^{k+1}}|) + 2·log(k+1))` (exposed here as `tkClosed`,
so the summability fact and the sub-Gaussian tail fact can both refer to the same explicit
function). Step H's `k₀`-choice (`OPEN_OBLIGATIONS.md` Obligation #11, the "(H) — what remains"
entry) needs `Σ_{k≥k₀} tkClosed d k → 0` as `k₀ → ∞`, which needs `Summable (tkClosed d)` first —
this file supplies that.

**Proof idea**, mirroring `CvMChainingSqrtTermSummable.lean`'s technique for a structurally
similar series: bound the cardinality term `2^d·(4^{k+1}+1)^d ≤ C·(4^d)^k` for a fixed constant
`C := 2^d·4^{2d}` (via the crude `4^{k+1}+1 ≤ 4^{k+2}`), giving `log(2·cardBound) ≤ A + B·k` for
constants `A := log(2C)`, `B := d·log4`. Then, using the crude bound `√Y ≤ Y` for `Y ≥ 1` (rather
than sqrt-subadditivity, which needs an extra lemma not in the tree) on the whole inner sum
`log(2·cardBound) + 2·log(k+1) ≤ (A+2) + (B+2)·(k+1)`, `tkClosed d k` is bounded by a combination
of `(1/2)^k` and `(k+1)·(1/2)^k` terms — both summable, the second via
`CvMChainingSqrtTermSummable.lean::summable_succ_mul_half_pow`, already in the tree.
-/
import SteinGate.CvM.CvMChainingSqrtTermSummable

namespace SteinGate

open Filter Topology

/-- **The closed-form link threshold** `tk k` that `link_subgaussian_piece_le`
(`CvMAsymptoticEquicontinuity.lean`) is stated for. -/
noncomputable def tkClosed (d k : ℕ) : ℝ :=
  8 * Real.sqrt ((d:ℝ) / 4 ^ k) *
    Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k + 1))

theorem tkClosed_nonneg {d k : ℕ} : 0 ≤ tkClosed d k := by
  unfold tkClosed
  positivity

theorem sqrt_four_pow (k : ℕ) : Real.sqrt ((4:ℝ)^k) = (2:ℝ)^k := by
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

theorem sqrt_d_div_four_pow (d k : ℕ) :
    Real.sqrt ((d:ℝ) / 4 ^ k) = Real.sqrt d * (1/2:ℝ)^k := by
  rw [Real.sqrt_div (by positivity) _, sqrt_four_pow, div_eq_mul_inv, one_div, inv_pow]

theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **`tkClosed d` is summable**, for `d ≥ 1`. -/
theorem tkClosed_summable {d : ℕ} (hd : 1 ≤ d) : Summable (fun k => tkClosed d k) := by
  set C : ℝ := (2:ℝ)^d * (4:ℝ)^(2*d) with hCdef
  set A : ℝ := Real.log (2 * C) with hAdef
  set B : ℝ := (d : ℝ) * Real.log 4 with hBdef
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hCpos : (0:ℝ) < C := by rw [hCdef]; positivity
  have hA_nonneg : 0 ≤ A := by
    rw [hAdef]; apply Real.log_nonneg
    rw [hCdef]; nlinarith [one_le_pow₀ (n := d) (by norm_num : (1:ℝ) ≤ 2),
      one_le_pow₀ (n := 2*d) (by norm_num : (1:ℝ) ≤ 4)]
  have hB_nonneg : 0 ≤ B := by
    rw [hBdef]; exact mul_nonneg hd'.le (Real.log_nonneg (by norm_num))
  have hcardbound : ∀ k : ℕ, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) ≤ C * ((4:ℝ)^d)^k := by
    intro k
    have h1 : (4:ℕ)^(k+1)+1 ≤ 4^(k+2) := by
      have h0 : (1:ℕ) ≤ 3 * 4^(k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hstep : 4^(k+1) + 1 ≤ 4^(k+1) + 3*4^(k+1) := by omega
      calc (4:ℕ)^(k+1)+1 ≤ 4^(k+1)+3*4^(k+1) := hstep
        _ = 4^(k+2) := by ring
    have h1' : ((4 ^ (k + 1) + 1 : ℕ):ℝ) ≤ ((4 ^ (k+2) : ℕ):ℝ) := by exact_mod_cast h1
    have h2 : ((4 ^ (k + 1) + 1 : ℕ):ℝ)^d ≤ ((4 ^ (k+2) : ℕ):ℝ)^d := by gcongr
    calc ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)
        = (2:ℝ)^d * (((4 ^ (k + 1) + 1 : ℕ):ℝ))^d := by push_cast; ring
      _ ≤ (2:ℝ)^d * (((4 ^ (k+2) : ℕ):ℝ))^d := by gcongr
      _ = (2:ℝ)^d * ((4:ℝ)^(k+2))^d := by push_cast; ring
      _ = C * ((4:ℝ)^d)^k := by
          rw [hCdef, ← pow_mul, show (k+2)*d = 2*d+d*k from by ring, pow_add, pow_mul]
          ring
  have hlogbound : ∀ k : ℕ,
      Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) ≤ A + B * k := by
    intro k
    have hpos1 : (0:ℝ) < 2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ) := by positivity
    have hpos2 : (0:ℝ) < 2 * (C * ((4:ℝ)^d)^k) := by positivity
    calc Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ))
        ≤ Real.log (2 * (C * ((4:ℝ)^d)^k)) := by
          apply Real.log_le_log hpos1
          gcongr
          exact hcardbound k
      _ = Real.log (2 * C) + Real.log (((4:ℝ)^d)^k) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1
          rw [hCdef]
          ring
      _ = A + B * k := by
          rw [hAdef, ← pow_mul, Real.log_pow]
          rw [hBdef]
          push_cast
          ring
  have hbound : ∀ k : ℕ, tkClosed d k
      ≤ 8 * Real.sqrt d * (A + 2) * (1/2:ℝ)^k
        + 8 * Real.sqrt d * (B + 2) * (((k:ℝ)+1) * (1/2:ℝ)^k) := by
    intro k
    unfold tkClosed
    rw [sqrt_d_div_four_pow]
    have hlog2 : 2 * Real.log ((k:ℝ)+1) ≤ 2 * (k+1) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (k:ℝ)+1 by positivity)
      linarith
    have hY_ge_one : (1:ℝ) ≤ (A+2) + (B+2)*((k:ℝ)+1) := by
      have hknn : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      nlinarith [hA_nonneg, hB_nonneg, hknn]
    have hinner_le : Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k+1)
        ≤ (A+2) + (B+2) * ((k:ℝ)+1) := by
      have := hlogbound k
      nlinarith [hlog2]
    have hsqrt_bound : Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k+1))
        ≤ (A+2) + (B+2) * ((k:ℝ)+1) := by
      calc Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k+1))
          ≤ Real.sqrt ((A+2) + (B+2)*((k:ℝ)+1)) := Real.sqrt_le_sqrt hinner_le
        _ ≤ (A+2) + (B+2)*((k:ℝ)+1) := sqrt_le_self_of_one_le hY_ge_one
    calc 8 * (Real.sqrt d * (1/2:ℝ)^k)
        * Real.sqrt (Real.log (2 * ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ)) + 2 * Real.log (k+1))
        ≤ 8 * (Real.sqrt d * (1/2:ℝ)^k) * ((A+2) + (B+2) * ((k:ℝ)+1)) := by
          gcongr
      _ = 8 * Real.sqrt d * (A + 2) * (1/2:ℝ)^k
        + 8 * Real.sqrt d * (B + 2) * (((k:ℝ)+1) * (1/2:ℝ)^k) := by ring
  apply Summable.of_nonneg_of_le (fun k => tkClosed_nonneg) hbound
  apply Summable.add
  · exact (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left _
  · exact summable_succ_mul_half_pow.mul_left _

end SteinGate
