/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Obligation #7: the even-`n` displacement of the zeros near `±i`

**Why this file exists.** For even `n` the `2 × (n+1)` torus polynomial
`Q_n(·,a) = isingPolynomial (torusEdges 1 n a)` degenerates at `a = 0` to `1 + X^(2(n+1))`,
whose zeros `± i` lie on the imaginary axis. `LeeYang2DTorusArcContinuity.lean` therefore cannot
apply its local-constancy theorem at `a = 0`; the positive-real-part count `posRootCount n a` is
known only at `a = 0` (`= n`) and for odd `n` near `0`. This module supplies the missing
displacement: for even `n` the pair of zeros near `± i` moves into the open left half-plane, so
no zero crosses the imaginary axis near `0`, and the count stays `n`:

`posRootCount_eventually_eq_of_even : ∀ᶠ a in 𝓝[>] 0, posRootCount n a = n`.

**The mechanism.** Write `Q_n(ζ,a) = g_n(ζ,a) + λ₄(ζ,a)^(n+1)` with `g_n` the power sum of the
three roots of the symmetric cubic. At `ζ = i` the cubic has real coefficients, and
`Q_n(i,a) = i^(n+1)(p_(n+1)(a) + d(a)^(n+1))` where `p_k` is the `k`-th power sum of the roots of
`R_a(y) = y³ - T y² + S y - D`, `T = a²(1+a²)`, `S = 1-a⁴`, `D = a²(1-a²)³`. The new content is
the fourth-order expansion

`Q_n(i,a) = 4(n+1) · i · a^4 + O(a^6)`  (`n` even),

proved by a truncated three-term recurrence for `p_k`: modulo `a^6`, `p_k` is an explicit
quadratic `A_k + B_k a² + C_k a⁴`, and at odd `k = 2m+1` the coefficients are `A = B = 0`,
`C = 4(2m+1)(-1)^m`. Then `∂Q_n/∂ζ(i,0) = 2(n+1) i`, so the zero near `i` sits at
`i - Q_n(i,a)/Q_ζ(i,a) = i - 2 a^4 (1 + o(1))`; Rouché on a disk of radius `a^5` around that
point (with the comparison polynomial `(ζ - ζ₀)(ζ - c)^(2n+1)`) turns this into a genuine zero
with strictly negative real part. Conjugation gives the same for `-i`.

**Roadmap.**
- ✔ `psA`, `psB`, `psC` — the truncated power-sum coefficients, with closed forms
- ✔ `cubicPowerSum_sub_psTrunc_isBigO` — `p_k = A_k + B_k a² + C_k a⁴ + O(a^6)`
- ✔ `cubicPowerSum_isBigO_four` — the `k = n+1` case at even `n`
- ✔ `isingPolynomial_eval_I_isBigO_four` — `Q_n(i,a) = 4(n+1) i a^4 + O(a^6)`
- ✔ `sum_range_sub_first_two`, `taylor_remainder_bound` — second-order Taylor bound
- ✔ `continuous_taylor_coeff`, `continuous_taylor_norm_sum`, `eventually_taylor_bound`
- ✔ `circleIntegral_derivative_div_eval_of_ne_zero`, `polynomial_rouche_general` — Rouché
  without monicity or degree hypotheses on the comparison
- ✔ `linear_roots_filter_ball` — the root count for the linear comparison
- ✔ `derivative_eval_I_zero_of_even`, `tendsto_derivative_eval_I`,
  `eventually_zeta0_bounds` — the scalar bounds for `ζ₀`
- ✔ `eventually_root_in_disk` — the Rouché comparison and the zero in the `a^5` disk
- ✔ `exists_root_left_of_even_near`, `exists_root_left_neg_I_of_even_near` — displacement at
  `±i` with an arbitrary radius
- ✔ `card_filter_eq_sum_card_filter'` — the disjoint-cover count with the sign hypothesis
  restricted to the root multiset
- ✔ `posRootCount_eventually_eq_of_even_ge_two` — the capstone for `n ≥ 2`
- ✔ `posRootCount_zero_index` — the degenerate `n = 0` case
- ✔ `posRootCount_eventually_eq_of_even` — the full capstone

**Proof shape.** The truncated recurrence gives `Q_n(i,a) = 4(n+1) i a^4 + O(a^6)` and
`Q_ζ(i,a) → 2(n+1)i`; hence `ζ₀ = i - Q_n(i,a)/Q_ζ(i,a)` satisfies `‖ζ₀ - i‖ ≤ 5a^4` and
`Re ζ₀ ≤ -a^4`. The uniform Taylor bound and `‖z - i‖ ≤ 6a^4` on the circle `|z - ζ₀| = a^5`
give `‖Q_n(z,a) - Q_n(i,a) - Q_ζ(i,a)(z-i)‖ ≤ 36 B₀ a^8 < ‖Q_ζ(i,a)‖ a^5`, so
`polynomial_rouche_general` locates a zero in the disk; conjugation gives the zero near `-i`.
The capstone then uses the disjoint-disk decomposition: the two `a = 0` axis roots `±i` are
exceptional (their balls contain only the displaced left-half-plane zeros), while every other
ball contributes one zero with the same sign as its base root; the count is
`posRootCount n 0 = n`.
-/

import SteinGate.LeeYang.LeeYang2DTorusArcParity

namespace SteinGate

open Polynomial Filter Asymptotics Classical
open scoped Topology

/-! ### Truncated power sums of the cubic `R_a`

The power sums `p_k` of the roots of `R_a(y) = y³ - T y² + S y - D` satisfy Newton's recurrence
`p_(k+3) = T p_(k+2) - S p_(k+1) + D p_k`. Modulo `a^6` (equivalently `t³` with `t = a²`) the
coefficients `T = t + t²`, `S = 1 - t²`, `D = t - 3t²` are quadratic, so the truncation of `p_k`
is a quadratic in `t` whose coefficients obey a linear recurrence. The next three definitions
encode that recurrence; the closed forms are `psA 0 = 3`, `psA (2m+1) = 0`,
`psA (2m+2) = 2(-1)^(m+1)`, `psB = 1` only at `k = 1`, `psB (2m+2) = 0`, and
`psC (2m+1) = 4(2m+1)(-1)^m` away from `m = 0`. -/

/-- The constant coefficient of the truncated power sum. -/
noncomputable def psA : ℕ → ℝ
  | 0 => 3
  | 1 => 0
  | 2 => -2
  | k + 3 => - psA (k + 1)

/-- The `a²` coefficient of the truncated power sum. -/
noncomputable def psB : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | k + 3 => psA (k + 2) - psB (k + 1) + psA k

/-- The `a⁴` coefficient of the truncated power sum. -/
noncomputable def psC : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | k + 3 => psB (k + 2) + psA (k + 2) - psC (k + 1) + psA (k + 1) + psB k - 3 * psA k

/-- The defining recurrence of `psA`. -/
lemma psA_step (k : ℕ) : psA (k + 3) = - psA (k + 1) := rfl

/-- The defining recurrence of `psB`. -/
lemma psB_step (k : ℕ) : psB (k + 3) = psA (k + 2) - psB (k + 1) + psA k := rfl

/-- The defining recurrence of `psC`. -/
lemma psC_step (k : ℕ) :
    psC (k + 3) = psB (k + 2) + psA (k + 2) - psC (k + 1) + psA (k + 1) + psB k -
      3 * psA k := rfl

/-- `(-1)^(m+2) = (-1)^m`. -/
lemma neg_one_pow_two_add (m : ℕ) : (-1 : ℝ) ^ (m + 2) = (-1) ^ m := by
  rw [show m + 2 = m + 1 + 1 by ring, pow_succ, pow_succ]
  ring

/-- `(-1)^(m+1) = -(-1)^m`. -/
lemma neg_one_pow_succ (m : ℕ) : (-1 : ℝ) ^ (m + 1) = -(-1) ^ m := by
  rw [pow_succ]
  ring

/-- **Odd-index constant coefficient.** `psA` vanishes at every odd index. -/
lemma psA_odd (m : ℕ) : psA (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [h]
    change psA (2 * m + 3) = 0
    rw [show 2 * m + 3 = (2 * m) + 3 from rfl]
    rw [psA_step]
    rw [ih]
    ring

/-- **Even-index constant coefficient.** `psA (2m+2) = 2(-1)^(m+1)`. -/
lemma psA_even (m : ℕ) : psA (2 * m + 2) = 2 * (-1 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num [psA]
  | succ m ih =>
    have h : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
    rw [h]
    change psA (2 * m + 4) = 2 * (-1 : ℝ) ^ (m + 1 + 1)
    rw [show 2 * m + 4 = (2 * m + 1) + 3 from rfl]
    rw [psA_step]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, ih]
    rw [neg_one_pow_two_add]
    ring

/-- `psA (k+2) = - psA k` for `k ≥ 1`. -/
lemma psA_add_two_eq_neg {k : ℕ} (hk : 1 ≤ k) : psA (k + 2) + psA k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 + 2 = j + 3 by ring, psA_step]
  ring

/-- **Even-index `a²` coefficient.** `psB` vanishes at every index `2m+2`. -/
lemma psB_even (m : ℕ) : psB (2 * m + 2) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
    rw [h]
    change psB (2 * m + 4) = 0
    rw [show 2 * m + 4 = (2 * m + 1) + 3 from rfl, psB_step]
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, psA_odd (m + 1)]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, ih]
    rw [psA_odd m]
    ring

/-- **Odd-index `a²` coefficient.** `psB` vanishes at every odd index `2m+1` with `m ≥ 1`. -/
lemma psB_odd : ∀ m : ℕ, 1 ≤ m → psB (2 * m + 1) = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num [psA, psB]
  | succ m hm ih =>
      have hidx : 2 * (m + 1) + 1 = (2 * m) + 3 := by ring
      rw [hidx, psB_step]
      rw [show 2 * m + 2 = 2 * m + 2 from rfl, psA_even m]
      rw [ih]
      rw [show 2 * m = 2 * (m - 1) + 2 by omega, psA_even (m - 1)]
      rw [neg_one_pow_succ m, show m - 1 + 1 = m by omega]
      ring

/-- **Odd-index `a⁴` coefficient.** Away from `m = 0`, `psC (2m+1) = 4(2m+1)(-1)^m`. -/
lemma psC_odd (m : ℕ) :
    psC (2 * m + 1) = if m = 0 then 1 else 4 * (2 * m + 1) * (-1 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · norm_num [psC]
    · rcases k with _ | k
      · norm_num [psA, psB, psC]
      · have hidx : 2 * (k + 2) + 1 = (2 * k + 2) + 3 := by ring
        rw [hidx, psC_step (2 * k + 2)]
        rw [show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring]
        rw [psB_even (k + 1), psA_even (k + 1)]
        rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, psA_odd (k + 1)]
        rw [psB_even k, psA_even k]
        have hC := ih (k + 1) (by omega)
        rw [hC]
        simp only [if_neg (by omega : ¬ (k + 1 = 0)), if_neg (by omega : ¬ (k + 2 = 0))]
        rw [neg_one_pow_two_add k]
        push_cast
        ring

/-- The truncated power sum: `A_k + B_k a² + C_k a⁴`. -/
noncomputable def psTrunc (k : ℕ) (a : ℝ) : ℂ :=
  (psA k : ℂ) + (psB k : ℂ) * (a : ℂ) ^ 2 + (psC k : ℂ) * (a : ℂ) ^ 4

/-! ### The `O(a^6)` truncation

`p_k(a) = psTrunc k a + O(a^6)`. The proof is a strong induction on `k` using Newton's
recurrence; the interesting input is that the true coefficients `T, S, D` agree with the truncated
ones `t + t²`, `1 - t²`, `t - 3t²` modulo `t³`, which makes the leftover an explicit multiple of
`a^6`. -/

/-- A continuous factor times `a^6` is `O(a^6)`. -/
lemma isBigO_pow_six_mul (u : ℝ → ℂ) (hu : ContinuousAt u 0) :
    (fun a : ℝ => (a : ℂ) ^ 6 * u a) =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
  have h1 : u =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := hu.tendsto.isBigO_one ℂ
  have h2 : (fun a : ℝ => (a : ℂ) ^ 6) =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) :=
    isBigO_refl _ _
  simpa using h2.mul h1

/-- A locally bounded factor preserves the `O(a^6)` class. -/
lemma isBigO_pow_six_mul_left (u : ℝ → ℂ) (hu : ContinuousAt u 0)
    (f : ℝ → ℂ) (hf : f =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6)) :
    (fun a : ℝ => u a * f a) =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
  have h1 : u =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := hu.tendsto.isBigO_one ℂ
  simpa [one_mul] using h1.mul hf

/-- **The leftover of one recurrence step is `a^6` times an explicit polynomial.** -/
lemma psTrunc_step (j : ℕ) (a : ℝ) :
    (cubicT a : ℂ) * psTrunc (j + 2) a - (cubicS a : ℂ) * psTrunc (j + 1) a +
        (cubicD a : ℂ) * psTrunc j a - psTrunc (j + 3) a =
      (a : ℂ) ^ 6 *
        (-(psA j : ℂ) * (a : ℂ) ^ 2 + 3 * (psA j : ℂ) - (psB j : ℂ) * (a : ℂ) ^ 4 +
          3 * (psB j : ℂ) * (a : ℂ) ^ 2 - 3 * (psB j : ℂ) + (psB (j + 1) : ℂ) +
          (psB (j + 2) : ℂ) - (psC j : ℂ) * (a : ℂ) ^ 6 +
          3 * (psC j : ℂ) * (a : ℂ) ^ 4 - 3 * (psC j : ℂ) * (a : ℂ) ^ 2 + (psC j : ℂ) +
          (psC (j + 1) : ℂ) * (a : ℂ) ^ 2 + (psC (j + 2) : ℂ) * (a : ℂ) ^ 2 +
          (psC (j + 2) : ℂ)) := by
  rw [psTrunc, psTrunc, psTrunc, psTrunc]
  rw [psA_step, psB_step, psC_step]
  simp only [cubicT, cubicS, cubicD]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **Truncation of the cubic power sums.** For every `k`,
`p_k(a) = A_k + B_k a² + C_k a⁴ + O(a^6)`. -/
theorem cubicPowerSum_sub_psTrunc_isBigO (k : ℕ) :
    (fun a : ℝ => cubicPowerSum a k - psTrunc k a) =O[𝓝 (0 : ℝ)]
      (fun a : ℝ => (a : ℂ) ^ 6) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · -- k = 0
      have : (fun a : ℝ => cubicPowerSum a 0 - psTrunc 0 a) = fun _ => 0 := by
        funext a
        simp [cubicPowerSum, psTrunc, psA, psB, psC]
      rw [this]
      exact isBigO_zero _ _
    · -- k = 1
      have : (fun a : ℝ => cubicPowerSum a 1 - psTrunc 1 a) = fun _ => 0 := by
        funext a
        simp [cubicPowerSum, psTrunc, psA, psB, psC, cubicT]
        push_cast
        ring
      rw [this]
      exact isBigO_zero _ _
    · -- k = 2
      have hfun : (fun a : ℝ => cubicPowerSum a 2 - psTrunc 2 a) =
          fun a : ℝ => (a : ℂ) ^ 6 * ((2 : ℂ) + (a : ℂ) ^ 2) := by
        funext a
        simp only [cubicPowerSum, psTrunc, psA, psB, psC, cubicT, cubicS]
        push_cast
        ring
      rw [hfun]
      apply isBigO_pow_six_mul
      fun_prop
    · -- k = j+3
      change (fun a : ℝ => cubicPowerSum a (j + 3) - psTrunc (j + 3) a) =O[𝓝 (0 : ℝ)]
        (fun a : ℝ => (a : ℂ) ^ 6)
      have hT : (fun a : ℝ => (cubicT a : ℂ)) =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := by
        have hc : ContinuousAt (fun a : ℝ => (cubicT a : ℂ)) 0 := by
          unfold cubicT
          fun_prop
        exact hc.tendsto.isBigO_one ℂ
      have hS : (fun a : ℝ => (cubicS a : ℂ)) =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := by
        have hc : ContinuousAt (fun a : ℝ => (cubicS a : ℂ)) 0 := by
          unfold cubicS
          fun_prop
        exact hc.tendsto.isBigO_one ℂ
      have hD : (fun a : ℝ => (cubicD a : ℂ)) =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := by
        have hc : ContinuousAt (fun a : ℝ => (cubicD a : ℂ)) 0 := by
          unfold cubicD
          fun_prop
        exact hc.tendsto.isBigO_one ℂ
      have h1 : (fun a : ℝ => (cubicT a : ℂ) * (cubicPowerSum a (j + 2) - psTrunc (j + 2) a))
          =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) :=
        by simpa only [one_mul] using hT.mul (ih (j + 2) (by omega))
      have h2 : (fun a : ℝ => (cubicS a : ℂ) * (cubicPowerSum a (j + 1) - psTrunc (j + 1) a))
          =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) :=
        by simpa only [one_mul] using hS.mul (ih (j + 1) (by omega))
      have h3 : (fun a : ℝ => (cubicD a : ℂ) * (cubicPowerSum a j - psTrunc j a))
          =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) :=
        by simpa only [one_mul] using hD.mul (ih j (by omega))
      have hleft : (fun a : ℝ =>
          (cubicT a : ℂ) * psTrunc (j + 2) a - (cubicS a : ℂ) * psTrunc (j + 1) a +
            (cubicD a : ℂ) * psTrunc j a - psTrunc (j + 3) a)
          =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
        have hpoly : ContinuousAt
            (fun a : ℝ => (-(psA j : ℂ) * (a : ℂ) ^ 2 + 3 * (psA j : ℂ) -
              (psB j : ℂ) * (a : ℂ) ^ 4 + 3 * (psB j : ℂ) * (a : ℂ) ^ 2 -
              3 * (psB j : ℂ) + (psB (j + 1) : ℂ) + (psB (j + 2) : ℂ) -
              (psC j : ℂ) * (a : ℂ) ^ 6 + 3 * (psC j : ℂ) * (a : ℂ) ^ 4 -
              3 * (psC j : ℂ) * (a : ℂ) ^ 2 + (psC j : ℂ) +
              (psC (j + 1) : ℂ) * (a : ℂ) ^ 2 + (psC (j + 2) : ℂ) * (a : ℂ) ^ 2 +
              (psC (j + 2) : ℂ))) 0 := by fun_prop
        have := isBigO_pow_six_mul _ hpoly
        simpa only [psTrunc_step j] using this
      have hsum : (fun a : ℝ => (cubicT a : ℂ) * (cubicPowerSum a (j + 2) - psTrunc (j + 2) a)
            - (cubicS a : ℂ) * (cubicPowerSum a (j + 1) - psTrunc (j + 1) a)
            + (cubicD a : ℂ) * (cubicPowerSum a j - psTrunc j a)
            + ((cubicT a : ℂ) * psTrunc (j + 2) a - (cubicS a : ℂ) * psTrunc (j + 1) a
              + (cubicD a : ℂ) * psTrunc j a - psTrunc (j + 3) a))
          =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) :=
        ((h1.sub h2).add h3).add hleft
      refine (Filter.EventuallyEq.isBigO ?_).trans hsum
      filter_upwards with a
      rw [show cubicPowerSum a (j + 3) =
        (cubicT a : ℂ) * cubicPowerSum a (j + 2) - (cubicS a : ℂ) * cubicPowerSum a (j + 1) +
          (cubicD a : ℂ) * cubicPowerSum a j from rfl]
      ring

/-- **The fourth-order expansion of `p_(n+1)` at even `n`.** -/
theorem cubicPowerSum_isBigO_four {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (fun a : ℝ => cubicPowerSum a (n + 1) -
        ((4 * (n + 1) * (-1 : ℝ) ^ (n / 2) : ℝ) : ℂ) * (a : ℂ) ^ 4)
      =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
  obtain ⟨m, hm⟩ := hn
  subst hm
  have h2 : m + m = 2 * m := by ring
  rw [h2]
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  have hm1 : 1 ≤ m := by omega
  have hps := cubicPowerSum_sub_psTrunc_isBigO (2 * m + 1)
  have hA : psA (2 * m + 1) = 0 := psA_odd m
  have hB : psB (2 * m + 1) = 0 := psB_odd m hm1
  have hC : psC (2 * m + 1) = 4 * (2 * m + 1) * (-1 : ℝ) ^ m := by
    have h := psC_odd m
    rcases m with _ | m
    · omega
    · simpa only [if_neg (by omega : ¬ (m + 1 = 0))] using h
  have htr : (fun a : ℝ => psTrunc (2 * m + 1) a) =
      fun a : ℝ => ((4 * (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) * (a : ℂ) ^ 4 := by
    funext a
    simp only [psTrunc, hA, hB, hC]
    push_cast
    ring
  have hfun : (fun a : ℝ => cubicPowerSum a (2 * m + 1) - psTrunc (2 * m + 1) a) =
      fun a : ℝ => cubicPowerSum a (2 * m + 1) -
        ((4 * (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) * (a : ℂ) ^ 4 := by
    funext a
    rw [show psTrunc (2 * m + 1) a =
      ((4 * (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) * (a : ℂ) ^ 4 from congrFun htr a]
  rw [hfun] at hps
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hps


/-! ### The expansion of `Q_n(i, ·)` -/

/-- **The small-`a` expansion of the `ζ = i` evaluation.** For even `n ≥ 2`,
`Q_n(i,a) = 4(n+1) i a^4 + O(a^6)`. -/
theorem isingPolynomial_eval_I_isBigO_four {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (fun a : ℝ => (isingPolynomial (torusEdges 1 n a)).eval Complex.I -
        ((4 * (n + 1) : ℝ) : ℂ) * Complex.I * (a : ℂ) ^ 4)
      =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
  have hp := cubicPowerSum_isBigO_four hn hn2
  have hd : (fun a : ℝ => (cubicLittleD a : ℂ) ^ (n + 1)) =O[𝓝 (0 : ℝ)]
      (fun a : ℝ => (a : ℂ) ^ 6) := by
    apply IsBigO.of_bound 1
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with a ha
    have ha1 : |a| < 1 := by simpa [Real.dist_eq, abs_lt] using ha
    have ha2 : a ^ 2 < 1 := by
      have h := sq_abs a
      nlinarith [abs_nonneg a]
    have hD : 0 ≤ cubicLittleD a := by
      unfold cubicLittleD
      have : 0 ≤ 1 - a ^ 2 := by linarith
      positivity
    have hda : ‖(cubicLittleD a : ℂ)‖ ≤ |a| ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
      unfold cubicLittleD
      rw [sq_abs]
      nlinarith [sq_nonneg (a ^ 2)]
    have hpow : ‖(cubicLittleD a : ℂ) ^ (n + 1)‖ ≤ |a| ^ (2 * (n + 1)) := by
      rw [norm_pow]
      calc ‖(cubicLittleD a : ℂ)‖ ^ (n + 1) ≤ (|a| ^ 2) ^ (n + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hda _
        _ = |a| ^ (2 * (n + 1)) := by rw [pow_mul]
    have hle : |a| ^ (2 * (n + 1)) ≤ |a| ^ 6 := by
      have h0 : 0 ≤ |a| := abs_nonneg a
      have h1 : |a| ≤ 1 := le_of_lt ha1
      rw [show 2 * (n + 1) = 6 + (2 * (n + 1) - 6) by omega, pow_add]
      calc |a| ^ 6 * |a| ^ (2 * (n + 1) - 6) ≤ |a| ^ 6 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_one₀ h0 h1
        _ = |a| ^ 6 := by ring
    calc ‖(cubicLittleD a : ℂ) ^ (n + 1)‖ ≤ |a| ^ (2 * (n + 1)) := hpow
      _ ≤ |a| ^ 6 := hle
      _ = 1 * ‖(a : ℂ) ^ 6‖ := by
          rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
  have hsum : (fun a : ℝ => cubicPowerSum a (n + 1) + (cubicLittleD a : ℂ) ^ (n + 1) -
      ((4 * (n + 1) * (-1 : ℝ) ^ (n / 2) : ℝ) : ℂ) * (a : ℂ) ^ 4)
      =O[𝓝 (0 : ℝ)] (fun a : ℝ => (a : ℂ) ^ 6) := by
    simpa only [sub_add_eq_add_sub] using hp.add hd
  have hmul := hsum.const_mul_left ((Complex.I : ℂ) ^ (n + 1))
  have hcoef : (Complex.I : ℂ) ^ (n + 1) * ((-1 : ℝ) ^ (n / 2) : ℂ) = Complex.I := by
    obtain ⟨m, rfl⟩ := hn
    rw [show m + m = 2 * m by ring, show (2 * m) / 2 = m by omega]
    have hIm : (Complex.I : ℂ) ^ (2 * m) = (-1 : ℂ) ^ m := by
      rw [pow_mul, Complex.I_sq]
    have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = 2 * m by ring, pow_mul]
      norm_num
    rw [pow_succ, hIm]
    push_cast
    rw [show (-1 : ℂ) ^ m * Complex.I * (-1 : ℂ) ^ m = Complex.I * ((-1 : ℂ) ^ m) ^ 2 by ring,
      hsq, mul_one]
  refine (hmul.congr_left ?_).trans (isBigO_refl _ _)
  · intro a
    rw [isingPolynomial_eval_I_eq_roots, cubicPowerSum_eq_rootPowerSum]
    have hcoef' : (Complex.I : ℂ) ^ (n + 1) *
        ((4 * (n + 1) * (-1 : ℝ) ^ (n / 2) : ℝ) : ℂ) =
        ((4 * (n + 1) : ℝ) : ℂ) * Complex.I := by
      calc (Complex.I : ℂ) ^ (n + 1) * ((4 * (n + 1) * (-1 : ℝ) ^ (n / 2) : ℝ) : ℂ)
          = ((4 * (n + 1) : ℝ) : ℂ) *
              ((Complex.I : ℂ) ^ (n + 1) * ((-1 : ℝ) ^ (n / 2) : ℂ)) := by
            push_cast; ring
        _ = ((4 * (n + 1) : ℝ) : ℂ) * Complex.I := by rw [hcoef]
    rw [← hcoef']
    ring

/-! ### The second-order Taylor bound around `ζ = i` -/

/-- **Splitting the first two terms from a finite sum.** -/
lemma sum_range_sub_first_two (f : ℕ → ℂ) {d : ℕ} (hd : 2 ≤ d) :
    (∑ k ∈ Finset.range (d + 1), f k) - f 0 - f 1 = ∑ k ∈ Finset.range (d - 1), f (k + 2) := by
  rw [Finset.sum_range_succ']
  rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.add_assoc, Nat.add_sub_cancel]
  ring

/-- **Second-order Taylor bound for a complex polynomial.** For `‖w‖ ≤ 1`, the quadratic
remainder of `p` at `z` is bounded by `‖w‖²` times the sum of the norms of the Taylor coefficients
from order two. -/
lemma taylor_remainder_bound (p : Polynomial ℂ) {d : ℕ} (hd : p.natDegree ≤ d) (hd2 : 2 ≤ d)
    (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖p.eval (z + w) - p.eval z - p.derivative.eval z * w‖ ≤
      (∑ k ∈ Finset.range (d - 1), ‖(Polynomial.taylor z p).coeff (k + 2)‖) * ‖w‖ ^ 2 := by
  have hdeg : (Polynomial.taylor z p).natDegree ≤ d := by
    rw [Polynomial.natDegree_taylor]; exact hd
  have hEq : (Polynomial.taylor z p).eval w - (Polynomial.taylor z p).coeff 0 -
      (Polynomial.taylor z p).coeff 1 * w =
      ∑ k ∈ Finset.range (d - 1), (Polynomial.taylor z p).coeff (k + 2) * w ^ (k + 2) := by
    conv_lhs => rw [Polynomial.eval_eq_sum_range' (by omega : (Polynomial.taylor z p).natDegree < d + 1) w]
    have h := sum_range_sub_first_two (fun k => (Polynomial.taylor z p).coeff k * w ^ k) hd2
    simpa only [pow_zero, pow_one, mul_one] using h
  rw [show p.eval (z + w) = (Polynomial.taylor z p).eval w by
    rw [Polynomial.taylor_eval]; ring_nf]
  rw [← Polynomial.taylor_coeff_zero (r := z) (f := p), ← Polynomial.taylor_coeff_one (r := z) (f := p)]
  rw [hEq]
  calc ‖∑ k ∈ Finset.range (d - 1), (Polynomial.taylor z p).coeff (k + 2) * w ^ (k + 2)‖
      ≤ ∑ k ∈ Finset.range (d - 1), ‖(Polynomial.taylor z p).coeff (k + 2) * w ^ (k + 2)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (d - 1), ‖(Polynomial.taylor z p).coeff (k + 2)‖ * ‖w‖ ^ (k + 2) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range (d - 1), ‖(Polynomial.taylor z p).coeff (k + 2)‖ * ‖w‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖w‖ ^ (k + 2) = ‖w‖ ^ 2 * ‖w‖ ^ k := by ring
          _ ≤ ‖w‖ ^ 2 * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_one₀ (norm_nonneg _) hw
          _ = ‖w‖ ^ 2 := by ring
    _ = (∑ k ∈ Finset.range (d - 1), ‖(Polynomial.taylor z p).coeff (k + 2)‖) * ‖w‖ ^ 2 := by
        rw [Finset.sum_mul]

/-- The Taylor coefficient of `Q_n(·,a)` at `i` is continuous in the coupling. -/
lemma continuous_taylor_coeff (n k : ℕ) :
    Continuous (fun a : ℝ =>
      (Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff k) := by
  have hcoeff : ∀ a : ℝ,
      (Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff k =
        Polynomial.eval Complex.I
          ((Polynomial.hasseDeriv k) (isingPolynomial (torusEdges 1 n a))) := by
    intro a
    rw [Polynomial.taylor_coeff]
  simp_rw [hcoeff]
  have hdeg : ∀ a : ℝ,
      ((Polynomial.hasseDeriv k) (isingPolynomial (torusEdges 1 n a))).natDegree <
        2 * (n + 1) + 1 := by
    intro a
    have h1 : ((Polynomial.hasseDeriv k) (isingPolynomial (torusEdges 1 n a))).natDegree ≤
        (isingPolynomial (torusEdges 1 n a)).natDegree :=
      (Polynomial.natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)
    have h2 : (isingPolynomial (torusEdges 1 n a)).natDegree =
        Fintype.card (Fin (1 + 1) × Fin (n + 1)) := isingPolynomial_natDegree _
    rw [h2] at h1
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    omega
  simp_rw [fun a => Polynomial.eval_eq_sum_range' (hdeg a) Complex.I]
  apply continuous_finsetSum
  intro j _
  have hc : ∀ a : ℝ,
      ((Polynomial.hasseDeriv k) (isingPolynomial (torusEdges 1 n a))).coeff j =
        ((j + k).choose k : ℂ) * (isingPolynomial (torusEdges 1 n a)).coeff (j + k) := by
    intro a
    rw [Polynomial.hasseDeriv_coeff]
  simp_rw [hc]
  exact (continuous_const.mul (continuous_isingPolynomial_coeff_torusEdges 1 n (j + k))).mul
    continuous_const

/-- The sum of the Taylor coefficient norms is continuous in the coupling. -/
lemma continuous_taylor_norm_sum (n : ℕ) :
    Continuous (fun a : ℝ => ∑ k ∈ Finset.range (2 * n + 1),
      ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff (k + 2)‖) := by
  apply continuous_finsetSum
  intro k _
  exact (continuous_taylor_coeff n (k + 2)).norm

/-- **Uniform second-order Taylor bound near `a = 0`.** -/
lemma eventually_taylor_bound (n : ℕ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖(isingPolynomial (torusEdges 1 n a)).eval (Complex.I + w) -
          (isingPolynomial (torusEdges 1 n a)).eval Complex.I -
          (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I * w‖ ≤
        ((∑ k ∈ Finset.range (2 * n + 1),
          ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖) + 1) *
          ‖w‖ ^ 2 := by
  set B : ℝ := (∑ k ∈ Finset.range (2 * n + 1),
    ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖) + 1 with hB
  have hcont := continuous_taylor_norm_sum n
  have hBpos : 0 < B := by
    rw [hB]
    have : 0 ≤ ∑ k ∈ Finset.range (2 * n + 1),
        ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ),
      (∑ k ∈ Finset.range (2 * n + 1),
        ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff (k + 2)‖) < B := by
    have hlt : (∑ k ∈ Finset.range (2 * n + 1),
        ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖) < B := by
      rw [hB]; linarith
    exact hcont.continuousAt.tendsto.eventually (Iio_mem_nhds hlt)
  filter_upwards [hev] with a ha
  intro w hw
  have hd : (isingPolynomial (torusEdges 1 n a)).natDegree ≤ 2 * (n + 1) := by
    rw [isingPolynomial_natDegree]
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hmain := taylor_remainder_bound (p := isingPolynomial (torusEdges 1 n a)) hd
    (by omega : 2 ≤ 2 * (n + 1)) Complex.I w hw
  have hsum_eq : (∑ k ∈ Finset.range (2 * (n + 1) - 1),
      ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff (k + 2)‖) =
      ∑ k ∈ Finset.range (2 * n + 1),
        ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff (k + 2)‖ := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  rw [hsum_eq] at hmain
  refine hmain.trans ?_
  exact mul_le_mul_of_nonneg_right (le_of_lt ha) (by positivity)


/-! ### A general Rouché theorem

`LeeYangRouche.polynomial_rouche` requires the comparison polynomial `f` to be monic and
`deg g < deg f`. For the displacement argument neither hypothesis is available: the comparison is
a *linear* polynomial and the perturbation has the full degree. The obstacle is only bookkeeping:
the argument-principle count `circleIntegral_derivative_div_eval` is stated for monic polynomials.
Scaling by the inverse leading coefficient preserves both the logarithmic derivative and the roots,
so the count extends to every nonzero polynomial, and the homotopy proof of Rouché then needs no
degree hypothesis. -/

/-- **Argument-principle count for a nonzero polynomial.** -/
lemma circleIntegral_derivative_div_eval_of_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hno : ∀ r ∈ p.roots, r ∉ Metric.sphere c R) :
    (∮ z in C(c, R), p.derivative.eval z / p.eval z)
      = 2 * Real.pi * Complex.I *
        ((p.roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) := by
  set a := p.leadingCoeff with ha_def
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hq_monic : (Polynomial.C a⁻¹ * p).Monic := by
    rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hp
  have hq_roots : (Polynomial.C a⁻¹ * p).roots = p.roots :=
    Polynomial.roots_C_mul p (inv_ne_zero ha)
  have hno' : ∀ r ∈ (Polynomial.C a⁻¹ * p).roots, r ∉ Metric.sphere c R := by
    rw [hq_roots]; exact hno
  have h := circleIntegral_derivative_div_eval hq_monic hR hno'
  rw [hq_roots] at h
  have hcongr : (∮ z in C(c, R), p.derivative.eval z / p.eval z) =
      ∮ z in C(c, R),
        (Polynomial.C a⁻¹ * p).derivative.eval z / (Polynomial.C a⁻¹ * p).eval z := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    have hpz : p.eval z ≠ 0 := by
      intro h0
      apply hno z ?_ hz
      rw [Polynomial.mem_roots hp]
      simpa [Polynomial.IsRoot] using h0
    simp only [Polynomial.derivative_C_mul, Polynomial.eval_C_mul]
    field_simp [ha]
  rw [hcongr, h]

/-- **Rouché's theorem without degree restrictions.** If `f` is nonzero, `f + g` is nonzero, and
`‖g‖ < ‖f‖` on the circle `C(c,R)`, then `f` and `f+g` have the same number of roots in the open
disk, with multiplicity. -/
theorem polynomial_rouche_general {f g : Polynomial ℂ} (_hf : f ≠ 0)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g.eval z‖ < ‖f.eval z‖) :
    (f.roots.filter (fun r => r ∈ Metric.ball c R)).card
      = ((f + g).roots.filter (fun r => r ∈ Metric.ball c R)).card := by
  set P : ℝ → Polynomial ℂ := fun t => f + Polynomial.C (t : ℂ) * g with hP
  have hPne : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ 0 := by
    intro t ht hzero
    have hz : circleMap c R 0 ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le 0
    have hne := eval_add_C_mul_ne_zero (f := f) (g := g) ht (hbound _ hz)
    exact hne (by simpa [P] using congrArg (fun q : Polynomial ℂ => q.eval (circleMap c R 0)) hzero)
  have hno : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (P t).roots, r ∉ Metric.sphere c R := by
    intro t ht r hr hrs
    have hroot : (P t).eval r = 0 := by
      have := Polynomial.isRoot_of_mem_roots hr
      simpa [Polynomial.IsRoot] using this
    exact (eval_add_C_mul_ne_zero (f := f) (g := g) ht (hbound r hrs))
      (by simpa [P, Polynomial.eval_add, Polynomial.eval_mul] using hroot)
  have hcount : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z)
        = 2 * Real.pi * Complex.I *
          (((P t).roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) :=
    fun t ht => circleIntegral_derivative_div_eval_of_ne_zero (hPne t ht) hR (hno t ht)
  let N : ℝ → ℕ := fun t => ((P t).roots.filter (fun r => r ∈ Metric.ball c R)).card
  let H : ℝ → ℝ := fun t =>
    ((1 / (2 * Real.pi * Complex.I)) *
      ∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z).re
  have hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun t : ℝ => (1 / (2 * Real.pi * Complex.I)) *
        ∮ z in C(c, R), (P t).derivative.eval z / (P t).eval z) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (continuousOn_circleIntegral_rouche hR hbound)
    exact Complex.continuous_re.comp_continuousOn hc
  have hHN : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = (N t : ℝ) := by
    intro t ht
    have h := hcount t ht
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hmain : (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I * (N t : ℂ)) = (N t : ℂ) := by
      field_simp [hpi, hI]
    simp only [H, N]
    rw [h]
    change ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I * ((N t : ℂ)))).re = (N t : ℝ)
    rw [hmain]
    simp
  have hconst := nat_valued_continuousOn_const hcont (fun t ht => ⟨N t, hHN t ht⟩)
  have hN : N 0 = N 1 := by
    have h0 := hHN 0 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    have h1 := hHN 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    have : (N 0 : ℝ) = (N 1 : ℝ) := by rw [← h0, ← h1]; exact hconst
    exact_mod_cast this
  simpa [N, P, Polynomial.C_1, mul_one, zero_mul] using hN

/-- **The roots of a linear polynomial in a small disk.** For `B ≠ 0`, the polynomial
`C A + C B * (X - C i)` has exactly one zero in the disk centred at `i - A/B`. -/
lemma linear_roots_filter_ball (A B i : ℂ) (hB : B ≠ 0) {r : ℝ} (hr : 0 < r) :
    ((Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C i)).roots.filter
        (fun z => z ∈ Metric.ball (i - A / B) r)).card = 1 := by
  have hpoly : Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C i) =
      Polynomial.C B * (Polynomial.X - Polynomial.C (i - A / B)) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X]
    field_simp [hB]
    ring
  rw [hpoly, Polynomial.roots_C_mul _ hB, Polynomial.roots_X_sub_C]
  rw [Multiset.filter_singleton]
  simp [Metric.mem_ball, hr]


/-- **Final assembly of the displacement.** This is the last step of the Rouché argument: if the
approximate zero `ζ₀ = i - Q_n(i,a)/Q_ζ(i,a)` is at distance at most `5 a^4` from `i`, has real
part at most `-a^4`, and a genuine zero lies in the disk of radius `a^5` around `ζ₀`, then that
zero is within `1/10` of `i` and has negative real part. -/
lemma displacement_of_root_in_disk {n : ℕ} {a ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hζ₀_norm : ‖(Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
        (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I) - Complex.I‖ ≤ 5 * a ^ 4)
    (hζ₀_re : (Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
        (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I).re ≤ -a ^ 4)
    (hroot : ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ‖ζ - (Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
        (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I)‖ < a ^ 5)
    (h4 : 6 * a ^ 4 < ρ) :
    ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ‖ζ - Complex.I‖ < ρ ∧ ζ.re < 0 := by
  set ζ₀ : ℂ := Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
    (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I with hζ₀
  have hζ₀_norm' : ‖ζ₀ - Complex.I‖ ≤ 5 * a ^ 4 := hζ₀_norm
  have hζ₀_re' : ζ₀.re ≤ -a ^ 4 := hζ₀_re
  have hroot' : ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ‖ζ - ζ₀‖ < a ^ 5 := hroot
  obtain ⟨ζ, hζroot, hζdist⟩ := hroot'
  refine ⟨ζ, hζroot, ?_, ?_⟩
  · have htri : ‖ζ - Complex.I‖ ≤ ‖ζ - ζ₀‖ + ‖ζ₀ - Complex.I‖ := by
      rw [show ζ - Complex.I = (ζ - ζ₀) + (ζ₀ - Complex.I) by ring]
      exact norm_add_le _ _
    calc ‖ζ - Complex.I‖ ≤ ‖ζ - ζ₀‖ + ‖ζ₀ - Complex.I‖ := htri
      _ < a ^ 5 + 5 * a ^ 4 := by linarith [hζdist, hζ₀_norm']
      _ < ρ := by nlinarith [pow_pos ha 4, pow_pos ha 5, h4]
  · have hre : ζ.re ≤ ζ₀.re + ‖ζ - ζ₀‖ := by
      have hsub : (ζ - ζ₀).re = ζ.re - ζ₀.re := Complex.sub_re ζ ζ₀
      have hnorm : (ζ - ζ₀).re ≤ ‖ζ - ζ₀‖ := Complex.re_le_norm (ζ - ζ₀)
      linarith
    nlinarith [hre, hζ₀_re', hζdist, pow_pos ha 4, pow_pos ha 5, ha1]


/-! ### The scalar bounds for the approximate zero -/

/-- **The derivative of `Q_n(·,0)` at `i`.** For even `n`,
`Q_n'(i,0) = 2(n+1) i`. -/
lemma derivative_eval_I_zero_of_even {n : ℕ} (hn : Even n) :
    (isingPolynomial (torusEdges 1 n 0)).derivative.eval Complex.I =
      ((2 * (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [isingPolynomial_torusEdges_zero]
  have hderiv : Polynomial.derivative (1 + Polynomial.X ^ (2 * (n + 1)) : Polynomial ℂ) =
      Polynomial.C ((2 * (n + 1) : ℂ)) * Polynomial.X ^ (2 * (n + 1) - 1) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_pow]
    simp
  rw [hderiv]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hI : (Complex.I : ℂ) ^ (2 * (n + 1) - 1) = Complex.I := by
    obtain ⟨m, rfl⟩ := hn
    rw [show 2 * (m + m + 1) - 1 = 2 * (2 * m) + 1 by omega]
    rw [pow_succ, pow_mul, Complex.I_sq]
    rw [show ((-1 : ℂ)) ^ (2 * m) = 1 by rw [pow_mul]; norm_num]
    ring
  rw [hI]
  push_cast
  ring

/-- **Continuity of `a ↦ Q_ζ(i,a)` at `a = 0`.** -/
lemma tendsto_derivative_eval_I (n : ℕ) :
    Tendsto (fun a : ℝ => (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I)
      (𝓝 (0 : ℝ)) (𝓝 ((isingPolynomial (torusEdges 1 n 0)).derivative.eval Complex.I)) := by
  have h := (continuous_taylor_coeff n 1).continuousAt (x := (0 : ℝ))
  have hfun :
      (fun a : ℝ => (Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n a))).coeff 1) =
        fun a : ℝ => (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I := by
    funext a
    rw [Polynomial.taylor_coeff_one]
  rw [hfun] at h
  simpa using h.tendsto

/-- **Scalar bounds for `ζ₀ = i - Q_n(i,a)/Q_ζ(i,a)`.** For even `n ≥ 2` and small `a > 0`, the
derivative `Q_ζ(i,a)` is nonzero, `‖ζ₀ - i‖ ≤ 5 a^4`, and `Re ζ₀ ≤ -a^4`. -/
theorem eventually_zeta0_bounds {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I ≠ 0 ∧
      ((n : ℝ) + 1 ≤ ‖(isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I‖) ∧
      ‖(Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
          (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I) - Complex.I‖ ≤ 5 * a ^ 4 ∧
      (Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
          (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I).re ≤ -a ^ 4 := by
  obtain ⟨K, hKpos, hExp⟩ := isBigO_iff'.mp (isingPolynomial_eval_I_isBigO_four hn hn2)
  have hc8pos : 0 < ‖((2 * (n + 1) : ℝ) : ℂ) * Complex.I‖ / 8 := by
    have h : ‖((2 * (n + 1) : ℝ) : ℂ) * Complex.I‖ = 2 * ((n : ℝ) + 1) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [h]
    positivity
  have hDerivLim := (tendsto_derivative_eval_I n).eventually
    (Metric.closedBall_mem_nhds ((isingPolynomial (torusEdges 1 n 0)).derivative.eval Complex.I)
      (ε := ‖((2 * (n + 1) : ℝ) : ℂ) * Complex.I‖ / 8) hc8pos)
  have hDerivClose : ∀ᶠ a in 𝓝 (0 : ℝ),
      ‖(isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I -
        ((2 * (n + 1) : ℝ) : ℂ) * Complex.I‖ ≤
        ‖((2 * (n + 1) : ℝ) : ℂ) * Complex.I‖ / 8 := by
    have h := hDerivLim
    rw [derivative_eval_I_zero_of_even hn] at h
    filter_upwards [h] with a ha
    rwa [dist_eq_norm] at ha
  have hsmall1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hsmall2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), K * a ^ 2 ≤ (n + 1) := by
    have hpos : 0 < Real.sqrt ((n + 1) / K) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) hKpos)
    have hmem : Set.Iio (Real.sqrt ((n + 1) / K)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hpos
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < Real.sqrt ((n + 1) / K) :=
      nhdsWithin_le_nhds hmem
    filter_upwards [hev, self_mem_nhdsWithin] with a ha ha0
    have ha0' : (0 : ℝ) < a := ha0
    have hsq : a ^ 2 < (n + 1) / K := by
      have h2 : a ^ 2 < (Real.sqrt ((n + 1) / K)) ^ 2 := by
        nlinarith [Real.sq_sqrt (le_of_lt (div_pos (by positivity) hKpos)), le_of_lt ha0', ha]
      rwa [Real.sq_sqrt (le_of_lt (div_pos (by positivity) hKpos))] at h2
    rw [mul_comm]
    exact (le_div_iff₀ hKpos).mp (le_of_lt hsq)
  filter_upwards [hExp.filter_mono nhdsWithin_le_nhds,
    hDerivClose.filter_mono nhdsWithin_le_nhds, hsmall1, hsmall2, self_mem_nhdsWithin]
    with a hExp_a hDeriv_a ha1 ha2 ha_pos
  have ha_pos' : (0 : ℝ) < a := ha_pos
  set c : ℂ := ((2 * (n + 1) : ℝ) : ℂ) * Complex.I with hc
  set A : ℂ := (isingPolynomial (torusEdges 1 n a)).eval Complex.I with hA
  set B : ℂ := (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I with hB
  have hc_ne : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (by rw [Complex.ofReal_ne_zero]; positivity) Complex.I_ne_zero
  have hc_norm : ‖c‖ = 2 * ((n : ℝ) + 1) := by
    rw [hc, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hB_bound : 7 * ((n : ℝ) + 1) / 4 ≤ ‖B‖ := by
    have h1 : ‖c‖ - ‖B‖ ≤ ‖c - B‖ := norm_sub_norm_le c B
    have h2 : ‖c - B‖ ≤ ‖c‖ / 8 := by rw [norm_sub_rev]; exact hDeriv_a
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    linarith [hc_norm]
  have hB_pos : 0 < ‖B‖ := lt_of_lt_of_le (by positivity) hB_bound
  have hB_ne : B ≠ 0 := norm_pos_iff.mp hB_pos
  set r : ℂ := A - 2 * c * (a : ℂ) ^ 4 with hr
  have hA_eq : A = 2 * c * (a : ℂ) ^ 4 + r := by rw [hr]; ring
  have hr_bound : ‖r‖ ≤ K * a ^ 6 := by
    have hc2 : 2 * c = ((4 * (n + 1) : ℝ) : ℂ) * Complex.I := by rw [hc]; push_cast; ring
    have h1 : A - ((4 * (n + 1) : ℝ) : ℂ) * Complex.I * (a : ℂ) ^ 4 = r := by rw [hr, hc2]
    rw [← h1]
    simpa [hA, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha_pos'] using hExp_a
  have hA_bound : ‖A‖ ≤ 5 * ((n : ℝ) + 1) * a ^ 4 := by
    rw [hA_eq]
    calc ‖2 * c * (a : ℂ) ^ 4 + r‖ ≤ ‖2 * c * (a : ℂ) ^ 4‖ + ‖r‖ := norm_add_le _ _
      _ = 4 * ((n : ℝ) + 1) * a ^ 4 + ‖r‖ := by
          rw [show ‖2 * c * (a : ℂ) ^ 4‖ = ‖2 * c‖ * ‖(a : ℂ) ^ 4‖ by rw [norm_mul],
            norm_mul, hc_norm, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ha_pos']
          have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2n]
          ring
      _ ≤ 4 * ((n : ℝ) + 1) * a ^ 4 + K * a ^ 6 := by linarith [hr_bound]
      _ ≤ 5 * ((n : ℝ) + 1) * a ^ 4 := by
          have hK : K * a ^ 6 ≤ ((n : ℝ) + 1) * a ^ 4 := by
            have h2' : K * a ^ 2 ≤ ((n : ℝ) + 1) := by exact_mod_cast ha2
            calc K * a ^ 6 = (K * a ^ 2) * a ^ 4 := by ring
              _ ≤ ((n : ℝ) + 1) * a ^ 4 := by gcongr
          linarith
  have hnorm_bound : ‖A / B‖ ≤ 5 * a ^ 4 := by
    rw [norm_div, div_le_iff₀ hB_pos]
    calc ‖A‖ ≤ 5 * ((n : ℝ) + 1) * a ^ 4 := hA_bound
      _ = 5 * a ^ 4 * ((n : ℝ) + 1) := by ring
      _ ≤ 5 * a ^ 4 * ‖B‖ := by gcongr; linarith
  have hδ_eq : c / B - 1 = (c - B) / B := by
    rw [sub_div, div_self hB_ne]
  have hδ_bound : ‖c / B - 1‖ ≤ 1 / 7 := by
    rw [hδ_eq, norm_div, div_le_iff₀ hB_pos]
    have hcB : ‖c - B‖ ≤ ‖c‖ / 8 := by rw [norm_sub_rev]; exact hDeriv_a
    nlinarith [norm_nonneg c, norm_nonneg B, hcB, hc_norm]
  have hcB_re : 6 / 7 ≤ (c / B).re := by
    have h1 : c / B = 1 + (c - B) / B := by
      rw [← hδ_eq]
      ring
    have h2 : |((c - B) / B).re| ≤ 1 / 7 := by
      have h3 : (c - B) / B = c / B - 1 := by rw [hδ_eq]
      rw [h3]
      exact (Complex.abs_re_le_norm _).trans hδ_bound
    rw [h1]
    simp only [Complex.add_re, Complex.one_re]
    linarith [abs_le.mp h2]
  have hAB_eq : A / B = 2 * (a : ℂ) ^ 4 * (c / B) + r / B := by
    rw [hA_eq, add_div]
    exact congrArg (· + r / B) (by ring)
  have hrB_bound : ‖r / B‖ ≤ (4 / 7) * a ^ 4 := by
    rw [norm_div, div_le_iff₀ hB_pos]
    calc ‖r‖ ≤ K * a ^ 6 := hr_bound
      _ ≤ ((n : ℝ) + 1) * a ^ 4 := by
          have hK : K * a ^ 2 ≤ ((n : ℝ) + 1) := by exact_mod_cast ha2
          calc K * a ^ 6 = (K * a ^ 2) * a ^ 4 := by ring
            _ ≤ ((n : ℝ) + 1) * a ^ 4 := by gcongr
      _ = (4 / 7) * a ^ 4 * (7 * ((n : ℝ) + 1) / 4) := by ring
      _ ≤ (4 / 7) * a ^ 4 * ‖B‖ := by gcongr
  constructor
  · rw [hB]
    exact hB_ne
  constructor
  · rw [hB]
    linarith [hB_bound]
  constructor
  · rw [show (Complex.I - A / B) - Complex.I = -(A / B) by ring, norm_neg]
    exact hnorm_bound
  · have hre_eq : (Complex.I - A / B).re = -(A / B).re := by
      rw [show Complex.I - A / B = Complex.I + (-(A / B)) by ring, Complex.add_re,
        Complex.I_re, Complex.neg_re]
      ring
    rw [hre_eq, hAB_eq, Complex.add_re]
    have h1 : (2 * (a : ℂ) ^ 4 * (c / B)).re = 2 * a ^ 4 * (c / B).re := by
      have hcast : (2 * (a : ℂ) ^ 4 : ℂ) = ((2 * a ^ 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1]
    have h2 : -(r / B).re ≤ ‖r / B‖ := by
      have h := Complex.abs_re_le_norm (r / B)
      linarith [abs_le.mp h |>.1]
    have h3 : a ^ 4 * (6 / 7) ≤ a ^ 4 * (c / B).re :=
      mul_le_mul_of_nonneg_left hcB_re (by positivity)
    have h4 : -(2 * a ^ 4 * (c / B).re) ≤ -(2 * a ^ 4 * (6 / 7)) := by linarith
    have h5 : -(2 * a ^ 4 * (6 / 7)) + (4 / 7) * a ^ 4 = -(8 / 7) * a ^ 4 := by ring
    have h6 : -(8 / 7) * a ^ 4 ≤ -a ^ 4 := by nlinarith [pow_pos ha_pos' 4]
    have hdist : -(2 * a ^ 4 * (c / B).re + (r / B).re) =
        -(2 * a ^ 4 * (c / B).re) - (r / B).re := by ring
    rw [hdist]
    linarith [h4, h2, hrB_bound, h6]

/-- **Existence of a zero in the disk of radius `a^5` around `ζ₀`.** This is the Rouché step of
the displacement: the torus polynomial and its linearization `L(z) = Q_n(i,a) + Q_ζ(i,a)(z-i)`
have the same number of zeros in the disk, and `L` has exactly one. -/
theorem eventually_root_in_disk {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
        ‖ζ - (Complex.I - (isingPolynomial (torusEdges 1 n a)).eval Complex.I /
          (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I)‖ < a ^ 5 := by
  set B0 : ℝ := (∑ k ∈ Finset.range (2 * n + 1),
    ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖) + 1
    with hB0
  have hB0pos : 0 < B0 := by
    rw [hB0]
    have h0 : 0 ≤ ∑ k ∈ Finset.range (2 * n + 1),
        ‖(Polynomial.taylor Complex.I (isingPolynomial (torusEdges 1 n 0))).coeff (k + 2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hTaylor : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖(isingPolynomial (torusEdges 1 n a)).eval (Complex.I + w) -
          (isingPolynomial (torusEdges 1 n a)).eval Complex.I -
          (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I * w‖ ≤
        B0 * ‖w‖ ^ 2 := by
    simpa only [hB0] using eventually_taylor_bound n
  have hZeta := eventually_zeta0_bounds hn hn2
  have hsmall1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hsmall3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 36 * B0 * a ^ 3 < (n + 1) := by
    have hpos : 0 < ((n : ℝ) + 1) / (36 * B0) := by positivity
    have hmem : Set.Iio (min 1 (((n : ℝ) + 1) / (36 * B0))) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (lt_min one_pos hpos)
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min 1 (((n : ℝ) + 1) / (36 * B0)) :=
      nhdsWithin_le_nhds hmem
    filter_upwards [hev, self_mem_nhdsWithin] with a ha ha0
    have ha0' : (0 : ℝ) < a := ha0
    have ha1 : a < 1 := lt_of_lt_of_le ha (min_le_left _ _)
    have ha2 : a < ((n : ℝ) + 1) / (36 * B0) := lt_of_lt_of_le ha (min_le_right _ _)
    have h4 : a * (36 * B0) < (n + 1) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 36 * B0)).mp ha2
    have h3 : a ^ 3 ≤ a := by nlinarith [pow_pos ha0' 2, pow_pos ha0' 3, ha1]
    nlinarith [h3, h4, ha0', hB0pos]
  have hsmall4 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 6 * a ^ 4 < 1 := by
    have hmem : Set.Iio ((1 : ℝ) / 6) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < (1 : ℝ) / 6 := nhdsWithin_le_nhds hmem
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ 4 < 1 / 6 := by
      filter_upwards [h2, self_mem_nhdsWithin] with a ha ha0
      have ha0' : (0 : ℝ) < a := ha0
      nlinarith [ha, ha0', pow_pos ha0' 1, pow_pos ha0' 2, pow_pos ha0' 3, pow_pos ha0' 4]
    filter_upwards [hev] with a ha
    linarith
  filter_upwards [hTaylor.filter_mono nhdsWithin_le_nhds, hZeta, hsmall1, hsmall3, hsmall4,
    self_mem_nhdsWithin] with a hT hZ ha1 ha3 ha4 ha_pos
  obtain ⟨hB_ne, hB_norm, hζ_norm, _hζ_re⟩ := hZ
  have ha_pos' : (0 : ℝ) < a := ha_pos
  set A : ℂ := (isingPolynomial (torusEdges 1 n a)).eval Complex.I with hA
  set B : ℂ := (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I with hB
  set ζ₀ : ℂ := Complex.I - A / B with hζ₀
  set L : Polynomial ℂ := Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C Complex.I)
    with hL
  have hL_eval : ∀ z : ℂ, L.eval z = B * (z - ζ₀) := by
    intro z
    rw [hL, hζ₀]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X]
    field_simp [hB_ne]
    ring
  have hL_poly : L = Polynomial.C B * (Polynomial.X - Polynomial.C ζ₀) := by
    apply Polynomial.funext
    intro z
    rw [hL_eval]
    simp
  have hL_ne : L ≠ 0 := by
    rw [hL_poly]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hB_ne) (Polynomial.X_sub_C_ne_zero ζ₀)
  have hR : 0 < a ^ 5 := pow_pos ha_pos' 5
  have hrouche : ∀ z ∈ Metric.sphere ζ₀ (a ^ 5),
      ‖(isingPolynomial (torusEdges 1 n a) - L).eval z‖ < ‖L.eval z‖ := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hz' : ‖z - ζ₀‖ = a ^ 5 := by simpa [dist_eq_norm] using hz
    have hzi : ‖z - Complex.I‖ ≤ 6 * a ^ 4 := by
      have htri : ‖z - Complex.I‖ ≤ ‖z - ζ₀‖ + ‖ζ₀ - Complex.I‖ := by
        rw [show z - Complex.I = (z - ζ₀) + (ζ₀ - Complex.I) by ring]
        exact norm_add_le _ _
      have hζ : ‖ζ₀ - Complex.I‖ ≤ 5 * a ^ 4 := by simpa [hζ₀, hA, hB] using hζ_norm
      have ha5 : a ^ 5 ≤ a ^ 4 := by
        calc a ^ 5 = a ^ 4 * a := by ring
          _ ≤ a ^ 4 * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) (by positivity)
          _ = a ^ 4 := by ring
      rw [hz'] at htri
      linarith
    have hzi1 : ‖z - Complex.I‖ ≤ 1 := le_trans hzi (le_of_lt ha4)
    have hTz := hT (z - Complex.I) hzi1
    have hQz : (isingPolynomial (torusEdges 1 n a)).eval (Complex.I + (z - Complex.I)) =
        (isingPolynomial (torusEdges 1 n a)).eval z := by ring_nf
    rw [hQz] at hTz
    have hrem : ‖(isingPolynomial (torusEdges 1 n a)).eval z - A - B * (z - Complex.I)‖ ≤
        36 * B0 * a ^ 8 := by
      have h1 : (isingPolynomial (torusEdges 1 n a)).eval z - A - B * (z - Complex.I) =
          (isingPolynomial (torusEdges 1 n a)).eval z -
            (isingPolynomial (torusEdges 1 n a)).eval Complex.I -
            (isingPolynomial (torusEdges 1 n a)).derivative.eval Complex.I * (z - Complex.I) := by
        rw [hA, hB]
      rw [h1]
      calc _ ≤ B0 * ‖z - Complex.I‖ ^ 2 := hTz
        _ ≤ B0 * (6 * a ^ 4) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hB0pos)
            nlinarith [hzi, pow_pos ha_pos' 4, norm_nonneg (z - Complex.I)]
        _ = 36 * B0 * a ^ 8 := by ring
    have hQzL : (isingPolynomial (torusEdges 1 n a) - L).eval z =
        (isingPolynomial (torusEdges 1 n a)).eval z - A - B * (z - Complex.I) := by
      simp only [Polynomial.eval_sub, hL_eval, hζ₀]
      field_simp [hB_ne]
      ring
    rw [hQzL, hL_eval, norm_mul, hz']
    have hlow : ((n : ℝ) + 1) * a ^ 5 ≤ ‖B‖ * a ^ 5 :=
      mul_le_mul_of_nonneg_right hB_norm (pow_nonneg (le_of_lt ha_pos') 5)
    have hlt : 36 * B0 * a ^ 8 < ((n : ℝ) + 1) * a ^ 5 := by
      have ha5 : 0 < a ^ 5 := pow_pos ha_pos' 5
      calc 36 * B0 * a ^ 8 = (36 * B0 * a ^ 3) * a ^ 5 := by ring
        _ < ((n : ℝ) + 1) * a ^ 5 := by
            apply mul_lt_mul_of_pos_right ha3 ha5
    linarith
  have hcount := polynomial_rouche_general hL_ne hR hrouche
  have hQ_eq : L + (isingPolynomial (torusEdges 1 n a) - L) = isingPolynomial (torusEdges 1 n a) := by
    ring
  rw [hQ_eq] at hcount
  have hLcount : (L.roots.filter (fun z => z ∈ Metric.ball ζ₀ (a ^ 5))).card = 1 := by
    have h := linear_roots_filter_ball A B Complex.I hB_ne hR
    simpa only [hL] using h
  rw [hLcount] at hcount
  have hpos : 0 < ((isingPolynomial (torusEdges 1 n a)).roots.filter
      (fun z => z ∈ Metric.ball ζ₀ (a ^ 5))).card := by
    rw [← hcount]; norm_num
  obtain ⟨ζ, hζ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [Multiset.mem_filter] at hζ
  refine ⟨ζ, hζ.1, ?_⟩
  have hball := hζ.2
  rw [Metric.mem_ball] at hball
  have hdist : ‖ζ - ζ₀‖ < a ^ 5 := by simpa [dist_eq_norm] using hball
  simpa only [hζ₀, hA, hB] using hdist


/-- **The displacement near `i`, with an arbitrary closeness radius.** For even `n ≥ 2`, any
`ρ > 0`, and small `a > 0`, the torus polynomial has a zero within `ρ` of `i` with strictly
negative real part. -/
theorem exists_root_left_of_even_near {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ‖ζ - Complex.I‖ < ρ ∧ ζ.re < 0 := by
  have hZeta := eventually_zeta0_bounds hn hn2
  have hRoot := eventually_root_in_disk hn hn2
  have hsmall1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hsmall4 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 6 * a ^ 4 < ρ := by
    have hpos : 0 < ρ / 6 := by positivity
    have hmem : Set.Iio (ρ / 6) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hpos
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < ρ / 6 := nhdsWithin_le_nhds hmem
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ 4 < ρ / 6 := by
      filter_upwards [h2, hsmall1, self_mem_nhdsWithin] with a ha ha1 ha0
      have ha0' : (0 : ℝ) < a := ha0
      have h3 : a ^ 3 ≤ 1 := by
        calc a ^ 3 = a * a ^ 2 := by ring
          _ ≤ 1 * 1 := by
              apply mul_le_mul (le_of_lt ha1) _ (by positivity) (by positivity)
              exact pow_le_one₀ (le_of_lt ha0') (le_of_lt ha1)
          _ = 1 := by ring
      have hlt : a ^ 4 ≤ a := by
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left h3 (le_of_lt ha0')
          _ = a := by ring
      nlinarith [hlt, ha]
    filter_upwards [hev] with a ha
    linarith
  filter_upwards [hZeta, hRoot, hsmall1, hsmall4, self_mem_nhdsWithin]
    with a hZa hRa ha1 ha4 ha_pos
  obtain ⟨hB_ne, hB_norm, hζ_norm, hζ_re⟩ := hZa
  have ha_pos' : (0 : ℝ) < a := ha_pos
  exact displacement_of_root_in_disk (n := n) ha_pos' ha1 hρ hζ_norm hζ_re hRa ha4

/-- **The displacement near `i`.** For even `n ≥ 2` and small `a > 0`, the torus polynomial has a
zero within `1/10` of `i` with strictly negative real part. -/
theorem exists_root_left_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ‖ζ - Complex.I‖ < 1 / 10 ∧ ζ.re < 0 :=
  exists_root_left_of_even_near hn hn2 (by norm_num : (0 : ℝ) < 1 / 10)

/-- **The displacement near `-i`, with an arbitrary closeness radius.** By conjugation symmetry. -/
theorem exists_root_left_neg_I_of_even_near {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ‖ζ - (-Complex.I)‖ < ρ ∧ ζ.re < 0 := by
  filter_upwards [exists_root_left_of_even_near hn hn2 hρ] with a ha
  obtain ⟨ζ, hζroot, hζdist, hζre⟩ := ha
  refine ⟨starRingEnd ℂ ζ, ?_, ?_, ?_⟩
  · have hmap := roots_isingPolynomial_map_conj n a
    have hmem : (starRingEnd ℂ) ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots.map
        (starRingEnd ℂ) := Multiset.mem_map.mpr ⟨ζ, hζroot, rfl⟩
    rwa [hmap] at hmem
  · have hconj : (starRingEnd ℂ) ζ - (-Complex.I) = (starRingEnd ℂ) (ζ - Complex.I) := by
      simp [map_sub]
    rw [hconj, Complex.norm_conj]
    exact hζdist
  · rw [Complex.conj_re]
    exact hζre


/-- **A positive gap from the imaginary axis on a finite set.** -/
lemma exists_pos_re_gap_finset (T : Finset ℂ) (h : ∀ s ∈ T, s.re ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ T, δ ≤ |s.re| := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image T (fun s => |s.re|) hne
    exact ⟨|s0.re|, abs_pos.mpr (h s0 hs0), fun s hs => hmin s hs⟩

/-- **Counting over a disjoint cover, with the sign hypothesis restricted to the multiset.** This
is `card_filter_eq_sum_card_filter` with `hP` weakened to the elements of `R`; the proof only ever
uses it there. -/
lemma card_filter_eq_sum_card_filter' {R : Multiset ℂ} {S : Finset ℂ} {B : ℂ → ℂ → Prop}
    [DecidableRel B] {P : ℂ → Prop} {P' : ℂ → Prop} [DecidablePred P] [DecidablePred P']
    (hcover : ∀ x ∈ R, ∃ s ∈ S, B s x)
    (huniq : ∀ x ∈ R, ∀ s ∈ S, ∀ t ∈ S, B s x → B t x → s = t)
    (hP : ∀ s ∈ S, ∀ x ∈ R, B s x → (P x ↔ P' s)) :
    (R.filter P).card = ∑ s ∈ S.filter P', (R.filter (B s)).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have hcover' : ∀ y ∈ R, ∃ s ∈ S, B s y :=
      fun y hy => hcover y (Multiset.mem_cons_of_mem hy)
    have huniq' : ∀ y ∈ R, ∀ s ∈ S, ∀ t ∈ S, B s y → B t y → s = t :=
      fun y hy => huniq y (Multiset.mem_cons_of_mem hy)
    have hP' : ∀ s ∈ S, ∀ y ∈ R, B s y → (P y ↔ P' s) :=
      fun s hs y hy => hP s hs y (Multiset.mem_cons_of_mem hy)
    have ih' := ih hcover' huniq' hP'
    obtain ⟨s₀, hs₀S, hs₀x⟩ := hcover x (Multiset.mem_cons_self x R)
    have hxnot : ∀ s ∈ S.filter P', s ≠ s₀ → ¬ B s x := by
      intro s hs hne hxs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hPs : P' s := (Finset.mem_filter.mp hs).2
      rcases Classical.em (P x) with hPx | hPx
      · exact hne (huniq x (Multiset.mem_cons_self x R) s hsS s₀ hs₀S hxs hs₀x)
      · exact hPx ((hP s hsS x (Multiset.mem_cons_self x R) hxs).mpr hPs)
    by_cases hPx : P x
    · have hPs₀ : P' s₀ := (hP s₀ hs₀S x (Multiset.mem_cons_self x R) hs₀x).mp hPx
      have hmem₀ : s₀ ∈ S.filter P' := Finset.mem_filter.mpr ⟨hs₀S, hPs₀⟩
      have hterm : ∀ s ∈ S.filter P',
          ((x ::ₘ R).filter (B s)).card
            = (R.filter (B s)).card + (if B s x then 1 else 0) := by
        intro s _
        by_cases hxs : B s x
        · rw [Multiset.filter_cons_of_pos _ hxs, Multiset.card_cons]
          simp [hxs]
        · rw [Multiset.filter_cons_of_neg _ hxs]
          simp [hxs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hind : ∑ s ∈ S.filter P', (if B s x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single s₀]
        · simp [hs₀x]
        · intro s hs hne
          simp [hxnot s hs hne]
        · intro hnot
          exact absurd hmem₀ hnot
      rw [hind, ← ih']
      rw [Multiset.filter_cons_of_pos _ hPx, Multiset.card_cons]
    · have hterm : ∀ s ∈ S.filter P',
          ((x ::ₘ R).filter (B s)).card = (R.filter (B s)).card := by
        intro s hs
        have hxs : ¬ B s x := by
          intro h
          exact hPx ((hP s (Finset.mem_filter.mp hs).1 x (Multiset.mem_cons_self x R) h).mpr
            (Finset.mem_filter.mp hs).2)
        rw [Multiset.filter_cons_of_neg _ hxs]
      rw [Finset.sum_congr rfl hterm, ← ih']
      rw [Multiset.filter_cons_of_neg _ hPx]

set_option maxHeartbeats 4000000 in
/-- **The capstone: for even `n ≥ 2` the positive-real-part root count is `n` near `a = 0`.** The
two zeros `±i` of the degenerate polynomial at `a = 0` move into the open left half-plane; every
other zero keeps its side, so the count equals `posRootCount n 0 = n`. -/
theorem posRootCount_eventually_eq_of_even_ge_two (n : ℕ) (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), posRootCount n a = n := by
  classical
  set Q0 : Polynomial ℂ := isingPolynomial (torusEdges 1 n 0) with hQ0
  set S : Finset ℂ := Q0.roots.toFinset with hS
  set E : Finset ℂ := {Complex.I, -Complex.I} with hE
  have hQ0monic : Q0.Monic := isingPolynomial_monic _
  have hd : Q0.natDegree = 2 * (n + 1) := by
    rw [hQ0, isingPolynomial_natDegree]
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hnodup : Q0.roots.Nodup := by rw [hQ0]; exact roots_torusEdges_zero_nodup n
  have hSmem : ∀ s, s ∈ S ↔ s ∈ Q0.roots := by
    intro s; rw [hS, Multiset.mem_toFinset]
  have hSnorm : ∀ s ∈ S, ‖s‖ = 1 := by
    intro s hs
    have hsroot : s ∈ Q0.roots := (hSmem s).mp hs
    rw [hQ0] at hsroot
    exact torusEdges_roots_norm 1 n 0 le_rfl zero_le_one hsroot
  have hI_mem : Complex.I ∈ Q0.roots := by
    rw [hQ0]; exact (roots_torusEdges_zero_I_mem_of_even n hn).1
  have hnegI_mem : -Complex.I ∈ Q0.roots := by
    rw [hQ0]; exact (roots_torusEdges_zero_I_mem_of_even n hn).2
  have hI_S : Complex.I ∈ S := (hSmem _).mpr hI_mem
  have hnegI_S : -Complex.I ∈ S := (hSmem _).mpr hnegI_mem
  -- a positive gap from the imaginary axis on `S \ E`
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, s ∉ E → δ ≤ |s.re| := by
    have h : ∀ s ∈ S \ E, s.re ≠ 0 := by
      intro s hs hre
      have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
      have hnotE : s ∉ E := (Finset.mem_sdiff.mp hs).2
      have hsroot : s ∈ Q0.roots := (hSmem s).mp hsS
      rw [hQ0] at hsroot
      rcases eq_I_or_neg_I_of_mem_roots_zero n hsroot hre with h1 | h1
      · exact hnotE (by rw [hE, h1]; simp)
      · exact hnotE (by rw [hE, h1]; simp)
    obtain ⟨δ, hδpos, hδle⟩ := exists_pos_re_gap_finset (S \ E) h
    exact ⟨δ, hδpos, fun s hs hnotE => hδle s (Finset.mem_sdiff.mpr ⟨hs, hnotE⟩)⟩
  obtain ⟨δ, hδpos, hδle⟩ := hgap
  obtain ⟨csep, hcpos, hcsep⟩ := exists_separation S
  set ρ : ℝ := min (δ / 2) (min (csep / 4) (1 / 2)) with hρ
  have hρpos : 0 < ρ := by
    rw [hρ]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hρδ : ρ < δ := by
    rw [hρ]
    have h1 : ρ ≤ δ / 2 := by rw [hρ]; exact min_le_left _ _
    linarith
  have hρc : 2 * ρ < csep := by
    have h1 : ρ ≤ csep / 4 := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  -- the base ball contains exactly one root
  have hbase : ∀ s ∈ S, (Q0.roots.filter (fun z => z ∈ Metric.ball s ρ)).card = 1 := by
    intro s hs
    have hsroot : s ∈ Q0.roots := (hSmem s).mp hs
    have hmem : s ∈ Q0.roots.filter (fun z => z ∈ Metric.ball s ρ) :=
      Multiset.mem_filter.mpr ⟨hsroot, by simp [Metric.mem_ball, hρpos]⟩
    have hle : (Q0.roots.filter (fun z => z ∈ Metric.ball s ρ)).card ≤ 1 := by
      have hnd : (Q0.roots.filter (fun z => z ∈ Metric.ball s ρ)).Nodup := hnodup.filter _
      rw [← Multiset.toFinset_card_of_nodup hnd]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at ha hb
      by_contra hne
      rw [Metric.mem_ball, dist_eq_norm] at ha hb
      have haS : a ∈ S := (hSmem a).mpr ha.1
      have hbS : b ∈ S := (hSmem b).mpr hb.1
      have hsepab : csep ≤ ‖a - b‖ := hcsep a haS b hbS hne
      have h1 : ‖a - b‖ = ‖(a - s) + (s - b)‖ := by ring_nf
      have h2 : ‖(a - s) + (s - b)‖ ≤ ‖a - s‖ + ‖s - b‖ := norm_add_le _ _
      have h3 : ‖s - b‖ = ‖b - s‖ := norm_sub_rev _ _
      rw [h3] at h2
      linarith [ha.2, hb.2]
    have hge : 0 < (Q0.roots.filter (fun z => z ∈ Metric.ball s ρ)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨s, hmem⟩
    omega
  -- Rouché: the number of zeros in every ball is stable
  have hrouche_eventually : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s ∈ S,
      ((isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ)).card =
      (Q0.roots.filter (fun z => z ∈ Metric.ball s ρ)).card := by
    have hη : 0 < ρ ^ Q0.natDegree / (1 + ρ) ^ Q0.natDegree := by positivity
    have hsmall := (eventually_sum_coeff_diff_lt n 0 hη).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [hsmall] with a hsmall_a
    intro s hs
    have hsroot : s ∈ Q0.roots := (hSmem s).mp hs
    have hsnorm : ‖s‖ = 1 := hSnorm s hs
    have hgdeg : (isingPolynomial (torusEdges 1 n a) - Q0).natDegree < Q0.natDegree := by
      rw [hQ0]; exact isingPolynomial_sub_natDegree_lt n a 0
    have hbound : ∀ z ∈ Metric.sphere s ρ,
        ‖(isingPolynomial (torusEdges 1 n a) - Q0).eval z‖ < ‖Q0.eval z‖ := by
      intro z hz
      have hzsphere : ‖z - s‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hznorm : ‖z‖ ≤ 1 + ρ := by
        calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
          _ = 1 + ρ := by rw [hsnorm, hzsphere]
      have hfar : ∀ r ∈ Q0.roots, ρ ≤ ‖z - r‖ := by
        intro r hr
        by_cases hrs : r = s
        · subst hrs; exact le_of_eq hzsphere.symm
        · have hrS : r ∈ S := (hSmem r).mpr hr
          have hsep : csep ≤ ‖s - r‖ := hcsep s hs r hrS (Ne.symm hrs)
          have htri : ‖s - r‖ ≤ ‖s - z‖ + ‖z - r‖ := by
            calc ‖s - r‖ = ‖(s - z) + (z - r)‖ := by ring_nf
              _ ≤ ‖s - z‖ + ‖z - r‖ := norm_add_le _ _
          have hsz : ‖s - z‖ = ρ := by rw [norm_sub_rev, hzsphere]
          linarith
      have hlow : ρ ^ Q0.natDegree ≤ ‖Q0.eval z‖ :=
        pow_natDegree_le_norm_eval_of_far hQ0monic hρpos.le hfar
      have hdiff := norm_eval_sub_le_sum_coeff
        (p := Q0) (q := isingPolynomial (torusEdges 1 n a)) (ζ := z) (d := Q0.natDegree)
        le_rfl (le_of_eq (by rw [isingPolynomial_natDegree, hQ0, isingPolynomial_natDegree]))
      have hpow : ∀ k ∈ Finset.range (Q0.natDegree + 1), ‖z‖ ^ k ≤ (1 + ρ) ^ Q0.natDegree := by
        intro k hk
        have hkd : k ≤ Q0.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ‖z‖ ^ k ≤ (1 + ρ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hznorm k
          _ ≤ (1 + ρ) ^ Q0.natDegree := pow_le_pow_right₀ (by linarith) hkd
      have hsum_le : ∑ k ∈ Finset.range (Q0.natDegree + 1),
          ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k
            ≤ (∑ k ∈ Finset.range (Q0.natDegree + 1),
              ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖) *
              (1 + ρ) ^ Q0.natDegree := by
        calc ∑ k ∈ Finset.range (Q0.natDegree + 1),
              ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k
            ≤ ∑ k ∈ Finset.range (Q0.natDegree + 1),
                ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖ *
                  (1 + ρ) ^ Q0.natDegree := by
              apply Finset.sum_le_sum
              intro k hk
              exact mul_le_mul_of_nonneg_left (hpow k hk) (norm_nonneg _)
          _ = (∑ k ∈ Finset.range (Q0.natDegree + 1),
                ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖) *
                (1 + ρ) ^ Q0.natDegree := by rw [Finset.sum_mul]
      have hcoef : (∑ k ∈ Finset.range (Q0.natDegree + 1),
          ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖) <
          ρ ^ Q0.natDegree / (1 + ρ) ^ Q0.natDegree := by
        have h := hsmall_a
        rw [hQ0] at h
        simpa only [norm_sub_rev] using h
      have hden : 0 < (1 + ρ) ^ Q0.natDegree := pow_pos (by linarith) _
      have hprod : (∑ k ∈ Finset.range (Q0.natDegree + 1),
          ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖) *
            (1 + ρ) ^ Q0.natDegree < ρ ^ Q0.natDegree := by
        calc _ < (ρ ^ Q0.natDegree / (1 + ρ) ^ Q0.natDegree) * (1 + ρ) ^ Q0.natDegree :=
              mul_lt_mul_of_pos_right hcoef hden
          _ = ρ ^ Q0.natDegree := by field_simp
      have hup : ‖(isingPolynomial (torusEdges 1 n a) - Q0).eval z‖ < ρ ^ Q0.natDegree := by
        rw [Polynomial.eval_sub]
        calc ‖(isingPolynomial (torusEdges 1 n a)).eval z - Q0.eval z‖
            = ‖Q0.eval z - (isingPolynomial (torusEdges 1 n a)).eval z‖ := norm_sub_rev _ _
          _ ≤ ∑ k ∈ Finset.range (Q0.natDegree + 1),
                ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k := hdiff
          _ ≤ (∑ k ∈ Finset.range (Q0.natDegree + 1),
                ‖Q0.coeff k - (isingPolynomial (torusEdges 1 n a)).coeff k‖) *
                (1 + ρ) ^ Q0.natDegree := hsum_le
          _ < ρ ^ Q0.natDegree := hprod
      exact lt_of_lt_of_le hup hlow
    have h := polynomial_rouche hQ0monic hgdeg hρpos hbound
    have hQeq : Q0 + (isingPolynomial (torusEdges 1 n a) - Q0) =
        isingPolynomial (torusEdges 1 n a) := by ring
    rw [hQeq] at h
    exact h.symm
  -- the displacement at both axis roots
  have hdispi := exists_root_left_of_even_near hn hn2 hρpos
  have hdispni := exists_root_left_neg_I_of_even_near hn hn2 hρpos
  -- the sign transfer off the axis
  have hsign : ∀ s ∈ S, s ∉ E → ∀ ζ ∈ Metric.ball s ρ, (0 < ζ.re ↔ 0 < s.re) := by
    intro s hs hnotE ζ hζ
    have hsr : δ ≤ |s.re| := hδle s hs hnotE
    have hdist : ‖ζ - s‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have hlt : |ζ.re - s.re| < |s.re| := by
      have h1 : |ζ.re - s.re| ≤ ‖ζ - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - s)
      linarith
    have hsre : s.re ≠ 0 := by
      intro h0
      have : |s.re| = 0 := by rw [h0]; simp
      linarith
    rcases lt_or_gt_of_ne hsre with hneg | hpos
    · have habs : |s.re| = -s.re := abs_of_neg hneg
      have hlt' := abs_sub_lt_iff.mp hlt
      have hzneg : ζ.re < 0 := by linarith [hlt'.2]
      exact ⟨fun h => absurd h (not_lt.mpr hzneg.le), fun h => absurd h (not_lt.mpr hneg.le)⟩
    · have habs : |s.re| = s.re := abs_of_pos hpos
      have hlt' := abs_sub_lt_iff.mp hlt
      have hzpos : 0 < ζ.re := by linarith [hlt'.1]
      exact ⟨fun _ => hpos, fun _ => hzpos⟩
  filter_upwards [hrouche_eventually, hdispi, hdispni,
    roots_eventually_close_of_mem_Ioi n le_rfl zero_lt_one hρpos, self_mem_nhdsWithin]
    with a hrouche_a hdispi_a hdispni_a hclose_a ha_pos
  -- all roots in the two axis balls have negative real part
  have hexc : ∀ s ∈ E, ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ζ ∈ Metric.ball s ρ → ζ.re < 0 := by
    intro s hsE ζ hζroot hζball
    have hcount : ((isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ)).card = 1 := by
      have hsS : s ∈ S := by
        rw [hE] at hsE
        rcases Finset.mem_insert.mp hsE with rfl | hsE'
        · exact hI_S
        · rw [Finset.mem_singleton.mp hsE']; exact hnegI_S
      rw [hrouche_a s hsS, hbase s hsS]
    have hdisp : ∃ ζ0 ∈ (isingPolynomial (torusEdges 1 n a)).roots,
        ‖ζ0 - s‖ < ρ ∧ ζ0.re < 0 := by
      rw [hE] at hsE
      rcases Finset.mem_insert.mp hsE with rfl | hsE'
      · exact hdispi_a
      · rw [Finset.mem_singleton.mp hsE']
        exact hdispni_a
    obtain ⟨ζ0, hζ0root, hζ0dist, hζ0re⟩ := hdisp
    have hζ0ball : ζ0 ∈ (isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ) :=
      Multiset.mem_filter.mpr ⟨hζ0root, by simpa [Metric.mem_ball, dist_eq_norm] using hζ0dist⟩
    have hζball : ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ) :=
      Multiset.mem_filter.mpr ⟨hζroot, hζball⟩
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcount
    have hζx : ζ = x := by
      have hmem : ζ ∈ ({x} : Multiset ℂ) := by rw [← hx]; exact hζball
      simpa using hmem
    have hζ0x : ζ0 = x := by
      have hmem : ζ0 ∈ ({x} : Multiset ℂ) := by rw [← hx]; exact hζ0ball
      simpa using hmem
    simpa [hζx, hζ0x] using hζ0re
  -- the disjoint-cover decomposition
  set P' : ℂ → Prop := fun s => s ∉ E ∧ 0 < s.re with hP'
  have hdecomp : posRootCount n a = ∑ s ∈ S.filter P',
      ((isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ)).card := by
    unfold posRootCount
    refine card_filter_eq_sum_card_filter' (R := (isingPolynomial (torusEdges 1 n a)).roots)
      (S := S) (B := fun s z => z ∈ Metric.ball s ρ) (P := fun z => 0 < z.re)
      (P' := P') ?_ ?_ ?_
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := hclose_a x hx
      exact ⟨s, (hSmem s).mpr hs, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hxs⟩
    · intro x hx s hs t ht hxs hxt
      by_contra hne
      have hsep : csep ≤ ‖s - t‖ := hcsep s hs t ht hne
      have h1 : ‖s - t‖ ≤ ‖s - x‖ + ‖x - t‖ := by
        calc ‖s - t‖ = ‖(s - x) + (x - t)‖ := by ring_nf
          _ ≤ ‖s - x‖ + ‖x - t‖ := norm_add_le _ _
      have h2 : ‖s - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hxs
      have h3 : ‖x - t‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hxt
      linarith
    · intro s hs x hxroot hxball
      by_cases hsE : s ∈ E
      · have hxneg : x.re < 0 := hexc s hsE x hxroot hxball
        have hP'false : ¬ P' s := fun h => h.1 hsE
        exact ⟨fun h => absurd h (not_lt.mpr hxneg.le), fun h => absurd h hP'false⟩
      · have h := hsign s hs hsE x hxball
        exact ⟨fun hx => ⟨hsE, h.mp hx⟩, fun hx => h.mpr hx.2⟩
  rw [hdecomp]
  have hsum : (∑ s ∈ S.filter P',
      ((isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun z => z ∈ Metric.ball s ρ)).card) = (S.filter P').card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    rw [hrouche_a s hsS, hbase s hsS]
  rw [hsum]
  -- identify the value with `posRootCount n 0 = n`
  have hval : (S.filter P').card = n := by
    have h1 : S.filter P' = S.filter (fun s => 0 < s.re) := by
      ext s
      simp only [Finset.mem_filter, hP']
      constructor
      · rintro ⟨hs, _, hpos⟩; exact ⟨hs, hpos⟩
      · rintro ⟨hs, hpos⟩
        refine ⟨hs, ?_, hpos⟩
        intro hsE
        rw [hE] at hsE
        rcases Finset.mem_insert.mp hsE with rfl | hsE'
        · simp at hpos
        · rw [Finset.mem_singleton.mp hsE'] at hpos
          simp at hpos
    have h2 : posRootCount n 0 = (S.filter (fun s => 0 < s.re)).card := by
      unfold posRootCount
      rw [← hQ0]
      rw [← Multiset.toFinset_card_of_nodup (hnodup.filter _), hS, Multiset.toFinset_filter]
    rw [h1, ← h2, posRootCount_zero_of_even n hn]
  exact hval


/-! ### The degenerate case `n = 0` -/

/-- The `2 × 1` torus polynomial is the quadratic `ζ² + 2a²ζ + 1`. -/
lemma isingPolynomial_torusEdges_one_zero (a : ℝ) :
    isingPolynomial (torusEdges 1 0 a) =
      Polynomial.X ^ 2 + Polynomial.C (((2 : ℝ) * a ^ 2 : ℝ) : ℂ) * Polynomial.X + 1 := by
  apply Polynomial.funext
  intro ζ
  rw [isingPolynomial_eval, isingPartitionFun_torusEdges_eq_trace]
  simp only [Nat.zero_add, pow_one]
  rw [Matrix.trace, all_column_configs, finset_sum_expand]
  simp only [Matrix.diag, T_c00_c00, T_c10_c10, T_c01_c01, T_c11_c11]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  ring

/-- If the square of a complex number is a negative real, its real part is zero. -/
lemma re_eq_zero_of_sq_eq_ofReal_neg {w : ℂ} {r : ℝ} (hr : r < 0) (h : w ^ 2 = (r : ℂ)) :
    w.re = 0 := by
  have him : (w ^ 2).im = 0 := by rw [h]; simp
  have hre : (w ^ 2).re = r := by rw [h]; simp
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at him hre
  have hprod : w.re * w.im = 0 := by nlinarith [him]
  rcases mul_eq_zero.mp hprod with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hre
    nlinarith [sq_nonneg w.re]

/-- **The `n = 0` count.** For `0 < a < 1` the two zeros of `ζ² + 2a²ζ + 1` have real part
`-a²`, so the positive count vanishes. -/
lemma posRootCount_zero_index (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    posRootCount 0 a = 0 := by
  rw [posRootCount_eq_zero_iff]
  intro ζ hζ
  have hroot : (isingPolynomial (torusEdges 1 0 a)).eval ζ = 0 := by
    simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hζ
  rw [isingPolynomial_torusEdges_one_zero] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hroot
  have hsq : (ζ + (a ^ 2 : ℂ)) ^ 2 = ((a ^ 4 - 1 : ℝ) : ℂ) := by
    have h := hroot
    push_cast at h ⊢
    linear_combination h
  have hr : (a ^ 4 - 1 : ℝ) < 0 := by
    have h2 : a ^ 2 < 1 := by nlinarith [ha0, ha1, sq_nonneg a]
    have h4 : a ^ 4 < 1 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ < 1 ^ 2 := by nlinarith [h2, sq_nonneg a]
        _ = 1 := by norm_num
    linarith
  have hre : (ζ + (a ^ 2 : ℂ)).re = 0 := re_eq_zero_of_sq_eq_ofReal_neg hr hsq
  have hζre : ζ.re = -a ^ 2 := by
    have h := hre
    rw [Complex.add_re] at h
    have h2 : (((a : ℂ) ^ 2).re) = a ^ 2 := by
      rw [show (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [h2] at h
    linarith
  have hpos : 0 < a ^ 2 := by positivity
  linarith

/-- **The even-`n` capstone: `posRootCount n a = n` for all sufficiently small `a > 0`.** -/
theorem posRootCount_eventually_eq_of_even (n : ℕ) (hn : Even n) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), posRootCount n a = n := by
  rcases n with _ | _ | n
  · have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h1, self_mem_nhdsWithin] with a ha1 ha0
    exact posRootCount_zero_index a ha0 ha1
  · obtain ⟨k, hk⟩ := hn
    omega
  · exact posRootCount_eventually_eq_of_even_ge_two (n + 2) hn (by omega)

end SteinGate
