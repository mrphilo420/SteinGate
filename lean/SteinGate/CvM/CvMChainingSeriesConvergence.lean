/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining series converges: the key advantage of the symmetrized route

`OPEN_OBLIGATIONS.md` Obligation #11's old (pre-symmetrization) dyadic-net chaining route hit a
fatal obstruction: applying the Bernstein maximal inequality to the *raw* `cvmProcessRel` at each
level gives a two-term bound `2r√(log|T|) + 4·log|T|` (`CvMChainingLinkBound.lean`), and the
*second* term — driven by `cvmIncrement`'s fixed worst-case range `≤ 2`, which does not shrink
with distance — grows unboundedly as the chaining depth increases, since cardinality growth
always eventually outpaces variance decay for *any* fixed range. This is a structural feature of
chaining bounded (non-sub-Gaussian) processes, not a proof gap, and forced either Talagrand
generic chaining (new infrastructure, not in the tree) or an `n`-dependent depth truncation
(Ossiander's `k_n`).

The symmetrized/conditional route (`CvMCombinedGrid.lean` → `CvMChainingLinkVariance.lean` →
`CvMConditionalMaxInequality.lean`) sidesteps this obstruction entirely: because
`radCvmProcessRel l0 j ω` is genuinely (unrestricted-`t`) sub-Gaussian *conditional on `ω`* — the
whole point of symmetrizing — `expected_max_subGaussian` gives a **clean one-term** bound
`σ·√(2 log n)`, with **no non-shrinking range term at all**. This file confirms, as a pure
real-analysis fact, that this genuinely fixes the convergence problem: with the combined grid's
geometric schedule `ε_k = (1/2)^k`, the per-level bound `radCvmProcessRel_link_bound` supplies
(`√(ε_k+3ε_k²)·√(2 log|G_k|)`) is a summable series, since the variance factor decays
geometrically (`~2^{-k/2}`) while the log-cardinality factor grows only polynomially
(`~√(d·k)`, since `log|G_k| ~ d·k·log2` is linear in `k`) — geometric decay beats polynomial
growth, no depth truncation or generic chaining needed.

**What this closes.** `cvmCombinedGrid_chainingSeries_summable`: the chaining series is
`Summable`, for any fixed dimension `d`. Zero `sorry`.

**Honest scope.** This is the convergence *fact* the assembly needs, proved standalone in terms
of the combined grid's cardinality formula and the link bound's variance factor — it does not
itself assemble the telescoping sum, the continuum extension, or the final tail bound.
-/
import Mathlib

namespace SteinGate

open Real

/-- **The chaining series for the combined-grid route converges**, with a geometric schedule
`ε_k = (1/2)^k`. This confirms the key advantage of the symmetrized/conditional route over the
old raw dyadic-net route: `expected_max_subGaussian` gives a clean *one-term* bound
`σ·√(2 log n)` (no non-shrinking range term), so with `σ_k = √(ε_k+3ε_k²) ~ 2^{-k/2}` and
`log(card_k) ~ d·k·log2` (linear in `k`), the per-level bound `σ_k·√(2 log card_k) ~ 2^{-k/2}·√k`
is a genuinely summable series — geometric decay beats polynomial growth. -/
theorem cvmCombinedGrid_chainingSeries_summable {d : ℕ} (hd : 0 < d) :
    Summable (fun k : ℕ => Real.sqrt ((1 / 2 : ℝ) ^ k + 3 * ((1 / 2 : ℝ) ^ k) ^ 2) *
      Real.sqrt (2 * Real.log
        (((⌈(4 * d : ℝ) / (1 / 2 : ℝ) ^ k⌉₊ + ⌈(d : ℝ) / (1 / 2 : ℝ) ^ k⌉₊ + 4 : ℕ) ^ d : ℝ)))) := by
  have sqrt_add_le_add_sqrt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      have ha' := Real.sq_sqrt ha
      have hb' := Real.sq_sqrt hb
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a)
        (Real.sqrt_nonneg b)]
    calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)
  set ε : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hεdef
  set base : ℕ → ℕ := fun k => ⌈(4 * d : ℝ) / ε k⌉₊ + ⌈(d : ℝ) / ε k⌉₊ + 4 with hbasedef
  set f : ℕ → ℝ := fun k => Real.sqrt (ε k + 3 * (ε k) ^ 2) *
      Real.sqrt (2 * Real.log ((base k : ℝ) ^ d)) with hfdef
  set r : ℝ := Real.sqrt (1 / 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [hrdef, show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    apply Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrsq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  set A : ℝ := Real.sqrt (2 * d * Real.log (5 * d + 6)) with hAdef
  set B : ℝ := Real.sqrt (2 * d * Real.log 2) with hBdef
  set C : ℝ := 2 * (A + B) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  -- The comparison series `(k+1)*r^k` is summable.
  have hcomp : Summable (fun k : ℕ => C * (((k : ℝ) + 1) * r ^ k)) := by
    have h1' : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by simpa using h1'
    have h2 : Summable (fun k : ℕ => r ^ k) :=
      summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have h3 := h1.add h2
    have h4 : Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by simpa [add_mul] using h3
    exact h4.mul_left C
  -- Pointwise bound: `f k ≤ C * ((k+1) * r^k)`, computed once.
  have hεk : ∀ k, ε k = (r ^ k) ^ 2 := by
    intro k; rw [hεdef]; simp only []
    rw [show (1 / 2 : ℝ) = r ^ 2 from hrsq.symm, ← pow_mul, mul_comm, pow_mul]
  have hεpos : ∀ k, 0 < ε k := fun k => by rw [hεdef]; positivity
  have hεle1 : ∀ k, ε k ≤ 1 := by
    intro k; rw [hεdef]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsqrtεk : ∀ k, Real.sqrt (ε k) = r ^ k := by
    intro k; rw [hεk, Real.sqrt_sq (by positivity)]
  have hfactor1 : ∀ k, Real.sqrt (ε k + 3 * (ε k) ^ 2) ≤ 2 * r ^ k := by
    intro k
    have hbound : ε k + 3 * (ε k) ^ 2 ≤ 4 * ε k := by nlinarith [hεle1 k, (hεpos k).le]
    calc Real.sqrt (ε k + 3 * (ε k) ^ 2) ≤ Real.sqrt (4 * ε k) := Real.sqrt_le_sqrt hbound
      _ = 2 * Real.sqrt (ε k) := by
          rw [show (4 : ℝ) * ε k = 2 ^ 2 * ε k from by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
      _ = 2 * r ^ k := by rw [hsqrtεk]
  have hinv_ε : ∀ k, (1 : ℝ) / ε k = 2 ^ k := by
    intro k; rw [hεdef]; simp only []; rw [one_div, ← inv_pow]; norm_num
  have hbase_le : ∀ k : ℕ, ((base k : ℕ) : ℝ) ≤ (5 * d + 6) * 2 ^ k := by
    intro k
    rw [hbasedef]; simp only []
    have heq1 : (4 * d : ℝ) / ε k = 4 * d * 2 ^ k := by
      rw [div_eq_mul_one_div, show (1 : ℝ) / ε k = 2 ^ k from hinv_ε k]
    have heq2 : (d : ℝ) / ε k = d * 2 ^ k := by
      rw [div_eq_mul_one_div, show (1 : ℝ) / ε k = 2 ^ k from hinv_ε k]
    rw [heq1, heq2]
    push_cast
    have hc1 : (⌈(4 * (d : ℝ) * 2 ^ k)⌉₊ : ℝ) ≤ 4 * d * 2 ^ k + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hc2 : (⌈((d : ℝ) * 2 ^ k)⌉₊ : ℝ) ≤ d * 2 ^ k + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h2k1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith [hc1, hc2, h2k1]
  have hbase_pos : ∀ k : ℕ, (0 : ℝ) < ((base k : ℕ) : ℝ) := by
    intro k; rw [hbasedef]; positivity
  have hfactor2 : ∀ k, Real.sqrt (2 * d * Real.log ((base k : ℕ) : ℝ)) ≤ (A + B) * ((k : ℝ) + 1) := by
    intro k
    have hlog_le : Real.log ((base k : ℕ) : ℝ) ≤ Real.log (5 * d + 6) + (k : ℝ) * Real.log 2 := by
      calc Real.log ((base k : ℕ) : ℝ) ≤ Real.log ((5 * d + 6) * 2 ^ k) :=
            Real.log_le_log (hbase_pos k) (hbase_le k)
        _ = Real.log (5 * d + 6) + Real.log (2 ^ k) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ = Real.log (5 * d + 6) + (k : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hlog1_nonneg : (0 : ℝ) ≤ Real.log (5 * d + 6) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog2_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hstep : 2 * (d : ℝ) * Real.log ((base k : ℕ) : ℝ)
        ≤ 2 * d * Real.log (5 * d + 6) + (k : ℝ) * (2 * d * Real.log 2) := by
      nlinarith [hlog_le, hd, (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    calc Real.sqrt (2 * d * Real.log ((base k : ℕ) : ℝ))
        ≤ Real.sqrt (2 * d * Real.log (5 * d + 6) + (k : ℝ) * (2 * d * Real.log 2)) :=
          Real.sqrt_le_sqrt hstep
      _ ≤ Real.sqrt (2 * d * Real.log (5 * d + 6)) + Real.sqrt ((k : ℝ) * (2 * d * Real.log 2)) :=
          sqrt_add_le_add_sqrt _ _ (by positivity) (by positivity)
      _ = A + Real.sqrt (k : ℝ) * B := by
          rw [hAdef]
          congr 1
          rw [hBdef, Real.sqrt_mul (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
            (2 * (d : ℝ) * Real.log 2)]
      _ ≤ A + ((k : ℝ) + 1) * B := by
          have hsqrtk : Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 := by
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)),
              Real.sqrt_nonneg (k : ℝ), sq_nonneg (Real.sqrt (k : ℝ) - 1)]
          have hBnn : 0 ≤ B := by rw [hBdef]; positivity
          nlinarith [hsqrtk, hBnn]
      _ ≤ (A + B) * ((k : ℝ) + 1) := by
          have hAnn : 0 ≤ A := by rw [hAdef]; positivity
          nlinarith [hAnn, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have hpointwise_le : ∀ k, f k ≤ C * (((k : ℝ) + 1) * r ^ k) := by
    intro k
    rw [hfdef]
    simp only []
    have hstep : Real.log ((base k : ℝ) ^ d) = (d : ℝ) * Real.log (base k : ℝ) := by
      rw [Real.log_pow]
    rw [hstep]
    calc Real.sqrt (ε k + 3 * (ε k) ^ 2) * Real.sqrt (2 * ((d : ℝ) * Real.log (base k : ℝ)))
        = Real.sqrt (ε k + 3 * (ε k) ^ 2) * Real.sqrt (2 * (d : ℝ) * Real.log (base k : ℝ)) := by
          ring_nf
      _ ≤ (2 * r ^ k) * ((A + B) * ((k : ℝ) + 1)) :=
          mul_le_mul (hfactor1 k) (hfactor2 k) (Real.sqrt_nonneg _) (by positivity)
      _ = C * (((k : ℝ) + 1) * r ^ k) := by rw [hCdef]; ring
  have hpointwise_nonneg : ∀ k, 0 ≤ f k := by
    intro k; rw [hfdef]; positivity
  exact Summable.of_nonneg_of_le hpointwise_nonneg hpointwise_le hcomp

end SteinGate
