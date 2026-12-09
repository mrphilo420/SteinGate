/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M5: the relaxed optimisation and its inner infimum

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.4; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** After Doob's inequality the probability bound reads
`log q ≤ g(x, λ)` with

`g(x, λ) = n log(1+λ) - (n-x) log(1 + λ/(1-ε-x/n))`

and `x` the level relaxed to a real. This file computes the inner infimum in `λ`:

- `massartG_ge_kl`: for every `λ > 0`,
  `-n · kl(1 - x/n ‖ 1 - x/n - ε) ≤ g(x, λ)`;
- `massartG_at_opt`: the value is attained at `λ = ε n / x`,

`g(x, εn/x) = -n · kl(1 - x/n ‖ 1 - x/n - ε)`.

The proof substitutes `p = 1 - x/n`, `r = 1 - x/n - ε`, `s = λ/r`, so that
`g/n = log(1+rs) - p log(1+s)`, and the lower bound is weighted AM-GM
(`Real.geom_mean_le_arith_mean2_weighted`).

**Roadmap.**
- ✔ `binKL` — the binary KL divergence
- ✔ `massartG` — the relaxed logarithmic bound
- ✔ `massartG_ge_kl` — the global lower bound
- ✔ `massartG_at_opt` — attainment at `λ = εn/x`
- ⏳ Pinsker (`kl(r+ε‖r) ≥ 2ε²`) and the minimax step (M4)
- ⏳ the final `e^{-2nε²}` assembly (M6)
-/
import Mathlib

open scoped NNReal ENNReal

namespace SteinGate
open MeasureTheory ProbabilityTheory
/-- Binary Kullback--Leibniz divergence `kl(p ‖ q)`. -/
noncomputable def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The relaxed logarithmic bound produced by the Doob step, with `n` a real parameter,
`x` the relaxed level and `lam > 0` the free parameter. -/
noncomputable def massartG (n ε x lam : ℝ) : ℝ :=
  n * Real.log (1 + lam) - (n - x) * Real.log (1 + lam / (1 - ε - x / n))

/-- Abstract core: for probability weights `p` and `1 - p` and positive `r < p`, the
logarithmic expression `log (1 + r s) - p log (1 + s)` is bounded below by `-binKL p r`.
This is the weighted AM-GM inequality in disguise. -/
private lemma key_ineq {p r s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hrp : r < p)
    (hs : 0 < s) :
    -binKL p r ≤ Real.log (1 + r * s) - p * Real.log (1 + s) := by
  have h1p : 0 < 1 - p := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h1s : 0 < 1 + s := by linarith
  have h1rs : 0 < 1 + r * s := by positivity
  have hrp' : 0 < r / p := by positivity
  set v : ℝ := (1 - r) / ((1 - p) * (1 + s)) with hv
  have hvpos : 0 < v := by rw [hv]; positivity
  have hA : (0 : ℝ) < (r / p) ^ p := by positivity
  have hB : (0 : ℝ) < v ^ (1 - p) := by positivity
  -- Weighted AM-GM with weights `p`, `1 - p` and values `r / p`, `v`.
  have hamgm : (r / p) ^ p * v ^ (1 - p) ≤ p * (r / p) + (1 - p) * v :=
    Real.geom_mean_le_arith_mean2_weighted (le_of_lt hp) (le_of_lt h1p)
      (le_of_lt hrp') (le_of_lt hvpos) (by ring)
  have hlog := Real.log_le_log (mul_pos hA hB) hamgm
  rw [Real.log_mul hA.ne' hB.ne', Real.log_rpow hrp' p,
    Real.log_rpow hvpos (1 - p)] at hlog
  -- Identify the arithmetic mean with `(1 + r s) / (1 + s)`.
  have hright : Real.log (p * (r / p) + (1 - p) * v) =
      Real.log (1 + r * s) - Real.log (1 + s) := by
    have hval : p * (r / p) + (1 - p) * v = (1 + r * s) / (1 + s) := by
      rw [hv]
      field_simp
      ring
    rw [hval, Real.log_div h1rs.ne' h1s.ne']
  have hlogv : Real.log v = Real.log (1 - r) - Real.log (1 - p) - Real.log (1 + s) := by
    rw [hv, Real.log_div h1r.ne' (mul_ne_zero h1p.ne' h1s.ne'),
      Real.log_mul h1p.ne' h1s.ne']
    ring
  have hbin : -binKL p r = p * Real.log (r / p) + (1 - p) * Real.log ((1 - r) / (1 - p)) := by
    unfold binKL
    rw [Real.log_div hp.ne' hr.ne', Real.log_div h1p.ne' h1r.ne',
      Real.log_div hr.ne' hp.ne', Real.log_div h1r.ne' h1p.ne']
    ring
  rw [hbin, Real.log_div h1r.ne' h1p.ne']
  rw [hlogv, hright] at hlog
  linarith

/-- Rewriting `massartG` in terms of `p = 1 - x / n` and `r = 1 - x / n - ε`. -/
private lemma massartG_eq {n ε x p r lam : ℝ} (hn : 0 < n) (hp : p = 1 - x / n)
    (hr : r = 1 - x / n - ε) :
    massartG n ε x lam = n * (Real.log (1 + lam) - p * Real.log (1 + lam / r)) := by
  unfold massartG
  have hden : 1 - ε - x / n = r := by linarith
  rw [hden]
  have hnx : n - x = n * p := by
    rw [hp]
    field_simp
  rw [hnx]
  ring

/-- Lower bound: every `lam > 0` gives at least the KL value. -/
theorem massartG_ge_kl {n ε x : ℝ} (hn : 0 < n) (hε : 0 < ε) (hx0 : 0 < x) (hx1 : x < n)
    (hr0 : 0 < 1 - x / n - ε) (hr1 : 1 - x / n - ε < 1) :
    ∀ lam : ℝ, 0 < lam →
      -n * binKL (1 - x / n) (1 - x / n - ε) ≤ massartG n ε x lam := by
  intro lam hlam
  set p : ℝ := 1 - x / n with hpdef
  set r : ℝ := 1 - x / n - ε with hrdef
  have hr : 0 < r := hr0
  have hp : 0 < p := by
    rw [hpdef]
    have h : x / n < 1 := (div_lt_one hn).2 hx1
    linarith
  have hp1 : p < 1 := by
    rw [hpdef]
    have h : 0 < x / n := div_pos hx0 hn
    linarith
  have hrp : r < p := by rw [hpdef, hrdef]; linarith
  have hs : 0 < lam / r := div_pos hlam hr
  have hkey := key_ineq hp hp1 hr hrp hs
  have hlamr : r * (lam / r) = lam := by field_simp
  rw [hlamr] at hkey
  have hG := massartG_eq hn hpdef hrdef (lam := lam)
  rw [hG]
  have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt hn)
  have hEq : n * (-binKL p r) = -n * binKL p r := by ring
  rw [hEq] at hmul
  exact hmul

/-- The value is attained at `lam = ε * n / x`. -/
theorem massartG_at_opt {n ε x : ℝ} (hn : 0 < n) (hε : 0 < ε) (hx0 : 0 < x) (hx1 : x < n)
    (hr0 : 0 < 1 - x / n - ε) (hr1 : 1 - x / n - ε < 1) :
    massartG n ε x (ε * n / x) = -n * binKL (1 - x / n) (1 - x / n - ε) := by
  set p : ℝ := 1 - x / n with hpdef
  set r : ℝ := 1 - x / n - ε with hrdef
  have hr : 0 < r := hr0
  have hp : 0 < p := by
    rw [hpdef]
    have h : x / n < 1 := (div_lt_one hn).2 hx1
    linarith
  have h1p : 0 < 1 - p := by
    rw [hpdef]
    have h : 0 < x / n := div_pos hx0 hn
    linarith
  have h1r : 0 < 1 - r := by rw [hrdef]; linarith
  have hpr : p - r = ε := by rw [hpdef, hrdef]; ring
  have hq : 1 - p = x / n := by rw [hpdef]; ring
  have hlam : ε * n / x = (p - r) / (1 - p) := by
    rw [hpr, hq]
    field_simp
  have hG : massartG n ε x (ε * n / x) =
      n * (Real.log (1 + ε * n / x) - p * Real.log (1 + (ε * n / x) / r)) :=
    massartG_eq hn hpdef hrdef
  have hA : 1 + (p - r) / (1 - p) = (1 - r) / (1 - p) := by
    field_simp
    ring
  have hB : 1 + ((p - r) / (1 - p)) / r = p * (1 - r) / (r * (1 - p)) := by
    field_simp
    ring
  have hlog1 : Real.log (1 + (p - r) / (1 - p)) = Real.log (1 - r) - Real.log (1 - p) := by
    rw [hA, Real.log_div h1r.ne' h1p.ne']
  have hlog2 : Real.log (1 + ((p - r) / (1 - p)) / r) =
      Real.log p + Real.log (1 - r) - Real.log r - Real.log (1 - p) := by
    rw [hB, Real.log_div (mul_ne_zero hp.ne' h1r.ne') (mul_ne_zero hr.ne' h1p.ne'),
      Real.log_mul hp.ne' h1r.ne', Real.log_mul hr.ne' h1p.ne']
    ring
  calc massartG n ε x (ε * n / x)
      = n * (Real.log (1 + ε * n / x) - p * Real.log (1 + (ε * n / x) / r)) := hG
    _ = n * (Real.log (1 + (p - r) / (1 - p)) -
          p * Real.log (1 + ((p - r) / (1 - p)) / r)) := by rw [hlam]
    _ = n * ((Real.log (1 - r) - Real.log (1 - p)) -
          p * (Real.log p + Real.log (1 - r) - Real.log r - Real.log (1 - p))) := by
          rw [hlog1, hlog2]
    _ = -n * binKL p r := by
          unfold binKL
          rw [Real.log_div hp.ne' hr.ne', Real.log_div h1p.ne' h1r.ne']
          ring

end SteinGate
