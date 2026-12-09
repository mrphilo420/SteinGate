/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M6A: the binary Pinsker inequality

**Source.** Classical; the constant is Pinsker's. Used in J.-Y. Le Boudec, *An Elementary
Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart Inequality*, arXiv:2607.04387 (2026), §2.4,
and H. W. J. Reeve, *A short proof of the Dvoretzky–Kiefer–Wolfowitz–Massart inequality*,
arXiv:2403.16651 (2024). The theorem is Massart (1990).

**What this file proves.** Pinsker's inequality for the binary divergence `binKL` of
`MassartOptimization.lean`:

- `binKL_ge_of_le`: `2 (p-q)^2 ≤ binKL p q` for `0 < q ≤ p < 1`;
- `binKL_pinsker`: the same without the ordering restriction, by the symmetry
  `binKL p q = binKL (1-p) (1-q)`;
- `binKL_shift`: the form used by the Massart optimisation,
  `2 ε^2 ≤ binKL (r+ε) r` for `0 < r`, `r + ε < 1`.

**Roadmap.**
- ✔ `binKL_ge_of_le` — the one-sided second-derivative argument
- ✔ `binKL_pinsker` — the symmetric form
- ✔ `binKL_shift` — the Massart parameterisation
- ⏳ the M4 minimax step and the final `e^{-2nε²}` assembly
-/
import SteinGate.MassartMartingale.MassartOptimization

open scoped NNReal ENNReal

namespace SteinGate
/-- Auxiliary one-sided form of the binary Pinsker inequality: for `q ≤ p` in `(0,1)`,
`2 (p - q)^2 ≤ binKL p q`.  The proof is the classical second-derivative (convexity)
argument: the function `p ↦ binKL p q - 2 (p - q)^2` has value and derivative `0` at
`p = q` and second derivative `1/p + 1/(1-p) - 4 = (2p-1)^2/(p(1-p)) ≥ 0`. -/
theorem binKL_ge_of_le {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hqp : q ≤ p) : 2 * (p - q) ^ 2 ≤ binKL p q := by
  have h1q : (1 : ℝ) - q ≠ 0 := by linarith
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · simp [binKL, hq0.ne', h1q]
  have hq0' : q ≠ 0 := hq0.ne'
  -- Derivative of `t ↦ t * log (t/q)`.
  have hderivA : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t * Real.log (t / q)) (Real.log (x / q) + 1) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t / q)) (1 / x) x := by
      have hd : HasDerivAt (fun t : ℝ => t / q) (1 / q) x := by
        simpa only [id_eq] using (hasDerivAt_id x).div_const q
      have h := hd.log (div_ne_zero hx0 hq0')
      have hval : (1 / q) / (x / q) = 1 / x := by field_simp
      rwa [hval] at h
    have hmul : HasDerivAt (fun t : ℝ => t * Real.log (t / q))
        (1 * Real.log (x / q) + x * (1 / x)) x :=
      (hasDerivAt_id x).mul hlog
    have hval : 1 * Real.log (x / q) + x * (1 / x) = Real.log (x / q) + 1 := by
      rw [one_mul, mul_one_div, div_self hx0]
    rwa [hval] at hmul
  -- Derivative of `t ↦ (1-t) * log ((1-t)/(1-q))`.
  have hderivB : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - q)))
        (-(Real.log ((1 - x) / (1 - q)) + 1)) x := by
    intro x hx
    have hx1 : x ≠ 1 := hx.2.ne
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hstep : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
      have hd : HasDerivAt (fun t : ℝ => (1 - t) / (1 - q)) (-(1 / (1 - q))) x := by
        have hd' := hstep.div_const (1 - q)
        have hval : -1 / (1 - q) = -(1 / (1 - q)) := by rw [neg_div]
        rwa [hval] at hd'
      have h := hd.log (div_ne_zero h1x h1q)
      have hval : (-(1 / (1 - q))) / ((1 - x) / (1 - q)) = -(1 / (1 - x)) := by
        field_simp
      rwa [hval] at h
    have hmul : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - q)))
        ((-1) * Real.log ((1 - x) / (1 - q)) + (1 - x) * (-(1 / (1 - x)))) x :=
      hstep.mul hlog
    have hval : (-1) * Real.log ((1 - x) / (1 - q)) + (1 - x) * (-(1 / (1 - x)))
        = -(Real.log ((1 - x) / (1 - q)) + 1) := by
      field_simp
      ring
    rwa [hval] at hmul
  -- Derivative of `t ↦ 2 * (t - q)^2`.
  have hderivC : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2) (4 * (x - q)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => t - q) 1 x := (hasDerivAt_id x).sub_const q
    have h2 : HasDerivAt (fun t : ℝ => (t - q) ^ 2) (2 * (x - q)) x := by
      have hpow : HasDerivAt (fun t : ℝ => (t - q) ^ 2) (2 * (x - q) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const q).pow 2
      simpa using hpow
    have h : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2) (2 * (2 * (x - q))) x :=
      h2.const_mul 2
    have hval : 2 * (2 * (x - q)) = 4 * (x - q) := by ring
    rwa [hval] at h
  -- Derivative of the whole left-hand side `F`.
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => binKL t q - 2 * (t - q) ^ 2)
        (Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)) x := by
    intro x hx
    have hkl : HasDerivAt (fun t : ℝ => binKL t q)
        ((Real.log (x / q) + 1) + -(Real.log ((1 - x) / (1 - q)) + 1)) x :=
      (hderivA x hx).add (hderivB x hx)
    have hkl' : HasDerivAt (fun t : ℝ => binKL t q)
        (Real.log (x / q) - Real.log ((1 - x) / (1 - q))) x := by
      have hval : (Real.log (x / q) + 1) + -(Real.log ((1 - x) / (1 - q)) + 1)
          = Real.log (x / q) - Real.log ((1 - x) / (1 - q)) := by ring
      rwa [hval] at hkl
    exact hkl'.sub (hderivC x hx)
  -- Derivative of `G`, the derivative of `F`.
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q))
        (1 / x + 1 / (1 - x) - 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := hx.2.ne
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hstep : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id x).const_sub 1
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (t / q)) (1 / x) x := by
      have hd : HasDerivAt (fun t : ℝ => t / q) (1 / q) x := by
        simpa only [id_eq] using (hasDerivAt_id x).div_const q
      have h := hd.log (div_ne_zero hx0 hq0')
      have hval : (1 / q) / (x / q) = 1 / x := by field_simp
      rwa [hval] at h
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
      have hd : HasDerivAt (fun t : ℝ => (1 - t) / (1 - q)) (-(1 / (1 - q))) x := by
        have hd' := hstep.div_const (1 - q)
        have hval : -1 / (1 - q) = -(1 / (1 - q)) := by rw [neg_div]
        rwa [hval] at hd'
      have h := hd.log (div_ne_zero h1x h1q)
      have hval : (-(1 / (1 - q))) / ((1 - x) / (1 - q)) = -(1 / (1 - x)) := by
        field_simp
      rwa [hval] at h
    have hlin : HasDerivAt (fun t : ℝ => 4 * (t - q)) 4 x := by
      have h := ((hasDerivAt_id x).sub_const q).const_mul 4
      have hval : 4 * 1 = (4 : ℝ) := by norm_num
      rwa [hval] at h
    have h := (hlog1.sub hlog2).sub hlin
    have hval : (1 / x - -(1 / (1 - x))) - 4 = 1 / x + 1 / (1 - x) - 4 := by ring
    rwa [hval] at h
  -- The second derivative is nonnegative on `(0,1)`.
  have hH_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / x + 1 / (1 - x) - 4 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hx0' : x ≠ 0 := hx0.ne'
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith
    have heq : 1 / x + 1 / (1 - x) - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) (mul_pos hx0 (sub_pos.mpr hx1)).le
  -- Values at `q`.
  have hGq : Real.log (q / q) - Real.log ((1 - q) / (1 - q)) - 4 * (q - q) = 0 := by
    simp [hq0.ne', h1q]
  have hFq : binKL q q - 2 * (q - q) ^ 2 = 0 := by
    simp [binKL, hq0.ne', h1q]
  -- Continuity on `[q,p]`.
  have hF_cont : ContinuousOn (fun t : ℝ => binKL t q - 2 * (t - q) ^ 2) (Set.Icc q p) := by
    intro y hy
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hF_deriv y hy').continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn
      (fun t : ℝ => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q))
      (Set.Icc q p) := by
    intro y hy
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hG_deriv y hy').continuousAt.continuousWithinAt
  -- Step 1: `G ≥ 0` on `(q,p)`, by the mean value theorem and `G' ≥ 0`.
  have hG_nonneg : ∀ x ∈ Set.Ioo q p,
      0 ≤ Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q) := by
    intro x hx
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q))
      (fun t : ℝ => 1 / t + 1 / (1 - t) - 4)
      hx.1
      (hG_cont.mono (Set.Icc_subset_Icc le_rfl hx.2.le))
      (fun y hy => hG_deriv y ⟨by linarith [hy.1], by linarith [hy.2, hx.2, hp1]⟩)
    have hcH : 0 ≤ 1 / c + 1 / (1 - c) - 4 :=
      hH_nonneg c ⟨by linarith [hc.1], by linarith [hc.2, hx.2, hp1]⟩
    rw [hGq, sub_zero] at hc_eq
    have hxq : 0 < x - q := by linarith [hx.1]
    have hquot : 0 ≤ (Real.log (x / q) - Real.log ((1 - x) / (1 - q))
        - 4 * (x - q)) / (x - q) := by
      rw [← hc_eq]
      exact hcH
    have h := (le_div_iff₀ hxq).mp hquot
    simpa using h
  -- Step 2: mean value theorem for `F` on `[q,p]`, using `G ≥ 0` there.
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => binKL t q - 2 * (t - q) ^ 2)
    (fun t : ℝ => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q))
    hlt hF_cont
    (fun y hy => hF_deriv y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hcG : 0 ≤ Real.log (c / q) - Real.log ((1 - c) / (1 - q)) - 4 * (c - q) :=
    hG_nonneg c ⟨hc.1, hc.2⟩
  rw [hFq, sub_zero] at hc_eq
  have hpq : 0 < p - q := by linarith
  have hquot : 0 ≤ (binKL p q - 2 * (p - q) ^ 2) / (p - q) := by
    rw [← hc_eq]
    exact hcG
  have hFp : 0 ≤ binKL p q - 2 * (p - q) ^ 2 := by
    have h := (le_div_iff₀ hpq).mp hquot
    simpa using h
  linarith

theorem binKL_pinsker {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ binKL p q := by
  rcases lt_or_ge q p with hlt | hge
  · exact binKL_ge_of_le hq0 hq1 hp0 hp1 hlt.le
  · have hsymm : binKL p q = binKL (1 - p) (1 - q) := by
      unfold binKL
      rw [show (1 : ℝ) - (1 - p) = p by ring, show (1 : ℝ) - (1 - q) = q by ring]
      ring
    have h := binKL_ge_of_le (p := 1 - p) (q := 1 - q)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hdiff : (1 - p) - (1 - q) = -(p - q) := by ring
    rw [hdiff, neg_sq] at h
    rw [← hsymm] at h
    exact h

theorem binKL_shift {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r + ε < 1) :
    2 * ε ^ 2 ≤ binKL (r + ε) r := by
  have h := binKL_pinsker (p := r + ε) (q := r) (by linarith) hr1 hr (by linarith)
  simpa using h

end SteinGate
