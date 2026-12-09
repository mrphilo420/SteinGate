/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Radial Integral ∫₁^∞ r^{1−θ} log r dr and the Sharp Threshold θ > 2

**Main result.** *The radial integral $\int_1^\infty r^{1-\theta} \log r\, dr$
converges **iff** $\theta > 2$.* This is Steps 4–5 of the proof of Theorem 1
(`thm:integrability`) in the paper *A spatial Cramér–von Mises test for independence
of random fields*: after the 2D polar reduction, integrability of the covariance tail
reduces to this one-dimensional radial integral, and the threshold $\theta > 2$ in
Assumption 1 is **sharp**.

**Keystones.**
- `log_le_rpow_div` — $\log x \le x^\varepsilon / \varepsilon$ for $x \ge 1$, $\varepsilon > 0$.
- `integrableOn_rpow_mul_log` — convergence for $\theta > 2$.
- `not_integrableOn_rpow_mul_log` — divergence for $\theta \le 2$.
- `integrableOn_rpow_mul_log_iff` — the sharp threshold, as an iff.

**Reference.** W. Rudin (1976), *Principles of Mathematical Analysis*, 3rd ed.,
Theorem 4.28 ($\log y \le y - 1$); T. M. Apostol (1974), *Mathematical Analysis*, 2nd
ed., Theorems 8.27–8.28 (comparison and $p$-integrals).
-/
import Mathlib

namespace SteinGate

open MeasureTheory Set Real Filter

/--
**Logarithmic-vs-polynomial sub-growth inequality.** *For $x \ge 1$ and
$\varepsilon > 0$, $\log x \le x^\varepsilon / \varepsilon$.* Standard sub-polynomial
growth of the logarithm; used to absorb Rio's logarithmic factor in the next lemma.
Sketch: apply $\log y \le y - 1$ at $y = x^\varepsilon > 0$ to get
$\varepsilon \log x = \log(x^\varepsilon) \le x^\varepsilon - 1 \le x^\varepsilon$, then
divide by $\varepsilon$.
-/
theorem log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (rpow_pos_of_pos hx0 ε)
  rw [Real.log_rpow hx0] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  calc Real.log x = ε * Real.log x / ε := by field_simp
    _ ≤ x ^ ε / ε := by gcongr

/--
**Convergence half of the paper's Step 5.** *For $\theta > 2$, the radial integrand
$r \mapsto r^{1-\theta} \log r$ is integrable on $(1, \infty)$.* Sketch: set
$\varepsilon := (\theta - 2)/2 > 0$. By `log_le_rpow_div`,
$r^{1-\theta} \log r \le \varepsilon^{-1} r^{1-\theta+\varepsilon}$ on $[1, \infty)$, and
the exponent satisfies $1 - \theta + \varepsilon = -\theta/2 < -1$, giving convergence
by the $p$-integral comparison.
-/
theorem integrableOn_rpow_mul_log {θ : ℝ} (hθ : 2 < θ) :
    IntegrableOn (fun r : ℝ => r ^ (1 - θ) * Real.log r) (Ioi 1) := by
  set ε : ℝ := (θ - 2) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hexp : 1 - θ + ε < -1 := by rw [hε_def]; linarith
  have hbase : IntegrableOn (fun r : ℝ => ε⁻¹ * r ^ (1 - θ + ε)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp one_pos).const_mul _
  apply hbase.integrable.mono'
  · -- a.e.-strong measurability via continuity on `(1, ∞)`
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt (lt_trans one_pos hr)
    exact ((Real.continuousAt_rpow_const r _ (Or.inl hr0)).mul
      (Real.continuousAt_log hr0)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : (1:ℝ) ≤ r := le_of_lt hr
    have hr0 : (0:ℝ) < r := lt_of_lt_of_le one_pos hr1
    have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hpow : (0:ℝ) ≤ r ^ (1 - θ) := (rpow_pos_of_pos hr0 _).le
    rw [Real.norm_of_nonneg (mul_nonneg hpow hlog)]
    calc r ^ (1 - θ) * Real.log r
        ≤ r ^ (1 - θ) * (r ^ ε / ε) := by
          exact mul_le_mul_of_nonneg_left (log_le_rpow_div hr1 hε) hpow
      _ = ε⁻¹ * (r ^ (1 - θ) * r ^ ε) := by ring
      _ = ε⁻¹ * r ^ (1 - θ + ε) := by rw [← Real.rpow_add hr0]

/--
**Divergence half of the paper's Step 5.** *For $\theta \le 2$, the radial integral
$\int_1^\infty r^{1-\theta} \log r\, dr$ diverges: the threshold $\theta > 2$ in
Assumption 1 is sharp.* Sketch: on $(e, \infty) \subseteq (1, \infty)$ we have
$\log r \ge 1$, so $r^{1-\theta} \le r^{1-\theta} \log r$; but the pure power
$\int_e^\infty r^{1-\theta}\, dr$ is the $p$-integral with $p = \theta - 1 \le 1$, which
diverges. Contradiction with the assumed integrability; then
`integrableOn_Ioi_rpow_iff` finishes.
-/
theorem not_integrableOn_rpow_mul_log {θ : ℝ} (hθ : θ ≤ 2) :
    ¬ IntegrableOn (fun r : ℝ => r ^ (1 - θ) * Real.log r) (Ioi 1) := by
  intro h
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  -- restrict to `(e, ∞)`, where `log r ≥ 1` dominates the pure power
  have h' : IntegrableOn (fun r : ℝ => r ^ (1 - θ)) (Ioi (Real.exp 1)) := by
    have hsub : Ioi (Real.exp 1) ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi he1.le
    apply (h.mono_set hsub).integrable.mono'
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro r hr
      have hr0 : r ≠ 0 := ne_of_gt (lt_trans (Real.exp_pos 1) hr)
      exact (Real.continuousAt_rpow_const r _ (Or.inl hr0)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : (1:ℝ) < r := lt_trans he1 hr
      have hr0 : (0:ℝ) < r := lt_trans one_pos hr1
      have hlog : 1 ≤ Real.log r := by
        rw [Real.le_log_iff_exp_le hr0]
        exact le_of_lt hr
      have hpow : (0:ℝ) ≤ r ^ (1 - θ) := (rpow_pos_of_pos hr0 _).le
      rw [Real.norm_of_nonneg hpow]
      calc r ^ (1 - θ) = r ^ (1 - θ) * 1 := by ring
        _ ≤ r ^ (1 - θ) * Real.log r := by
            exact mul_le_mul_of_nonneg_left hlog hpow
  rw [integrableOn_Ioi_rpow_iff (Real.exp_pos 1)] at h'
  linarith

/--
**The paper's Step 5, sharp form (the iff threshold).** *The radial integral
$\int_1^\infty r^{1-\theta} \log r\, dr$ converges **iff** $\theta > 2$.* The forward
direction ($\Leftarrow$) is `integrableOn_rpow_mul_log`; the reverse ($\Rightarrow$) is
the contrapositive of `not_integrableOn_rpow_mul_log`. Hence the paper's Assumption 1
is **the exact integrability threshold in $\mathbb{R}^2$**, as claimed.
-/
theorem integrableOn_rpow_mul_log_iff {θ : ℝ} :
    IntegrableOn (fun r : ℝ => r ^ (1 - θ) * Real.log r) (Ioi 1) ↔ 2 < θ := by
  constructor
  · intro h
    by_contra hc
    exact not_integrableOn_rpow_mul_log (le_of_not_gt hc) h
  · exact integrableOn_rpow_mul_log

end SteinGate
