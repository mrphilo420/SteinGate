/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem S4: Bootstrap Consistency (Deterministic and Chebyshev Core)

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields", supplementary material
(`jmva/supplementary_proofs.tex`, Theorem `thm:opnorm-bootstrap`).

The bootstrap-consistency proof has three ingredients:

1. **Tail vanishing of the remainder variance** —
   $\mathrm{Var}(R_B) = 2 \sum_{j > B} c_j^2 \to 0$ as $B \to \infty$ (purely
   deterministic: tails of a summable series); formalised here as
   `tendsto_tail_variance`.
2. **Chebyshev's inequality**
   $\mathbb{P}(|R_B| \ge \varepsilon) \le \mathrm{Var}(R_B) / \varepsilon^2$ —
   available in Mathlib as `ProbabilityTheory.meas_ge_le_variance_div_sq`, restated
   here as `chebyshev_remainder` in the form used by the paper.
3. **Borel–Cantelli** along a summable subsequence, giving $R_B \to 0$ a.s. and
   convergence of the bootstrap quantiles.

Steps 1–2 are fully formalised.  Step 3 (the almost-sure limit and the
quantile identification) requires the full construction of the Gaussian
sequence space and is left at statement level in the paper artifact.
-/
import Mathlib
import SteinGate.Bootstrap.Eigenvalues

namespace SteinGate

open Real Filter Topology MeasureTheory ProbabilityTheory

/--
**Truncation-remainder variance.** *$\mathrm{remainderVar}(B) := 2 \sum_{j \ge B} c_j^2$
— the paper's $\mathrm{Var}(R_B)$, with $\mathrm{Var}(c_j (Z_j^2 - 1)) = 2 c_j^2$ for
$Z_j \sim \mathcal{N}(0,1)$.* The factor of 2 is the variance of a centered $\chi^2_1$
random variable (`GaussianMoments.lean`, `variance_sq_sub_one_gaussianReal`).
-/
noncomputable def remainderVar (B : ℕ) : ℝ := 2 * ∑' j, c (j + B) ^ 2

/--
**Theorem S4, step 1 — remainder variance vanishes.**
*$\mathrm{Var}(R_B) = 2 \sum_{j > B} c_j^2 \to 0$ as $B \to \infty$.*

**Sketch:** This is the elementary fact that the tail of a summable series vanishes.
Since $\sum c_n^2$ converges (Lemma S2c of `Eigenvalues.lean`, value $\pi^2/3 - 3$), the
partial sums $S_N = \sum_{n=0}^{N} c_n^2$ form a Cauchy sequence, and
$2 S_B^{(\mathrm{tail})} < \varepsilon$ for all large $B$.

**Reference.** Apostol (1974), *Mathematical Analysis*, 2nd ed., Theorem 8.26 (tail of
a convergent series).
-/
theorem tendsto_tail_variance :
    Tendsto remainderVar atTop (𝓝 0) := by
  have h : Tendsto (fun B => ∑' j, c (j + B) ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (f := fun n => c n ^ 2)
  have h2 := h.const_mul (2 : ℝ)
  rw [mul_zero] at h2
  exact h2

/--
**Theorem S4, step 2 — Chebyshev's inequality for remainders.** *For any
square-integrable random variable $R$ on a probability space and any
$\varepsilon > 0$:*

$$\mathbb{P}\bigl(\varepsilon \le |R - \mathbb{E}[R]|\bigr) \;\le\;
\frac{\mathrm{Var}(R)}{\varepsilon^2}.$$

Applied with $R = R_B$, $\mathbb{E}[R_B] = 0$ and
$\mathrm{Var}(R_B) = \mathrm{remainderVar}(B) \to 0$ (step 1), this gives
$\mathbb{P}(|R_B| > \varepsilon) \to 0$ — the convergence in probability used in the
paper.

**Sketch:** Apply Markov's inequality to the non-negative random variable
$(R - \mathbb{E}R)^2$:
$\mathbb{P}(|R - \mathbb{E}R| \ge \varepsilon) = \mathbb{P}((R - \mathbb{E}R)^2 \ge
\varepsilon^2) \le \mathbb{E}[(R - \mathbb{E}R)^2] / \varepsilon^2 =
\mathrm{Var}(R) / \varepsilon^2$.

**Reference.** Chebyshev (1867); Billingsley (1995), *Probability and Measure*, 3rd
ed., Theorem 5.6.
-/
theorem chebyshev_remainder {Ω : Type*} [MeasureSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → ℝ) (hR : MemLp R 2 P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |R ω - P[R]|} ≤ ENNReal.ofReal (Var[R; P] / ε ^ 2) :=
  meas_ge_le_variance_div_sq hR hε

end SteinGate
