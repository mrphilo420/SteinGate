/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Theorem S4: Truncated Bootstrap Sum and Its Remainder

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields", supplementary material
(Theorem `thm:opnorm-bootstrap` and the implementation remark,
truncation `J = 200`).

This file constructs the paper's truncated second-difference bootstrap
sum $S_J = \sum_{j < J} c_j \xi_j$ for an abstract sequence of *centered,
square-integrable, pairwise-independent* summands $\xi_j$ with
$\mathrm{Var}(\xi_j) = 2$ — the paper's $\xi_j = Z_j^2 - 1$ for
$Z_j \sim \mathcal{N}(0,1)$ is exactly such a sequence — and proves
the quantitative facts that the released simulation code ($J = 200$)
relies on:

* `integral_bootSum`     — $\mathbb{E}[S_J] = 0$.
* `variance_bootSum`     — $\mathrm{Var}(S_J) = 2 \sum_{j < J} c_j^2$.
* `integral_bootRem`, `variance_bootRem` — the truncation remainder
  $S_J - S_B = \sum_{j \in [B, J)} c_j \xi_j$ is centered with variance
  $2 \sum_{j \in [B, J)} c_j^2$.
* `variance_bootRem_le`  — $\mathrm{Var}(S_J - S_B) \le \mathrm{remainderVar}(B)$ (the
  infinite-tail bound of `BorelCantelli.lean`).
* `bootRem_chebyshev`    — $\mathbb{P}(\varepsilon \le |S_J - S_B|) \le
  \mathrm{remainderVar}(B) / \varepsilon^2$ (the paper's truncation-error bound, fully
  unconditional).

Together with `bootstrap_remainder_tendsto_ae_of_variance`
(`BorelCantelli.lean`), the only remaining classical input for the
Gaussian instantiation is $\mathbb{E}[Z^4] = 3$ (equivalently
$\mathrm{Var}(Z^2 - 1) = 2$), which gives the hypothesis `hvar` below;
the fourth-moment formula for `gaussianReal` is not yet in Mathlib
(roadmap item).
-/
import Mathlib
import SteinGate.Bootstrap.BorelCantelli

namespace SteinGate

open Real MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : ℕ → Ω → ℝ}

/--
**Truncated second-difference bootstrap sum.** *$S_J(\omega) := \sum_{j < J} c_j\,
\xi_j(\omega)$ — the finite truncation of the bootstrap series* (paper:
$\xi_j = Z_j^2 - 1$).
-/
noncomputable def bootSum (ξ : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range J, c j * ξ j ω

/--
**Truncation remainder.** *$S_J(\omega) - S_B(\omega) = \sum_{j \in [B, J)} c_j\,
\xi_j(\omega)$ — the tail of the truncated bootstrap between indices $B$ and $J$.*
-/
noncomputable def bootRem (ξ : ℕ → Ω → ℝ) (B J : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Ico B J, c j * ξ j ω

omit [MeasurableSpace Ω] in
/--
**Additivity of the truncated sum and remainder.** *$S_B + R_{B, J} = S_J$ for
$B \le J$ (componentwise).*

**Sketch:** Direct splitting of the sum
$\sum_{j < J} c_j \xi_j = \sum_{j < B} c_j \xi_j + \sum_{B \le j < J} c_j \xi_j$.
-/
theorem bootSum_add_bootRem {B J : ℕ} (hBJ : B ≤ J) (ω : Ω) :
    bootSum ξ B ω + bootRem ξ B J ω = bootSum ξ J ω :=
  Finset.sum_range_add_sum_Ico _ hBJ

section Moments

variable (hmem : ∀ j, MemLp (ξ j) 2 P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)

include hmem hmean in
/--
**Centeredness of the truncated sum.** *$\mathbb{E}[S_J] = 0$.*

**Sketch:** By linearity of the integral and the centered hypothesis
$\mathbb{E}[\xi_j] = 0$: $\mathbb{E}[S_J] = \sum_{j < J} c_j \mathbb{E}[\xi_j] = 0$.
-/
theorem integral_bootSum (J : ℕ) : ∫ ω, bootSum ξ J ω ∂P = 0 := by
  unfold bootSum
  rw [integral_finsetSum _ fun j _ =>
    ((hmem j).integrable one_le_two).const_mul (c j)]
  simp only [integral_const_mul, hmean, mul_zero, sum_const_zero]

include hmem hmean in
/--
**Centeredness of the remainder.** *$\mathbb{E}[R_{B, J}] = 0$ for all $B \le J$.* Same
argument as `integral_bootSum`.
-/
theorem integral_bootRem (B J : ℕ) : ∫ ω, bootRem ξ B J ω ∂P = 0 := by
  unfold bootRem
  rw [integral_finsetSum _ fun j _ =>
    ((hmem j).integrable one_le_two).const_mul (c j)]
  simp only [integral_const_mul, hmean, mul_zero, sum_const_zero]

variable (hindep : Pairwise fun i j => IndepFun (ξ i) (ξ j) P)
variable (hvar : ∀ j, variance (ξ j) P = 2)

omit [IsProbabilityMeasure P] in
include hmem hindep hvar in
/--
**Variance over an arbitrary index window.** *For any finite index set $s \subseteq \mathbb{N}$:*

$$\mathrm{Var}\biggl(\sum_{j \in s} c_j \xi_j\biggr) \;=\; 2 \sum_{j \in s} c_j^2.$$

**Sketch:** Two facts are used: (a) $\mathrm{Var}(c X) = c^2 \mathrm{Var}(X)$ for any
constant $c$; (b) the variance of a sum of independent random variables equals the sum
of variances (the cross-terms vanish).
-/
theorem variance_weighted_sum (s : Finset ℕ) :
    variance (fun ω => ∑ j ∈ s, c j * ξ j ω) P = 2 * ∑ j ∈ s, c j ^ 2 := by
  have hsum : variance (∑ j ∈ s, fun ω => c j * ξ j ω) P
      = ∑ j ∈ s, variance (fun ω => c j * ξ j ω) P := by
    apply IndepFun.variance_sum
    · exact fun j _ => (hmem j).const_mul (c j)
    · intro i hi j hj hij
      exact ((hindep hij).comp (measurable_const_mul (c i))
        (measurable_const_mul (c j)))
  have heq : (fun ω => ∑ j ∈ s, c j * ξ j ω) = ∑ j ∈ s, fun ω => c j * ξ j ω := by
    funext ω; simp
  rw [heq, hsum]
  rw [Finset.mul_sum]
  congr 1
  funext j
  rw [variance_const_mul, hvar j]
  ring

omit [IsProbabilityMeasure P] in
include hmem hindep hvar in
/--
**Variance of $S_J$.** *$\mathrm{Var}(S_J) = 2 \sum_{j < J} c_j^2$ — paper, Lemma S2
corrected form at finite truncation.*

**Reference.** Feller, *Vol. II*, §V.8 (variance of a sum of independent random variables).
-/
theorem variance_bootSum (J : ℕ) :
    variance (bootSum ξ J) P = 2 * ∑ j ∈ range J, c j ^ 2 :=
  variance_weighted_sum hmem hindep hvar _

omit [IsProbabilityMeasure P] in
include hmem hindep hvar in
/--
**Variance of the remainder $R_{B, J}$.** *$\mathrm{Var}(R_{B, J}) =
2 \sum_{j \in [B, J)} c_j^2$.* Apply `variance_weighted_sum` to the index window
$[B, J)$.
-/
theorem variance_bootRem (B J : ℕ) :
    variance (bootRem ξ B J) P = 2 * ∑ j ∈ Ico B J, c j ^ 2 :=
  variance_weighted_sum hmem hindep hvar _

omit [IsProbabilityMeasure P] in
include hmem hindep hvar in
/--
**Domination by the infinite-tail variance.** *$\mathrm{Var}(R_{B, J}) \le
2 \sum_{j \ge B} c_j^2 =: \mathrm{remainderVar}(B)$ for all $B \le J$.*

**Sketch:** From `variance_bootRem`, shift the index $j = B + i$:
$\sum_{j \in [B, J)} c_j^2 = \sum_{i=0}^{J - B - 1} c_{B + i}^2$. Since $\sum c_n^2$
converges (Eigenvalues.lean `summable_c_sq`), the partial sum of a convergent series of
non-negative terms is bounded above by the full series sum.

**Reference.** Apostol (1974), *Mathematical Analysis*, 2nd ed., §8.14.
-/
theorem variance_bootRem_le (B J : ℕ) :
    variance (bootRem ξ B J) P ≤ remainderVar B := by
  rw [variance_bootRem hmem hindep hvar]
  unfold remainderVar
  have h1 : ∑ j ∈ Ico B J, c j ^ 2
      = ∑ i ∈ range (J - B), c (B + i) ^ 2 :=
    Finset.sum_Ico_eq_sum_range _ _ _
  have h2 : ∑ i ∈ range (J - B), c (B + i) ^ 2 ≤ ∑' i, c (i + B) ^ 2 := by
    have hs : Summable (fun i => c (i + B) ^ 2) :=
      (summable_nat_add_iff B).mpr summable_c_sq
    calc ∑ i ∈ range (J - B), c (B + i) ^ 2
        = ∑ i ∈ range (J - B), c (i + B) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.add_comm]
      _ ≤ ∑' i, c (i + B) ^ 2 :=
          hs.sum_le_tsum _ (fun i _ => sq_nonneg _)
  linarith [h1 ▸ h2]

include hmem hindep hvar hmean in
/--
**The paper's truncation-error bound (unconditional).** *For all $B \le J$ and $\varepsilon > 0$:*

$$\mathbb{P}\bigl(\varepsilon \le |R_{B, J}|\bigr) \;\le\;
\frac{\mathrm{remainderVar}(B)}{\varepsilon^2}.$$

The released code uses $J = 200$; numerically $\mathrm{remainderVar}(200) < 10^{-5}$,
and the supplement remarks that the truncation error is far below Monte-Carlo noise.

**Sketch:** Apply Chebyshev's inequality (`chebyshev_remainder` in `Bootstrap.lean`) to
the centered random variable $R_{B, J}$ (`integral_bootRem`):
$\mathbb{P}(|R_{B, J}| \ge \varepsilon) \le \mathrm{Var}(R_{B, J}) / \varepsilon^2 \le
\mathrm{remainderVar}(B) / \varepsilon^2$.

**Reference.** Chebyshev (1867); Billingsley (1995), Theorem 5.6.
-/
theorem bootRem_chebyshev (B J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |bootRem ξ B J ω|} ≤
      ENNReal.ofReal (remainderVar B / ε ^ 2) := by
  have hmemR : MemLp (bootRem ξ B J) 2 P := by
    unfold bootRem
    exact memLp_finsetSum _ fun j _ => (hmem j).const_mul (c j)
  have hch := meas_ge_le_variance_div_sq hmemR hε
  rw [integral_bootRem hmem hmean] at hch
  simp only [sub_zero] at hch
  calc P {ω | ε ≤ |bootRem ξ B J ω|}
      ≤ ENNReal.ofReal (variance (bootRem ξ B J) P / ε ^ 2) := hch
    _ ≤ ENNReal.ofReal (remainderVar B / ε ^ 2) := by
        gcongr
        exact variance_bootRem_le hmem hindep hvar B J

end Moments

end SteinGate
