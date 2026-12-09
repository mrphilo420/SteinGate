/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Eigenvalue Structure of the Optimal-Normal Weight (Supplementary Lemmas S1–S3)

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for
independence of random fields", supplementary material
(`jmva/supplementary_proofs.tex`).

This file formalises the eigenvalue structure of the **optimal-normal
weight operator** $T_W$ in the idealised form $\lambda_j = 1/j$
(Genest, Nešlehová & Plante, 2007, Theorem 3.1 gives
$\lambda_j = 1/j + O(1/j^2)$; here we work with the exact model
sequence).  Keystones:

* `not_summable_lam` — $\sum \lambda_j = \infty$ (harmonic divergence; Lemma S1).
* `hasSum_lam_sq`    — $\sum \lambda_j^2 = \pi^2/6$ (Basel; Lemma S1 / S3).
* `hasSum_c`         — $\sum c_j = 1$ (telescoping of $c_j = \lambda_j - \lambda_{j+1}$; Lemma S2).
* `hasSum_c_sq`      — $\sum c_j^2 = \pi^2/3 - 3 \approx 0.2899$ (corrected Lemma S2).

**Correction to the supplement.** The supplementary material originally
asserted $\sum c_j^2 = 1$ ("Parseval") and hence $\mathrm{Var}(S^{(2)}) = 2$.
For the model sequence $\lambda_j = 1/j$ this is **false**: the
kernel-verified value is

$$\sum_{j \ge 1} \left(\tfrac{1}{j} - \tfrac{1}{j+1}\right)^2 = \sum \tfrac{1}{[j(j+1)]^2}
= \tfrac{\pi^2}{3} - 3,$$

so $\mathrm{Var}(S^{(2)}) = 2(\pi^2/3 - 3) \approx 0.5798$, not $2$.  The
lemma `sum_c_sq_ne_one` refutes the claimed value.  (The error does not
affect the bootstrap-consistency theorem, which only uses summability of
$c_j^2$ and the vanishing of its tails — both established here.)
-/
import Mathlib

namespace SteinGate

open Real Filter Finset Topology

/--
**Idealised optimal-normal eigenvalues.** *The model sequence $\lambda_j := 1/j$ for
$j \ge 1$, indexed in Lean by $\text{lam}(n) := 1/(n+1)$ for $n : \mathbb{N}$ (so
$\text{lam}(0) = \lambda_1 = 1$).* This is the idealised eigenvalue sequence of the
optimal-normal weight operator $T_W$ (Genest, Nešlehová & Plante, 2007, Theorem 3.1
gives $\lambda_j = 1/j + O(1/j^2)$); the supplement works with the exact form
$\lambda_j = 1/j$.
-/
noncomputable def lam (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/--
**Second differences of the eigenvalue sequence.** *$c_j := \lambda_j - \lambda_{j+1}$,
the telescoping increments used in the bootstrap statistic
$S^{(2)} = \sum_j c_j (Z_j^2 - 1)$.* Absorbs the limit $c_J = \lambda_J$ as
$J \to \infty$.
-/
noncomputable def c (n : ℕ) : ℝ := lam n - lam (n + 1)

/-- **Boundary value.** *$\lambda_1 = 1$ (in Lean indexing: `lam 0 = 1`).* Used in the
telescoping of `hasSum_c`. -/
private theorem lam_zero : lam 0 = 1 := by simp [lam]

/-- **Strict positivity of $\lambda_j$.** *$\lambda_j > 0$ for all $j$.* -/
private theorem lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam; positivity

/--
**Closed form for the second differences.** *$c_j = \lambda_j - \lambda_{j+1} =
1 / [j(j+1)]$; in Lean indexing $c(n) = 1 / [(n+1)(n+2)]$.* Immediate from
$\frac{1}{n+1} - \frac{1}{n+2} = \frac{1}{(n+1)(n+2)}$.
-/
theorem c_eq (n : ℕ) : c n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  unfold c lam
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/--
**Non-negativity of the second differences.** *$c_j \ge 0$ for all $j$, since
$\lambda_j = 1/j$ is decreasing in $j$.* Used throughout to upgrade partial sums to
series sums (the `hasSum_iff_tendsto_nat_of_nonneg` route in `hasSum_c`).
-/
theorem c_nonneg (n : ℕ) : 0 ≤ c n := by
  rw [c_eq]; positivity

/--
**Product identity $\lambda_j \lambda_{j+1} = c_j$.** *$(1/j)(1/(j+1)) = 1/j - 1/(j+1)$ —
the algebraic identity that makes the corrected $\sum c_j^2$ computation a three-line
affair in `hasSum_c_sq`.* This is the engine behind the rewrite `c_sq_eq`.
-/
private theorem lam_mul_lam_succ (n : ℕ) : lam n * lam (n + 1) = c n := by
  rw [c_eq]
  unfold lam
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/--
**$\lambda_j \to 0$.** *The eigenvalue sequence vanishes at infinity:*
$\lim_{j \to \infty} \lambda_j = \lim_{j \to \infty} 1/j = 0$. The supplement uses this to
close the telescoping in `hasSum_c` below.
-/
theorem lam_tendsto_zero : Tendsto lam atTop (𝓝 0) := by
  unfold lam
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/--
**Lemma S1, divergence half.** *The harmonic series
$\sum_{j \ge 1} \lambda_j = \sum_{j \ge 1} 1/j$ diverges to $+\infty$.*

**Sketch:** By Cauchy condensation: $\sum 1/j$ diverges iff $\sum 2^n / 2^n = \sum 1$
diverges, which is immediate. Equivalently, group partial sums
$S_{2^k} = \sum_{j=1}^{2^k} 1/j \ge k/2$.

**Reference.** Knopp (1928), *Theory and Application of Infinite Series*, §13.
-/
theorem not_summable_lam : ¬ Summable lam := by
  intro h
  have h' : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    convert h using 1 <;> first | rfl | (funext n; unfold lam; push_cast; ring)
  exact Real.not_summable_one_div_natCast h'

/--
**Lemma S1 / S3, Basel-sum half.** *$\sum_{j \ge 1} \lambda_j^2 = \sum_{j \ge 1} 1/j^2 =
\pi^2/6$ — the Euler 1736 Basel evaluation.*

**Sketch:** Mathlib's `hasSum_zeta_two` already establishes
$\sum_{n \ge 1} 1/n^2 = \pi^2/6$; we shift the index by 1 via `hasSum_nat_add_iff` and
convert to the $\lambda_j^2$ form.

**Reference.** E. Sandifer (2007), *How Euler Did It*, Ch. 21 (modern account of the
Basel evaluation).
-/
theorem hasSum_lam_sq : HasSum (fun n => lam n ^ 2) (π ^ 2 / 6) := by
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (g := π ^ 2 / 6) 1).mpr
      (by simpa using hasSum_zeta_two)
    convert h using 1 <;> first | rfl | (funext n; push_cast; ring)
  convert h1 using 1; first | rfl | (funext n; unfold lam; rw [div_pow, one_pow])

/--
**Shifted Basel sum.** *$\sum_{j \ge 2} \lambda_j^2 = \pi^2/6 - 1$* — obtained from
`hasSum_lam_sq` by subtracting the $j = 1$ term $\lambda_1^2 = 1$.
-/
theorem hasSum_lam_succ_sq :
    HasSum (fun n => lam (n + 1) ^ 2) (π ^ 2 / 6 - 1) := by
  apply (hasSum_nat_add_iff (f := fun n => lam n ^ 2) 1).mpr
  have : ∑ i ∈ range 1, lam i ^ 2 = 1 := by simp [lam_zero]
  rw [this]
  convert hasSum_lam_sq using 1 <;> first | rfl | ring

/--
**Lemma S2, telescoping half.** *The partial sums
$\sum_{j=1}^{N} c_j = \lambda_1 - \lambda_{N+1} = 1 - 1/(N+1)$ telescope to
$\sum_{j=1}^\infty c_j = 1$.*

**Sketch:** Sum $c_j = \lambda_j - \lambda_{j+1}$ from $j = 1$ to $N$; everything cancels
except $\lambda_1 = 1$ and $-\lambda_{N+1}$. As $N \to \infty$, $\lambda_{N+1} \to 0$ by
`lam_tendsto_zero`, so the limit is $\lambda_1 = 1$.
-/
theorem hasSum_c : HasSum c 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg c_nonneg]
  have hps : ∀ n, ∑ i ∈ range n, c i = 1 - lam n := by
    intro n
    have h := Finset.sum_range_sub' lam n
    simpa [c, lam_zero] using h
  simp only [hps]
  simpa using tendsto_const_nhds.sub lam_tendsto_zero

/--
**Lemma S2b — algebraic expansion of $c_j^2$.** *$c_j^2 = \lambda_j^2 + \lambda_{j+1}^2 -
2\,c_j$, using the product identity $\lambda_j \lambda_{j+1} = c_j$ (from
$\frac{1}{j} \cdot \frac{1}{j+1} = \frac{1}{j} - \frac{1}{j+1}$).* This identity is the
algebraic engine that turns the corrected $\sum c_j^2$ computation into a three-line
affair in `hasSum_c_sq`.
-/
theorem c_sq_eq (n : ℕ) :
    c n ^ 2 = lam n ^ 2 + lam (n + 1) ^ 2 - 2 * c n := by
  have h := lam_mul_lam_succ n
  simp only [c] at h ⊢
  linear_combination (-2 : ℝ) * h

/--
**Lemma S2, corrected square-sum half.** *$\sum_{j \ge 1} c_j^2 = \pi^2/3 - 3 \approx 0.2899$.*

**Sketch:** Sum the identity of `c_sq_eq`:
$\sum c_j^2 = \sum \lambda_j^2 + \sum \lambda_{j+1}^2 - 2 \sum c_j
= \pi^2/6 + (\pi^2/6 - 1) - 2 = \pi^2/3 - 3$.

**Correction to the supplement.** The supplementary material originally claimed
$\sum c_j^2 = 1$ "(Parseval)"; for the model sequence $\lambda_j = 1/j$ this is
**false**. The kernel-verified value is $\pi^2/3 - 3$, so
$\mathrm{Var}(S^{(2)}) = 2(\pi^2/3 - 3) \approx 0.5798$, not $2$.
-/
theorem hasSum_c_sq :
    HasSum (fun n => c n ^ 2) (π ^ 2 / 3 - 3) := by
  have h12 := hasSum_lam_sq.add hasSum_lam_succ_sq
  have h3 : HasSum (fun n => 2 * c n) 2 := by
    simpa using hasSum_c.mul_left 2
  have h := h12.sub h3
  have heq : (fun n => c n ^ 2) =
      fun n => lam n ^ 2 + lam (n + 1) ^ 2 - 2 * c n := funext c_sq_eq
  rw [heq]
  convert h using 1 <;> first | rfl | ring

/--
**Summability of $c_j^2$.** *The series $\sum c_j^2$ converges (with value
$\pi^2/3 - 3$).* This is the engine of the bootstrap-consistency theorem
(`Bootstrap.lean`): summability implies `remainderVar B → 0`, which by Chebyshev gives
the convergence in probability of the truncation remainder.
-/
theorem summable_c_sq : Summable (fun n => c n ^ 2) :=
  hasSum_c_sq.summable

/--
**Refutation of the supplement's claim $\sum c_j^2 = 1$.** *The true value
$\pi^2/3 - 3$ is strictly less than $1/3$ (and a fortiori $\ne 1$).* Derived from
`hasSum_c_sq` by `nlinarith` against `π < 3.15`.
-/
theorem sum_c_sq_ne_one : (∑' n, c n ^ 2) ≠ 1 := by
  rw [hasSum_c_sq.tsum_eq]
  have hpi : π < 3.15 := pi_lt_d2
  have hpi0 : 0 < π := pi_pos
  nlinarith

/--
**Corrected variance of the second-difference form.** *$\mathrm{Var}(S^{(2)}) =
2 \sum_{j \ge 1} c_j^2 = 2\pi^2/3 - 6 \approx 0.5798$.* The supplement originally stated
$\mathrm{Var}(S^{(2)}) = 2$; the correct value uses the kernel-verified
$\sum c_j^2 = \pi^2/3 - 3$ from `hasSum_c_sq`.
-/
theorem second_difference_variance :
    2 * (∑' n, c n ^ 2) = 2 * π ^ 2 / 3 - 6 := by
  rw [hasSum_c_sq.tsum_eq]
  ring

end SteinGate
