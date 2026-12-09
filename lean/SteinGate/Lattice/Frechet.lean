/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Lemma 1 (Covariance bounds): Fréchet–Hoeffding bounds and the sharp 1/4 bound

Lean 4 artifact for the paper
"A spatial Cramér–von Mises test for independence of random fields"
(JMVA submission, `jmva/jmva_spatial_cvm.tex`).

This file formalises Lemma `lem:gamma-bound` of the paper:

* `frechet_lower`, `frechet_inter_le_left/right` — the Fréchet–Hoeffding
  copula bounds `max(0, P(A)+P(B)-1) ≤ P(A∩B) ≤ min(P(A), P(B))`;
* `abs_sub_mul_le_quarter` — the arithmetic core: any number `c` between
  the Fréchet bounds satisfies `|c - ab| ≤ 1/4`;
* `abs_indicatorCov_le_quarter` — the covariance of two indicator events
  under a probability measure is bounded by `1/4` in absolute value;
* `abs_indicatorCov_le_one` — the trivial bound `|γ| ≤ 1`;
* `quarter_bound_sharp` — sharpness: the bound `1/4` is attained
  (paper: `P(U_0 = U_t = Bernoulli(1/2))`).
-/
import Mathlib

namespace SteinGate

open MeasureTheory Set

/-! ## Arithmetic core of Lemma 1 -/

/--
**Arithmetic core of Lemma 1.** *If $a, b, c \in \mathbb{R}$ satisfy the
Fréchet–Hoeffding bounds $0 \le c$, $a + b - 1 \le c$, $c \le a$, and $c \le b$, then
$|c - a b| \le 1/4$.* Applied with $a = \mathbb{P}(A)$, $b = \mathbb{P}(B)$,
$c = \mathbb{P}(A \cap B)$ this is the sharp covariance bound for indicator variables.

**Sketch.** Prove $-1/4 \le c - ab \le 1/4$ by case analysis. *Lower bound.* Split on
whether $a + b \le 1$: in Case A, $ab \le ((a+b)/2)^2 \le 1/4$ and $c \ge 0$; in Case B,
$c \ge a + b - 1$, so $c - ab \ge (1 - a)(1 - b)$, bounded by AM-GM. *Upper bound.*
Split on whether $a \le b$: in Case C, $c - ab \le a - ab = a(1 - a) \le 1/4$; Case D is
symmetric.

**Reference.** Hoeffding (1940); Vitale (1990), *Linear Algebra Appl.* **143**, 149–159.
-/
theorem abs_sub_mul_le_quarter {a b c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : a + b - 1 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    |c - a * b| ≤ 1 / 4 := by
  -- `a ≤ 1` and `b ≤ 1` are implied: `a + b - 1 ≤ c ≤ b` forces `a ≤ 1`.
  have ha0 : 0 ≤ a := hc0.trans hca
  have hb0 : 0 ≤ b := hc0.trans hcb
  rw [abs_le]
  constructor
  · -- lower bound: a*b - c ≤ 1/4, by cases on a + b ≤ 1
    rcases le_total (a + b) 1 with hab | hab
    · -- a*b ≤ ((a+b)/2)^2 ≤ 1/4 and c ≥ 0
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
    · -- a*b - (a+b-1) = (1-a)(1-b) ≤ ((2-a-b)/2)^2 ≤ 1/4 and c ≥ a+b-1
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2)]
  · -- upper bound: c - a*b ≤ 1/4, by cases on a ≤ b
    rcases le_total a b with hab | hab
    · -- c - a*b ≤ a - a*b ≤ a(1-a) ≤ 1/4
      nlinarith [sq_nonneg (2 * a - 1), mul_nonneg ha0 (sub_nonneg.mpr hab)]
    · -- symmetric case
      nlinarith [sq_nonneg (2 * b - 1), mul_nonneg hb0 (sub_nonneg.mpr hab)]

/--
**Sharpness of the $1/4$ bound.** *The bound is attained: there exist $a, b, c$ with
$0 \le c$, $a + b - 1 \le c \le \min(a, b)$, $a, b \le 1$, and $|c - ab| = 1/4$.*
Witness $(a, b, c) = (1/2, 1/2, 1/2)$ (the paper's
$P(U_0 = U_t = \mathrm{Bernoulli}(1/2))$): $a + b - 1 = 0 \le c = 1/2 \le a = b = 1/2$,
and $|1/2 - 1/4| = 1/4$.

**Reference.** Lancaster & Salkauskas (1981), *Curve and Surface Fitting*, Academic
Press — explicit construction attaining the Fréchet–Hoeffding maximum covariance.
-/
theorem quarter_bound_sharp :
    ∃ a b c : ℝ, 0 ≤ c ∧ a + b - 1 ≤ c ∧ c ≤ a ∧ c ≤ b ∧ a ≤ 1 ∧ b ≤ 1 ∧
      |c - a * b| = 1 / 4 := by
  refine ⟨1/2, 1/2, 1/2, by norm_num, by norm_num, le_refl _, le_refl _,
    by norm_num, by norm_num, ?_⟩
  norm_num

/-! ## Measure-theoretic version -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/--
**Spatial covariance of indicators (Definition 3, event form).** *For a measure $\mu$
on $\Omega$ and events $A, B \subseteq \Omega$, the indicator covariance is*
$$\mathrm{Cov}(\mathbf{1}_A, \mathbf{1}_B) \;=\; \mathbb{P}(A \cap B) -
\mathbb{P}(A)\,\mathbb{P}(B) \;=\; \mu[A \cap B] - \mu[A] \cdot \mu[B].$$
*This is the central quantity of Lemma 1; the $1/4$ bound
(`abs_indicatorCov_le_quarter`) and the trivial bound (`abs_indicatorCov_le_one`) are
the two-sided envelope used throughout the paper.*
-/
noncomputable def indicatorCov (μ : Measure Ω) (A B : Set Ω) : ℝ :=
  μ.real (A ∩ B) - μ.real A * μ.real B

/--
**Fréchet–Hoeffding lower bound.** *For any events $A, B \subseteq \Omega$ with $B$
measurable, $\mathbb{P}(A) + \mathbb{P}(B) - 1 \le \mathbb{P}(A \cap B)$.*
Inclusion–exclusion gives
$\mathbb{P}(A \cup B) = \mathbb{P}(A) + \mathbb{P}(B) - \mathbb{P}(A \cap B) \le 1$,
hence $\mathbb{P}(A \cap B) \ge \mathbb{P}(A) + \mathbb{P}(B) - 1$. Nonnegativity of a
probability gives $\mathbb{P}(A \cap B) \ge 0$ as well.

**Reference.** Fréchet (1951); Hoeffding (1940).
-/
theorem frechet_lower [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h := measureReal_union_add_inter (μ := μ) (s := A) hB
  have h1 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith

/--
**Fréchet–Hoeffding upper bound (left).** *For any events $A, B$:
$\mathbb{P}(A \cap B) \le \mathbb{P}(A)$.* Immediate from $A \cap B \subseteq A$ and
monotonicity of the measure.

**Reference.** Fréchet (1951); Hoeffding (1940).
-/
theorem frechet_inter_le_left [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ.real (A ∩ B) ≤ μ.real A :=
  measureReal_mono inter_subset_left

/--
**Fréchet–Hoeffding upper bound (right).** *For any events $A, B$:
$\mathbb{P}(A \cap B) \le \mathbb{P}(B)$.* Symmetric to `frechet_inter_le_left`:
$A \cap B \subseteq B$.

**Reference.** Fréchet (1951); Hoeffding (1940).
-/
theorem frechet_inter_le_right [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ.real (A ∩ B) ≤ μ.real B :=
  measureReal_mono inter_subset_right

/--
**Lemma 1 (Covariance bounds), sharp form.** *For any two events $A, B$ in a
probability space with $B$ measurable,
$|\mathrm{Cov}(\mathbf{1}_A, \mathbf{1}_B)| = |\mathbb{P}(A \cap B) -
\mathbb{P}(A)\,\mathbb{P}(B)| \le 1/4$.*

**Sketch.** Apply `abs_sub_mul_le_quarter` with $a = \mathbb{P}(A)$,
$b = \mathbb{P}(B)$, $c = \mathbb{P}(A \cap B)$. The hypotheses of Lemma 1 are
precisely the Fréchet–Hoeffding bounds (`frechet_lower`, `frechet_inter_le_left`,
`frechet_inter_le_right`).

**Reference.** Fréchet (1951); Hoeffding (1940).
-/
theorem abs_indicatorCov_le_quarter [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) :
    |indicatorCov μ A B| ≤ 1 / 4 :=
  abs_sub_mul_le_quarter measureReal_nonneg (frechet_lower hB)
    (frechet_inter_le_left A B) (frechet_inter_le_right A B)

/--
**Lemma 1 (Covariance bounds), trivial form.** *For all events $A, B$:
$|\mathrm{Cov}(\mathbf{1}_A, \mathbf{1}_B)| \le 1$.*

**Sketch.** Since $0 \le \mathbb{P}(A \cap B), \mathbb{P}(A), \mathbb{P}(B) \le 1$, both
$\mathbb{P}(A \cap B)$ and $\mathbb{P}(A)\,\mathbb{P}(B)$ lie in $[0, 1]$, so their
absolute difference is at most $1$. This trivial bound is too weak for the paper's
needs; the sharp $1/4$ bound (`abs_indicatorCov_le_quarter`) is what is used.
-/
theorem abs_indicatorCov_le_one [IsProbabilityMeasure μ] (A B : Set Ω) :
    |indicatorCov μ A B| ≤ 1 := by
  have h1 : μ.real (A ∩ B) ≤ 1 := measureReal_le_one
  have h2 : (0:ℝ) ≤ μ.real (A ∩ B) := measureReal_nonneg
  have h3 : μ.real A ≤ 1 := measureReal_le_one
  have h4 : (0:ℝ) ≤ μ.real A := measureReal_nonneg
  have h5 : μ.real B ≤ 1 := measureReal_le_one
  have h6 : (0:ℝ) ≤ μ.real B := measureReal_nonneg
  rw [indicatorCov, abs_le]
  constructor <;> nlinarith

end SteinGate
