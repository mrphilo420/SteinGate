/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The finite maximal inequality for the bivariate CvM grid

The bivariate independence CvM test reduces to the grid-point control `hD`:
the discrepancy `|F̂(x)Ĝ(y) - Ĥ(x,y)|` is bounded by `D + 2/n` everywhere once it is
bounded by `D` at the `(n+1)²` order-statistic corners. This file proves the
measure-theoretic maximal step: a finite per-corner tail budget yields a bound on
the probability that *some* corner exceeds `D`, and a total budget below one
produces a realisation on which every corner is below `D`.

The remaining input is the per-corner concentration inequality itself
(McDiarmid / hypergeometric tail for the rank-restricted rectangle count). That
inequality is not in Mathlib and is deliberately not assumed here.

The shortest literature route is not full McDiarmid. Condition on the `X` sample: the
rank-restricted rectangle count `C(k,l)` is then hypergeometric (a uniform `l`-subset of
the `n` `Y`-ranks intersected with a fixed `k`-set). Hoeffding's sampling-without-replacement
inequality (Hoeffding 1963, Theorem 4; Serfling 1974; Bardenet--Maillard 2015) gives
`P(|C - k l / n| >= t) <= 2 exp(-2 t^2 / l)`, hence a union bound over the `(n+1)^2`
corners with `t ~ sqrt(n log n)`. This still needs a formalized finite-population tail,
but it is narrower than a full McDiarmid library.

## Roadmap

- ✔ `measureReal_exists_le_sum` — finite union bound over the corner family.
- ✔ `measureReal_not_forall_lt_le_sum` — the same bound in `hD` form.
- ✔ `exists_forall_lt_of_sum_lt_one` — a good realisation from a total budget `< 1`.
- ⏳ the per-corner McDiarmid/hypergeometric tail (separate file).
-/

import Mathlib

namespace SteinGate

open MeasureTheory

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]

/-- **Finite maximal inequality.** If each corner `i` has a tail budget
`μ.real {ω | D ≤ |Z i ω|}`, then the probability that some corner exceeds `D` is at
most the sum of the budgets. This is the elementary union bound underlying `hD`;
the mathematical content of `hD` is the per-corner budget, not this step. -/
theorem measureReal_exists_le_sum (μ : Measure Ω) (Z : κ → Ω → ℝ) (D : ℝ) :
    μ.real {ω | ∃ i, D ≤ |Z i ω|} ≤ ∑ i, μ.real {ω | D ≤ |Z i ω|} := by
  rw [show {ω | ∃ i, D ≤ |Z i ω|} = ⋃ i, {ω | D ≤ |Z i ω|} by
    ext ω
    simp]
  exact measureReal_iUnion_fintype_le _

/-- **The maximal inequality in `hD` form.** The event that not every corner is
strictly below `D` is contained in the union of the per-corner exceedance events. -/
theorem measureReal_not_forall_lt_le_sum (μ : Measure Ω) (Z : κ → Ω → ℝ) (D : ℝ) :
    μ.real {ω | ¬ ∀ i, |Z i ω| < D}
      ≤ ∑ i, μ.real {ω | D ≤ |Z i ω|} := by
  have hset : {ω | ¬ ∀ i, |Z i ω| < D} = {ω | ∃ i, D ≤ |Z i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_forall, not_lt]
  rw [hset]
  exact measureReal_exists_le_sum μ Z D

/-- **A good realisation from a total budget below one.** If the sum of the
per-corner tail budgets is strictly below one, then some `ω` has every corner
strictly below `D`. This is the exact deterministic conclusion `hD` needs once the
corner concentrations are supplied. -/
theorem exists_forall_lt_of_sum_lt_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : κ → Ω → ℝ) {D : ℝ}
    (h : ∑ i, μ.real {ω | D ≤ |Z i ω|} < 1) :
    ∃ ω, ∀ i, |Z i ω| < D := by
  by_contra hno
  push Not at hno
  have hbad : {ω | ∃ i, D ≤ |Z i ω|} = Set.univ := by
    ext ω
    simp [hno ω]
  have hle := measureReal_exists_le_sum (μ := μ) Z D
  rw [hbad] at hle
  have huniv : μ.real (Set.univ : Set Ω) = 1 := by
    simp [Measure.real]
  rw [huniv] at hle
  linarith

/-- **A good realisation from a sub-Gaussian corner budget.** If each corner obeys the
McDiarmid-type tail `2 exp(-D²/(2C))` and the total budget over the finite corner family is
below one, then some `ω` has every corner strictly below `D`. This is the exact interface
between the finite maximal inequality and the per-corner concentration theorem. -/
theorem exists_forall_lt_of_card_mul_exp_lt_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : κ → Ω → ℝ) {D C : ℝ}
    (h : ∀ i, μ.real {ω | D ≤ |Z i ω|} ≤ 2 * Real.exp (-D ^ 2 / (2 * C)))
    (hcard : (Fintype.card κ : ℝ) * (2 * Real.exp (-D ^ 2 / (2 * C))) < 1) :
    ∃ ω, ∀ i, |Z i ω| < D := by
  apply exists_forall_lt_of_sum_lt_one μ Z
  calc
    ∑ i, μ.real {ω | D ≤ |Z i ω|}
        ≤ ∑ _i : κ, 2 * Real.exp (-D ^ 2 / (2 * C)) :=
          Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card κ : ℝ) * (2 * Real.exp (-D ^ 2 / (2 * C))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ < 1 := hcard

end SteinGate
