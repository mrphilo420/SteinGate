/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Instantiating the scaled grid-sandwich for the bivariate independence discrepancy

`GridSandwichScaled.lean` fixes `GridSandwich2D.lean`'s edge-hypothesis mismatch (`H` was
required to approach the constant `1`, uniformly in the other coordinate, which
`BivariateIndependenceCvM.lean`'s `jointEdf` does not do) by generalizing to row/column-
dependent bounds `MX y`/`MY x`. This file supplies the structural facts that let
`abs_sub_lt_of_grid_2d_scaled` actually apply to `H := jointEdf X Y s`,
`K := fun x y => margEdfX X s x ω * margEdfY Y s y ω`, with `MX y := margEdfY Y s y ω` and
`MY x := margEdfX X s x ω` — exactly the "row/column total" reading `GridSandwichScaled.lean`'s
own doc-comment anticipates.

**What this file closes.** Monotonicity of `H, K` in each coordinate (for fixed other
coordinate), nonnegativity, and the four bound inequalities `H, K ≤ MX y` / `H, K ≤ MY x` —
everything the abstract lemma's *non*-grid-dependent hypotheses need. All six are genuine,
short, sorry-free facts about `jointEdf`/`margEdfX`/`margEdfY`'s definitions (no probability
content, matching `BivariateIndependenceCvM.lean`'s own "no probability content anywhere"
invariant).

**What this file does NOT do.** The grid-dependent hypotheses (`h_first_x`, `h_last_x`,
`h_mesh_x`, and their `y`-analogues, plus the grid-point control `hD`) need an actual choice
of grid `q, r : ℕ → ℝ` — the natural one being the sample's own order statistics (`X`'s and
`Y`'s sorted values, each preceded by one sentinel point below the sample minimum, giving
`m = n+1` grid points and — since `jointEdf`/`margEdfX`/`margEdfY` are step functions that
only jump at observed sample values — an *exact* zero mesh `δx = δy = 0` between consecutive
grid points, not merely a small one). Building that concrete grid (via `OrderStatistics.lean`'s
`orderStat`/`Tuple.sort`, under an injectivity hypothesis on `X` and `Y` — the standard
"continuous marginals ⟹ a.s. no ties" simplifying assumption) is genuinely further work, not
attempted in this file: it needs the order-statistic monotonicity fact
(`Tuple.monotone_sort`) combined with a "no sample point strictly between consecutive order
statistics" argument, index-shifted for the sentinel. Left for a dedicated follow-up.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.CvM.GridSandwichScaled

namespace SteinGate

variable {ι Ω : Type*} {X Y : ι → Ω → ℝ}

/-! ## Monotonicity -/

theorem jointEdf_monotone_x (s : Finset ι) (y : ℝ) (ω : Ω) :
    Monotone (fun x => jointEdf X Y s x y ω) := by
  intro x₁ x₂ hx
  unfold jointEdf
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : X a ω ≤ x₁
  · simp [h1, h1.trans hx]
  · by_cases h2 : Y a ω ≤ y <;> simp [h1, h2] <;> positivity

theorem jointEdf_monotone_y (s : Finset ι) (x : ℝ) (ω : Ω) :
    Monotone (fun y => jointEdf X Y s x y ω) := by
  intro y₁ y₂ hy
  unfold jointEdf
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : Y a ω ≤ y₁
  · simp [h1, h1.trans hy]
  · by_cases h2 : X a ω ≤ x <;> simp [h1, h2] <;> positivity

theorem margEdfX_monotone (s : Finset ι) (ω : Ω) : Monotone (fun x => margEdfX X s x ω) := by
  intro x₁ x₂ hx
  unfold margEdfX
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : X a ω ≤ x₁
  · simp [h1, h1.trans hx]
  · simp [h1]; positivity

theorem margEdfY_monotone (s : Finset ι) (ω : Ω) : Monotone (fun y => margEdfY Y s y ω) := by
  intro y₁ y₂ hy
  unfold margEdfY
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : Y a ω ≤ y₁
  · simp [h1, h1.trans hy]
  · simp [h1]; positivity

theorem margProd_monotone_x (s : Finset ι) (y : ℝ) (ω : Ω) :
    Monotone (fun x => margEdfX X s x ω * margEdfY Y s y ω) := by
  intro x₁ x₂ hx
  have hY0 : 0 ≤ margEdfY Y s y ω := by unfold margEdfY; positivity
  exact mul_le_mul_of_nonneg_right (margEdfX_monotone s ω hx) hY0

theorem margProd_monotone_y (s : Finset ι) (x : ℝ) (ω : Ω) :
    Monotone (fun y => margEdfX X s x ω * margEdfY Y s y ω) := by
  intro y₁ y₂ hy
  have hX0 : 0 ≤ margEdfX X s x ω := by unfold margEdfX; positivity
  exact mul_le_mul_of_nonneg_left (margEdfY_monotone s ω hy) hX0

/-! ## Nonnegativity -/

theorem jointEdf_nonneg (s : Finset ι) (x y : ℝ) (ω : Ω) : 0 ≤ jointEdf X Y s x y ω := by
  unfold jointEdf; positivity

theorem margProd_nonneg (s : Finset ι) (x y : ℝ) (ω : Ω) :
    0 ≤ margEdfX X s x ω * margEdfY Y s y ω := by
  have h1 : 0 ≤ margEdfX X s x ω := by unfold margEdfX; positivity
  have h2 : 0 ≤ margEdfY Y s y ω := by unfold margEdfY; positivity
  exact mul_nonneg h1 h2

theorem margEdfX_nonneg (s : Finset ι) (x : ℝ) (ω : Ω) : 0 ≤ margEdfX X s x ω := by
  unfold margEdfX; positivity

theorem margEdfY_nonneg (s : Finset ι) (y : ℝ) (ω : Ω) : 0 ≤ margEdfY Y s y ω := by
  unfold margEdfY; positivity

theorem margEdfX_le_one (s : Finset ι) (x : ℝ) (ω : Ω) : margEdfX X s x ω ≤ 1 := by
  unfold margEdfX
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · rw [inv_mul_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hs)]
    calc ∑ a ∈ s, (if X a ω ≤ x then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by split <;> norm_num)
      _ = (s.card : ℝ) * 1 := by rw [Finset.sum_const]; simp

theorem margEdfY_le_one (s : Finset ι) (y : ℝ) (ω : Ω) : margEdfY Y s y ω ≤ 1 := by
  unfold margEdfY
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · rw [inv_mul_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hs)]
    calc ∑ a ∈ s, (if Y a ω ≤ y then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by split <;> norm_num)
      _ = (s.card : ℝ) * 1 := by rw [Finset.sum_const]; simp

/-! ## The bound inequalities: `H, K ≤ MX y` and `H, K ≤ MY x` -/

/-- `jointEdf`'s "row total": bounded by the `Y`-marginal at every `x` (intersection ≤
marginal — a genuine, deterministic combinatorial fact, no measure theory). -/
theorem jointEdf_le_margEdfY (s : Finset ι) (x y : ℝ) (ω : Ω) :
    jointEdf X Y s x y ω ≤ margEdfY Y s y ω := by
  unfold jointEdf margEdfY
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : X a ω ≤ x <;> by_cases h2 : Y a ω ≤ y <;> simp [h1, h2]

/-- `jointEdf`'s "column total": bounded by the `X`-marginal at every `y`. -/
theorem jointEdf_le_margEdfX (s : Finset ι) (x y : ℝ) (ω : Ω) :
    jointEdf X Y s x y ω ≤ margEdfX X s x ω := by
  unfold jointEdf margEdfX
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h1 : X a ω ≤ x <;> by_cases h2 : Y a ω ≤ y <;> simp [h1, h2]

/-- `margEdfX · margEdfY`'s row total: bounded by `margEdfY`, since `margEdfX ≤ 1`. -/
theorem margProd_le_margEdfY (s : Finset ι) (x y : ℝ) (ω : Ω) :
    margEdfX X s x ω * margEdfY Y s y ω ≤ margEdfY Y s y ω := by
  calc margEdfX X s x ω * margEdfY Y s y ω
      ≤ 1 * margEdfY Y s y ω :=
        mul_le_mul_of_nonneg_right (margEdfX_le_one s x ω) (margEdfY_nonneg s y ω)
    _ = margEdfY Y s y ω := one_mul _

/-- `margEdfX · margEdfY`'s column total: bounded by `margEdfX`, since `margEdfY ≤ 1`. -/
theorem margProd_le_margEdfX (s : Finset ι) (x y : ℝ) (ω : Ω) :
    margEdfX X s x ω * margEdfY Y s y ω ≤ margEdfX X s x ω := by
  calc margEdfX X s x ω * margEdfY Y s y ω
      ≤ margEdfX X s x ω * 1 :=
        mul_le_mul_of_nonneg_left (margEdfY_le_one s y ω) (margEdfX_nonneg s x ω)
    _ = margEdfX X s x ω := mul_one _

end SteinGate
