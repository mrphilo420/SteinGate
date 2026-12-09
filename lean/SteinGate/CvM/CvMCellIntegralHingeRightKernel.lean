/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact rational double-cell integral of the `max(0,y-x)` hinge kernel (item 12.22c2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c2.

**What this closes.** `CvMCellIntegralMinKernel.lean` closed `crossFactorPair`'s `cA=cB=false`
branch (`min(x,y)`) and `CvMCellIntegralMaxKernel.lean` closed the `cA=cB=true` branch
(`1-max(x,y)`). The two remaining branches are the opposite-corner "hinge" kernels
`max(0,x-y)` and `max(0,y-x)`. This file closes the `max(0,y-x)` branch only; the sibling
`max(0,x-y)` branch is being closed independently in `CvMCellIntegralHingeLeftKernel.lean`.
Proved by the **same** direct split-at-breakpoint-then-FTC technique the two existing files
use: for each of the three cell-pair cases (same cell, disjoint-left, disjoint-right), the
relevant interval integral is split at the breakpoint where `max(0,y-x)` changes branch (via
`integral_add_adjacent_intervals`), each piece is rewritten via `integral_congr` plus a
monotonicity argument (`Set.uIcc_of_le`, `max_eq_left`/`max_eq_right`), and the result is
closed via `intervalIntegral.integral_eq_sub_of_hasDerivAt` (the Fundamental Theorem of
Calculus) with an explicit antiderivative — never by chaining `integral_add`/`integral_sub`/
`integral_mul_const` combinators through the derivative step, which repeatedly hit
unification/elaboration-order failures in the two prior files. No algebraic reduction to the
already-proven `min`/`1-max` kernels was attempted, for the same reason the `1-max` file
abandoned that route: it would require establishing continuity of a parametrized inner
integral as a function of `x`, which needs as much machinery as the direct computation.

## What this closes

* **`cellIntegral_hingeRight_same`** — `∫∫_{cell i²} max(0,y-x) = (1/m)³/6`, independent of
  the cell index (the hinge value only depends on the cell's *length*, not its position)
* **`cellIntegral_hingeRight_disjoint_left`** — for `i < j`: `max(0,y-x) = y-x` throughout
  `cell i × cell j` (since `x ≤ (i+1)/m ≤ j/m ≤ y`), so the double integral collapses to
  `(1/m)·(∫_{cell j} y dy) - (1/m)·(∫_{cell i} x dx)`
* **`cellIntegral_hingeRight_disjoint_right`** — for `j < i`: `max(0,y-x) = 0` throughout
  `cell i × cell j` (since `y ≤ (j+1)/m ≤ i/m ≤ x`), so the double integral is exactly `0`
* **`cellIntegral_hingeRight`** — the unified closed form, case-split on `i = j` / `i < j` /
  `j < i` exactly like `cellIntegral_min`/`cellIntegral_oneMinusMax`

## What remains open (12.22c's continuation)

The sibling `max(0,x-y)` hinge branch (closed independently), the `d`-axis Fubini assembly
of `crossPairProb`'s cell integral from all four per-axis pieces, the `cornerCdf`-product
cross-term's cell integral, bridging all of this to the actual `cvmIndexMeasure`/
fiber-set-integral formalism `CvMStepHaarCovarianceIntegral.lean` uses, and finally the
concrete `d=2, J=3` `256×256` matrix and `256×32` head basis.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Real intervalIntegral

/-- **The same-cell integral**: `∫_{[p,p+L]²} max(0,y-x) dx dy = L³/6`, independent of `p`.
Proved directly, splitting the inner integral (over `y`, for fixed `x`) at the breakpoint
`y = x` where `max(0,y-x)` changes branch: for `y ≤ x` the hinge is `0`, for `y ≥ x` it is
`y - x`. Same technique `CvMCellIntegralMinKernel.cellIntegral_min_same` uses. -/
theorem cellIntegral_hingeRight_same (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (i : ℝ) / m..((i : ℝ) + 1) / m, max 0 (y - x)) =
      (1 / (m : ℝ)) ^ 3 / 6 := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  set p : ℝ := (i : ℝ) / m with hpdef
  have hpq : ((i:ℝ)+1)/m = p + 1/m := by rw [hpdef]; ring
  rw [hpq]
  have hinner : ∀ x ∈ Set.Icc p (p + 1/m), (∫ y in p..(p+1/m), max 0 (y - x)) =
      (p+1/m)^2/2 - x*(p+1/m) + x^2/2 := by
    intro x hx
    have hcont : Continuous (fun y : ℝ => max 0 (y - x)) := by fun_prop
    have hsplit : (∫ y in p..x, max 0 (y - x)) + (∫ y in x..(p+1/m), max 0 (y - x)) =
        ∫ y in p..(p+1/m), max 0 (y - x) :=
      integral_add_adjacent_intervals (hcont.intervalIntegrable p x)
        (hcont.intervalIntegrable x (p+1/m))
    have hleft : (∫ y in p..x, max 0 (y - x)) = 0 := by
      have h1 : (∫ y in p..x, max 0 (y - x)) = ∫ _y in p..x, (0:ℝ) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.1] at hy
        show max 0 (y - x) = 0
        exact max_eq_left (by linarith [hy.2])
      rw [h1, intervalIntegral.integral_const]; ring
    have hright : (∫ y in x..(p+1/m), max 0 (y - x)) =
        (p+1/m)^2/2 - x*(p+1/m) + x^2/2 := by
      have h1 : (∫ y in x..(p+1/m), max 0 (y - x)) = ∫ y in x..(p+1/m), (y - x) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.2] at hy
        show max 0 (y - x) = y - x
        exact max_eq_right (by linarith [hy.1])
      rw [h1, intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable _ _)
        intervalIntegrable_const]
      rw [integral_id, intervalIntegral.integral_const]; ring
    rw [← hsplit, hleft, hright]; ring
  rw [integral_congr (g := fun x => (p+1/m)^2/2 - x*(p+1/m) + x^2/2) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (by linarith [one_div_pos.mpr hmR] :
      p ≤ p + 1/m)] at hx))]
  have hderiv : ∀ x ∈ Set.uIcc p (p+1/m),
      HasDerivAt (fun t : ℝ => (p+1/m)^2*t/2 - (p+1/m)*t^2/2 + t^3/6)
        ((p+1/m)^2/2 - x*(p+1/m) + x^2/2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (p+1/m)^2*t/2) ((p+1/m)^2/2) x := by
      have hd := (hasDerivAt_id x).const_mul ((p+1/m)^2/2)
      have hfeq : (fun y : ℝ => (p+1/m)^2/2 * id y) = (fun t : ℝ => (p+1/m)^2*t/2) := by
        funext t; simp; ring
      rw [hfeq] at hd
      have hveq : (p+1/m)^2/2 * (1:ℝ) = (p+1/m)^2/2 := by ring
      rwa [hveq] at hd
    have h2 : HasDerivAt (fun t : ℝ => (p+1/m)*t^2/2) ((p+1/m)*x) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul ((p+1/m)/2)
      have hfeq : (fun y : ℝ => (p+1/m)/2 * y^2) = (fun t : ℝ => (p+1/m)*t^2/2) := by
        funext t; ring
      rw [hfeq] at hd
      have hveq : (p+1/m)/2 * ((2:ℕ) * x^(2-1)) = (p+1/m)*x := by push_cast; ring
      rwa [hveq] at hd
    have h3 : HasDerivAt (fun t : ℝ => t^3/6) (x^2/2) x := by
      have hd := (hasDerivAt_pow 3 x).div_const 6
      exact hd.congr_deriv (by push_cast; ring)
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (p+1/m)^2/2 - x*(p+1/m) + x^2/2) volume p (p+1/m) :=
    (by fun_prop : Continuous
      (fun x : ℝ => (p+1/m)^2/2 - x*(p+1/m) + x^2/2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **The disjoint-cells integral, left case**: for `i < j`, `max(0,y-x) = y-x` throughout
`cell i × cell j` (since `x ≤ (i+1)/m ≤ j/m ≤ y`), so the double integral collapses to
`(1/m)·(∫_{cell j} y dy) - (1/m)·(∫_{cell i} x dx)`. -/
theorem cellIntegral_hingeRight_disjoint_left (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hij : (i : ℕ) < j) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (y - x)) =
      (1/(m:ℝ)) * (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2)
        - (1/(m:ℝ)) * (((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2) := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hijR : ((i:ℝ)+1) ≤ (j:ℝ) := by exact_mod_cast hij
  have hcellle : ∀ k : ℕ, (k:ℝ)/m ≤ ((k:ℝ)+1)/m := fun k => by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  have hle : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m), ∀ y ∈ Set.Icc ((j:ℝ)/m) (((j:ℝ)+1)/m),
      x ≤ y := by
    intro x hx y hy
    have h1 : x ≤ ((i:ℝ)+1)/m := hx.2
    have h2 : ((i:ℝ)+1)/m ≤ (j:ℝ)/m := by rw [div_le_div_iff_of_pos_right hmR]; linarith
    have h3 : (j:ℝ)/m ≤ y := hy.1
    linarith
  have hinner : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m),
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (y - x)) =
        ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2 - x * (1/(m:ℝ)) := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (y - x)) =
        ∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (y - x) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show max 0 (y - x) = y - x
      exact max_eq_right (by linarith [hle x hx y hy])
    rw [h1, intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable _ _)
      intervalIntegrable_const]
    rw [integral_id, intervalIntegral.integral_const]; ring
  rw [integral_congr (g := fun x => ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2 - x * (1/(m:ℝ)))
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun x : ℝ => x * (1/(m:ℝ)))).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  ring

/-- **The disjoint-cells integral, right case**: for `j < i`, `max(0,y-x) = 0` throughout
`cell i × cell j` (since `y ≤ (j+1)/m ≤ i/m ≤ x`), so the double integral is exactly `0`. -/
theorem cellIntegral_hingeRight_disjoint_right (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hji : (j : ℕ) < i) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (y - x)) = 0 := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hjiR : ((j:ℝ)+1) ≤ (i:ℝ) := by exact_mod_cast hji
  have hcellle : ∀ k : ℕ, (k:ℝ)/m ≤ ((k:ℝ)+1)/m := fun k => by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  have hge : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m), ∀ y ∈ Set.Icc ((j:ℝ)/m) (((j:ℝ)+1)/m),
      y ≤ x := by
    intro x hx y hy
    have h1 : y ≤ ((j:ℝ)+1)/m := hy.2
    have h2 : ((j:ℝ)+1)/m ≤ (i:ℝ)/m := by rw [div_le_div_iff_of_pos_right hmR]; linarith
    have h3 : (i:ℝ)/m ≤ x := hx.1
    linarith
  have hinner : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m),
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (y - x)) = 0 := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (y - x)) =
        ∫ _y in (j:ℝ)/m..((j:ℝ)+1)/m, (0:ℝ) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show max 0 (y - x) = 0
      exact max_eq_left (by linarith [hge x hx y hy])
    rw [h1, intervalIntegral.integral_const]; ring
  rw [integral_congr (g := fun _ => (0:ℝ))
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_const]; ring

/-- **The unified closed form**: case-split on whether `i = j`, `i < j`, or `j < i`. -/
theorem cellIntegral_hingeRight (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (y - x)) =
      if i = j then
        (1/(m:ℝ)) ^ 3 / 6
      else if (i : ℕ) < j then
        (1/(m:ℝ)) * (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2)
          - (1/(m:ℝ)) * (((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2)
      else
        0 := by
  rcases eq_or_ne i j with hij | hij
  · simp only [hij]
    exact hij ▸ cellIntegral_hingeRight_same m hm j
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · rw [ite_eq_left hlt]
      exact cellIntegral_hingeRight_disjoint_left m hm i j hlt
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact cellIntegral_hingeRight_disjoint_right m hm i j hgt

end SteinGate
