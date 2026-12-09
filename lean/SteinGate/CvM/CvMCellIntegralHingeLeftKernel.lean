/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact rational double-cell integral of the `max(0,x-y)` hinge kernel (item 12.22c2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c2.

**What this closes.** `CvMCellIntegralMinKernel.lean` closed `crossFactorPair`'s `cA=cB=false`
branch (`min(x,y)`) and `CvMCellIntegralMaxKernel.lean` closed the `cA=cB=true` branch
(`1-max(x,y)`). This file closes one of the two remaining opposite-corner "hinge" branches:
`max(0,x-y)`. Its sibling branch `max(0,y-x)` is closed independently, in a separate file, by a
parallel effort; the two are proved without reference to each other. Proved by the **same**
direct split-at-breakpoint-then-FTC technique the two prior files use (not via an algebraic
reduction to `min`/`max` — that shortcut was tried and abandoned for the `1-max` file because it
required establishing continuity of a parametrized inner integral as a function of `x`, which
needed exactly as much machinery as redoing the direct computation, so the direct route is used
here too).

## What this closes

* **`cellIntegral_hingeLeft_same`** — `∫∫_{cell i²} max(0,x-y) = (1/m)³/6` (independent of the
  cell index, matching the classical `∫_0^L∫_0^L max(0,u-v) = L³/6` fact restricted to a mesh
  cell)
* **`cellIntegral_hingeLeft_disjoint_left`** — for `i < j`: `x ≤ y` throughout `cell i × cell j`
  (since `x ≤ (i+1)/m ≤ j/m ≤ y`), so `max(0,x-y) = 0` identically and the double integral is `0`
* **`cellIntegral_hingeLeft_disjoint_right`** — for `j < i`: `y ≤ x` throughout `cell i × cell j`,
  so `max(0,x-y) = x-y` identically (no splitting needed) and the double integral is the plain
  difference of a linear-in-`x` outer integral and a constant inner-integral contribution
* **`cellIntegral_hingeLeft`** — the unified closed form, case-split on `i = j` / `i < j` / `j < i`

## What remains open (12.22c's continuation)

The sibling hinge branch `max(0,y-x)` (closed in parallel, elsewhere), the `d`-axis Fubini
assembly of `crossPairProb`'s cell integral from all four per-axis pieces, the `cornerCdf`-product
cross-term's cell integral, bridging all of this to the actual `cvmIndexMeasure`/fiber-set-integral
formalism `CvMStepHaarCovarianceIntegral.lean` uses, and finally the concrete `d=2, J=3` `256×256`
matrix and `256×32` head basis.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Real intervalIntegral

/-- **The same-cell integral**: `∫_{[p,p+L]²} max(0,x-y) dx dy = L³/6`, independent of `p`. Via
the same split-at-`y=x` technique `CvMCellIntegralMinKernel.cellIntegral_min_same` uses. -/
theorem cellIntegral_hingeLeft_same (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (i : ℝ) / m..((i : ℝ) + 1) / m, max 0 (x - y)) =
      (1 / (m : ℝ)) ^ 3 / 6 := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  set p : ℝ := (i : ℝ) / m with hpdef
  have hpq : ((i:ℝ)+1)/m = p + 1/m := by rw [hpdef]; ring
  rw [hpq]
  have hinner : ∀ x ∈ Set.Icc p (p + 1/m), (∫ y in p..(p+1/m), max 0 (x - y)) = (x - p)^2/2 := by
    intro x hx
    have hcont : Continuous (fun y : ℝ => max 0 (x - y)) := by fun_prop
    have hsplit : (∫ y in p..x, max 0 (x - y)) + (∫ y in x..(p+1/m), max 0 (x - y)) =
        ∫ y in p..(p+1/m), max 0 (x - y) :=
      integral_add_adjacent_intervals (hcont.intervalIntegrable p x)
        (hcont.intervalIntegrable x (p+1/m))
    have hleft : (∫ y in p..x, max 0 (x - y)) = (x - p)^2/2 := by
      have h1 : (∫ y in p..x, max 0 (x - y)) = ∫ y in p..x, (x - y) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.1] at hy
        show max 0 (x - y) = x - y
        rw [max_eq_right (by linarith [hy.2] : (0:ℝ) ≤ x - y)]
      rw [h1]
      have h2 : IntervalIntegrable (fun _y : ℝ => x) volume p x := intervalIntegrable_const
      have h3 : IntervalIntegrable (fun y : ℝ => y) volume p x :=
        (by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable p x
      rw [intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const, integral_id]
      ring
    have hright : (∫ y in x..(p+1/m), max 0 (x - y)) = 0 := by
      have h1 : (∫ y in x..(p+1/m), max 0 (x - y)) = ∫ _y in x..(p+1/m), (0:ℝ) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.2] at hy
        show max 0 (x - y) = 0
        rw [max_eq_left (by linarith [hy.1] : x - y ≤ 0)]
      rw [h1, intervalIntegral.integral_const]; ring
    rw [← hsplit, hleft, hright]; ring
  rw [integral_congr (g := fun x => (x - p)^2/2) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (by linarith [one_div_pos.mpr hmR] :
      p ≤ p + 1/m)] at hx))]
  have hderiv : ∀ x ∈ Set.uIcc p (p+1/m),
      HasDerivAt (fun t : ℝ => (t - p)^3/6) ((x - p)^2/2) x := by
    intro x _
    have hbase : HasDerivAt (fun t : ℝ => t - p) (1:ℝ) x := (hasDerivAt_id x).sub_const p
    have hd := (hbase.pow 3).div_const 6
    exact hd.congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x - p)^2/2) volume p (p+1/m) :=
    (by fun_prop : Continuous (fun x : ℝ => (x - p)^2/2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **The disjoint-cells integral, left case**: for `i < j`, `max(0,x-y) = 0` throughout
`cell i × cell j` (since `x ≤ (i+1)/m ≤ j/m ≤ y`, so `x - y ≤ 0`). -/
theorem cellIntegral_hingeLeft_disjoint_left (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hij : (i : ℕ) < j) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (x - y)) = 0 := by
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
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (x - y)) = 0 := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (x - y)) =
        ∫ _y in (j:ℝ)/m..((j:ℝ)+1)/m, (0:ℝ) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show max 0 (x - y) = 0
      rw [max_eq_left (by linarith [hle x hx y hy] : x - y ≤ 0)]
    rw [h1, intervalIntegral.integral_const]; ring
  rw [integral_congr (g := fun _ => (0:ℝ)) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_const]; ring

/-- **The disjoint-cells integral, right case**: for `j < i`, `max(0,x-y) = x-y` throughout
`cell i × cell j` (since `y ≤ (j+1)/m ≤ i/m ≤ x`, so `x - y ≥ 0`); no case split needed. -/
theorem cellIntegral_hingeLeft_disjoint_right (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hji : (j : ℕ) < i) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (x - y)) =
      (1/(m:ℝ)) * ((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2 -
        (1/(m:ℝ)) * ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2 := by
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
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (x - y)) =
        x * (1/(m:ℝ)) - ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2 := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, max 0 (x - y)) =
        ∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (x - y) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show max 0 (x - y) = x - y
      rw [max_eq_right (by linarith [hge x hx y hy] : (0:ℝ) ≤ x - y)]
    rw [h1, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, integral_id]
    ring
  rw [integral_congr (g := fun x => x * (1/(m:ℝ)) - ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2)
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous
    (fun x : ℝ => x * (1/(m:ℝ)))).intervalIntegrable _ _) intervalIntegrable_const]
  rw [intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const]
  ring

/-- **The unified closed form**: case-split on whether `i = j`, `i < j`, or `j < i`. -/
theorem cellIntegral_hingeLeft (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, max 0 (x - y)) =
      if i = j then
        (1/(m:ℝ))^3/6
      else if (i : ℕ) < j then
        (0:ℝ)
      else
        (1/(m:ℝ)) * ((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2 -
          (1/(m:ℝ)) * ((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2 := by
  rcases eq_or_ne i j with hij | hij
  · simp only [hij]
    exact hij ▸ cellIntegral_hingeLeft_same m hm j
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · rw [ite_eq_left hlt]
      exact cellIntegral_hingeLeft_disjoint_left m hm i j hlt
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact cellIntegral_hingeLeft_disjoint_right m hm i j hgt

end SteinGate
