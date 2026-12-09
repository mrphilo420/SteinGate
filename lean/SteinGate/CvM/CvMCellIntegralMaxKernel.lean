/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact rational double-cell integral of the `1-max` kernel (item 12.22c2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c2.

**What this closes.** `CvMCellIntegralMinKernel.lean` closed `crossFactorPair`'s `cA=cB=false`
branch (`min(x,y)`). This file closes the `cA=cB=true` branch (`1-max(x,y)`), the reflection of
the `min` kernel. Proved by the **same** direct split-at-breakpoint-then-FTC technique
`CvMCellIntegralMinKernel.lean` uses (not via an algebraic reduction to `min` — an attempted
reduction using `1-max x y = 1-x-y+min x y` required establishing continuity of the resulting
parametrized inner integral as a function of `x`, which needed exactly as much machinery as
redoing the direct computation, so the direct route was used instead).

## What this closes

* **`cellIntegral_oneMinusMax_same`** — `∫∫_{cell i²} (1-max(x,y)) = (1-(i+1)/m)/m² + 1/(3m³)`
* **`cellIntegral_oneMinusMax_disjoint_left`** — for `i < j`: `1-max(x,y) = 1-y` throughout
  `cell i × cell j`, so the double integral collapses to a plain product
* **`cellIntegral_oneMinusMax_disjoint_right`** — for `j < i`: `1-max(x,y) = 1-x` throughout
* **`cellIntegral_oneMinusMax`** — the unified closed form

## What remains open (12.22c's continuation)

The two opposite-corner hinge branches (`max(0,x-y)`, `max(0,y-x)`), the `d`-axis Fubini assembly
of `crossPairProb`'s cell integral from these per-axis pieces, the `cornerCdf`-product cross-term's
cell integral, bridging all of this to the actual `cvmIndexMeasure`/fiber-set-integral formalism
`CvMStepHaarCovarianceIntegral.lean` uses, and finally the concrete `d=2, J=3` `256×256` matrix
and `256×32` head basis.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Real intervalIntegral

/-- **The same-cell integral**: `∫_{[p,p+L]²} (1-max(x,y)) dx dy = (1-(p+L))·L² + L³/3`. Via the
same split-at-`y=x` technique `CvMCellIntegralMinKernel.cellIntegral_min_same` uses. -/
theorem cellIntegral_oneMinusMax_same (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (i : ℝ) / m..((i : ℝ) + 1) / m, (1 - max x y)) =
      (1 - ((i:ℝ)+1)/m) * (1/(m:ℝ))^2 + (1/(m:ℝ))^3/3 := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  set p : ℝ := (i : ℝ) / m with hpdef
  have hpq : ((i:ℝ)+1)/m = p + 1/m := by rw [hpdef]; ring
  rw [hpq]
  set C : ℝ := (p+1/m) - (p+1/m)^2/2 with hCdef
  have hinner : ∀ x ∈ Set.Icc p (p + 1/m), (∫ y in p..(p+1/m), (1 - max x y)) =
      (1-x)*(x-p) + C - (x - x^2/2) := by
    intro x hx
    have hcont : Continuous (fun y : ℝ => (1 - max x y)) := by fun_prop
    have hsplit : (∫ y in p..x, (1 - max x y)) + (∫ y in x..(p+1/m), (1 - max x y)) =
        ∫ y in p..(p+1/m), (1 - max x y) :=
      integral_add_adjacent_intervals (hcont.intervalIntegrable p x)
        (hcont.intervalIntegrable x (p+1/m))
    have hleft : (∫ y in p..x, (1 - max x y)) = (1-x)*(x-p) := by
      have h1 : (∫ y in p..x, (1 - max x y)) = ∫ _y in p..x, (1-x) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.1] at hy
        show 1 - max x y = 1 - x
        rw [max_eq_left hy.2]
      rw [h1, intervalIntegral.integral_const]; ring
    have hright : (∫ y in x..(p+1/m), (1 - max x y)) =
        C - (x - x^2/2) := by
      have h1 : (∫ y in x..(p+1/m), (1 - max x y)) = ∫ y in x..(p+1/m), (1 - y) := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.2] at hy
        show 1 - max x y = 1 - y
        rw [max_eq_right hy.1]
      rw [h1]
      have h2 : IntervalIntegrable (fun _y : ℝ => (1:ℝ)) volume x (p+1/m) := intervalIntegrable_const
      have h3 : IntervalIntegrable (fun y : ℝ => y) volume x (p+1/m) :=
        (by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const, integral_id, hCdef]
      simp; ring
    rw [← hsplit, hleft, hright]; ring
  rw [integral_congr (g := fun x => (1-x)*(x-p) + C - (x - x^2/2))
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (by linarith [one_div_pos.mpr hmR] :
      p ≤ p + 1/m)] at hx))]
  have hderiv : ∀ x ∈ Set.uIcc p (p+1/m),
      HasDerivAt (fun t : ℝ => (C-p)*t + p*t^2/2 - t^3/6)
        ((1-x)*(x-p) + C - (x - x^2/2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (C-p)*t) (C-p) x := by
      have hd := (hasDerivAt_id x).const_mul (C-p)
      have hfeq : (fun y : ℝ => (C-p) * id y) = (fun t : ℝ => (C-p)*t) := by funext t; simp
      rw [hfeq] at hd
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => p*t^2/2) (p*x) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul (p/2)
      have hfeq : (fun y : ℝ => p/2 * y^2) = (fun t : ℝ => p*t^2/2) := by funext t; ring
      rw [hfeq] at hd
      exact hd.congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun t : ℝ => t^3/6) (x^2/2) x := by
      have hd := (hasDerivAt_pow 3 x).div_const 6
      exact hd.congr_deriv (by push_cast; ring)
    exact (h1.add h2).sub h3 |>.congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun x : ℝ => (1-x)*(x-p) + C - (x - x^2/2)) volume p (p+1/m) :=
    (by fun_prop : Continuous
      (fun x : ℝ => (1-x)*(x-p) + C - (x - x^2/2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [hCdef]; ring

/-- **The disjoint-cells integral, left case**: for `i < j`, `1-max(x,y) = 1-y` throughout
`cell i × cell j` (since `x ≤ (i+1)/m ≤ j/m ≤ y`). -/
theorem cellIntegral_oneMinusMax_disjoint_left (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hij : (i : ℕ) < j) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 - max x y)) =
      ((1/(m:ℝ)) - (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2)) * (1/(m:ℝ)) := by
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
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (1 - max x y)) =
        (1/(m:ℝ)) - (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2) := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (1 - max x y)) = ∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (1-y) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show 1 - max x y = 1 - y
      rw [max_eq_right (hle x hx y hy)]
    rw [h1, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun y : ℝ => y)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, integral_id]; simp; ring
  rw [integral_congr (g := fun _ => (1/(m:ℝ)) - (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2))
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_const]
  simp; ring

/-- **The disjoint-cells integral, right case**: for `j < i`, `1-max(x,y) = 1-x` throughout
`cell i × cell j`. -/
theorem cellIntegral_oneMinusMax_disjoint_right (m : ℕ) (hm : 0 < m) (i j : Fin m)
    (hji : (j : ℕ) < i) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 - max x y)) =
      ((1/(m:ℝ)) - (((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2)) * (1/(m:ℝ)) := by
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
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (1 - max x y)) = (1-x) * (1/(m:ℝ)) := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, (1 - max x y)) =
        ∫ _y in (j:ℝ)/m..((j:ℝ)+1)/m, (1-x) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      show 1 - max x y = 1 - x
      rw [max_eq_left (hge x hx y hy)]
    rw [h1, intervalIntegral.integral_const]; ring
  rw [integral_congr (g := fun x => (1-x) * (1/(m:ℝ)))
    (fun x hx => hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    intervalIntegrable_const ((by fun_prop : Continuous (fun x : ℝ => x)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, integral_id]
  ring

/-- **The unified closed form**: case-split on whether `i = j`, `i < j`, or `j < i`. -/
theorem cellIntegral_oneMinusMax (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 - max x y)) =
      if i = j then
        (1 - ((i:ℝ)+1)/m) * (1/(m:ℝ))^2 + (1/(m:ℝ))^3/3
      else if (i : ℕ) < j then
        ((1/(m:ℝ)) - (((((j:ℝ)+1)/m)^2 - ((j:ℝ)/m)^2)/2)) * (1/(m:ℝ))
      else
        ((1/(m:ℝ)) - (((((i:ℝ)+1)/m)^2 - ((i:ℝ)/m)^2)/2)) * (1/(m:ℝ)) := by
  rcases eq_or_ne i j with hij | hij
  · simp only [hij]
    exact hij ▸ cellIntegral_oneMinusMax_same m hm j
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · rw [ite_eq_left hlt]
      exact cellIntegral_oneMinusMax_disjoint_left m hm i j hlt
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact cellIntegral_oneMinusMax_disjoint_right m hm i j hgt

end SteinGate
