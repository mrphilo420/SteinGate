/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The exact rational double-cell integral of the `min` kernel (item 12.22c, foundational)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c.

**What this starts.** `CvMStepHaarCovarianceIntegral.lean` identified the step-Haar covariance
as an exact double-cell integral `∬_{S_a×S_b} CvMCov dν dν`. Item 12.22c's concrete `d=2, J=3`
deliverable needs this evaluated in closed rational form. `CvMCov`'s same-corner-per-axis factor
is exactly the classical CvM/Brownian-bridge kernel `min(x,y)` (or its reflection `1-max(x,y)`);
its opposite-corner-per-axis factor is the hinge `max(0,x-y)`/`max(0,y-x)`. This file closes the
`min(x,y)` case: the exact double interval integral over a pair of *dyadic mesh cells*
`[i/m,(i+1)/m] × [j/m,(j+1)/m]`.

**Why mesh cells, not general subintervals.** Every cell pair `(a,b)` a 12.22c matrix entry
needs comes from the *same* level-`K` net, so their per-axis intervals are always either
identical (`i = j`) or entirely disjoint (`i ≠ j`, one strictly left of the other) — never
partially overlapping. This lets the antiderivative split at only the two cell endpoints
(never at an interior crossing point mid-computation), giving three closed forms instead of
a fully general (and more complex) arbitrary-subinterval formula.

**Route.** `∫_0^L ∫_0^L min u v \,dv\,du = L³/3` (the classical result, via the same split-at-`v
= u` technique `CvMEigenTensorEvenD.lean` already uses for `[0,1]`, generalized to `[0,L]`) —
kept as a standalone canonical fact. The same-cell case `[p,p+L]²` is proved *directly*, by the
same split-at-breakpoint-then-FTC technique applied at absolute endpoints `p`, `p+L` (rather than
via a substitution/shift from the canonical `[0,L]` case, which proved fragile against Lean's
`intervalIntegral.integral_comp_add_right`-style endpoint bookkeeping). The disjoint case needs
no splitting at all: on `cell i × cell j` with `i < j`, `min x y = x` throughout
(`x ≤ (i+1)/m ≤ j/m ≤ y`), so the double integral is a plain product of a linear antiderivative
and a constant factor; the `j < i` case is proved by the mirror argument (`min x y = y`), not by
appealing to symmetry of the double integral (swapping which variable is outer/inner in a nested
`intervalIntegral` is not a free rewrite).

## What this closes

* **`cellIntegral_min_zeroL`** — the canonical `∫_0^L∫_0^L min u v = L³/3`
* **`cellIntegral_min_same`** — `∫_{[i/m,(i+1)/m]²} min(x,y) = (i/m)/m² + 1/(3m³)`
* **`cellIntegral_min_disjoint_left`** — for `i < j`: `∫_{cell i}∫_{cell j} min(x,y) =
  (((i+1)/m)² - (i/m)²)/(2m)`
* **`cellIntegral_min_disjoint_right`** — for `j < i`: `∫_{cell i}∫_{cell j} min(x,y) =
  (((j+1)/m)² - (j/m)²)/(2m)`
* **`cellIntegral_min`** — the unified closed form, case-split on `i = j` / `i < j` / `j < i`

## What remains open (12.22c's continuation)

The other three `crossFactorPair` boolean branches (`1-max(x,y)`, and the two `max(0,·)` hinge
cases), the `d`-axis Fubini assembly of `crossPairProb`'s cell integral from these per-axis
pieces, the `cornerCdf`-product cross-term's cell integral, bridging all of this to the actual
`cvmIndexMeasure`/fiber-set-integral formalism `CvMStepHaarCovarianceIntegral.lean` uses, and
finally the concrete `d=2, J=3` `256×256` matrix and `256×32` head basis. Each remaining piece
is comparable in scope to this one.
-/
import Mathlib

namespace SteinGate

open MeasureTheory Real intervalIntegral

/-- **The canonical same-length double integral**: `∫_0^L ∫_0^L min u v \,dv\,du = L³/3`, for
`L ≥ 0`. Via the same split-at-`v = u` technique `CvMEigenTensorEvenD.lean` uses on `[0,1]`. -/
theorem cellIntegral_min_zeroL (L : ℝ) (hL : 0 ≤ L) :
    (∫ u in (0:ℝ)..L, ∫ v in (0:ℝ)..L, min u v) = L ^ 3 / 3 := by
  have hinner : ∀ u ∈ Set.Icc (0:ℝ) L, (∫ v in (0:ℝ)..L, min u v) = u * L - u ^ 2 / 2 := by
    intro u hu
    have hcont : Continuous (fun v : ℝ => min u v) := by fun_prop
    have hsplit : (∫ v in (0:ℝ)..u, min u v) + (∫ v in u..L, min u v) =
        ∫ v in (0:ℝ)..L, min u v :=
      integral_add_adjacent_intervals (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u L)
    have hleft : (∫ v in (0:ℝ)..u, min u v) = u ^ 2 / 2 := by
      have h1 : (∫ v in (0:ℝ)..u, min u v) = ∫ v in (0:ℝ)..u, v := by
        apply integral_congr
        intro v hv
        rw [Set.uIcc_of_le hu.1] at hv
        exact min_eq_right hv.2
      rw [h1, integral_id]; ring
    have hright : (∫ v in u..L, min u v) = u * (L - u) := by
      have h1 : (∫ v in u..L, min u v) = ∫ _v in u..L, u := by
        apply integral_congr
        intro v hv
        rw [Set.uIcc_of_le hu.2] at hv
        exact min_eq_left hv.1
      rw [h1, intervalIntegral.integral_const]; ring
    rw [← hsplit, hleft, hright]; ring
  rw [integral_congr (g := fun u => u * L - u ^ 2 / 2) (fun u hu => hinner u (by
    rwa [Set.uIcc_of_le hL] at hu))]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun t : ℝ => t ^ 2 * L / 2 - t ^ 3 / 6)
      (x * L - x ^ 2 / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * L / 2) (x * L) x := by
      have hd := (hasDerivAt_pow 2 x).mul_const (L / 2)
      have hfeq : (fun t : ℝ => t ^ 2 * (L / 2)) = (fun t : ℝ => t ^ 2 * L / 2) := by
        funext t; ring
      rw [hfeq] at hd
      exact hd.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
      have hd := (hasDerivAt_pow 3 x).div_const 6
      exact hd.congr_deriv (by push_cast; ring)
    exact h1.sub h2
  have hint : IntervalIntegrable (fun u : ℝ => u * L - u ^ 2 / 2) volume 0 L :=
    (by fun_prop : Continuous (fun u : ℝ => u * L - u ^ 2 / 2)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **The same-cell integral**: `∫_{[i/m,(i+1)/m]²} min(x,y) dx dy = (i/m)·(1/m)² +
(1/m)³/3`. Proved directly (splitting the inner integral at `y = x`, the same technique
`cellIntegral_min_zeroL` uses on `[0,L]`) rather than via substitution from `cellIntegral_min_zeroL`,
to avoid fragile endpoint-shift bookkeeping. -/
theorem cellIntegral_min_same (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (i : ℝ) / m..((i : ℝ) + 1) / m, min x y) =
      (i : ℝ) / m * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3 := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  set p : ℝ := (i : ℝ) / m with hpdef
  have hpq : ((i:ℝ)+1)/m = p + 1/m := by rw [hpdef]; ring
  rw [hpq]
  have hinner : ∀ x ∈ Set.Icc p (p + 1/m), (∫ y in p..(p+1/m), min x y) =
      (x^2 - p^2)/2 + x*((p+1/m) - x) := by
    intro x hx
    have hcont : Continuous (fun y : ℝ => min x y) := by fun_prop
    have hsplit : (∫ y in p..x, min x y) + (∫ y in x..(p+1/m), min x y) =
        ∫ y in p..(p+1/m), min x y :=
      integral_add_adjacent_intervals (hcont.intervalIntegrable p x)
        (hcont.intervalIntegrable x (p+1/m))
    have hleft : (∫ y in p..x, min x y) = (x^2 - p^2)/2 := by
      have h1 : (∫ y in p..x, min x y) = ∫ y in p..x, y := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.1] at hy
        exact min_eq_right hy.2
      rw [h1, integral_id]
    have hright : (∫ y in x..(p+1/m), min x y) = x*((p+1/m) - x) := by
      have h1 : (∫ y in x..(p+1/m), min x y) = ∫ _y in x..(p+1/m), x := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.2] at hy
        exact min_eq_left hy.1
      rw [h1, intervalIntegral.integral_const]; ring
    rw [← hsplit, hleft, hright]
  rw [integral_congr (g := fun x => (x^2-p^2)/2 + x*((p+1/m)-x)) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (by linarith [one_div_pos.mpr hmR] :
      p ≤ p + 1/m)] at hx))]
  have hderiv : ∀ x ∈ Set.uIcc p (p+1/m),
      HasDerivAt (fun t : ℝ => t^3/6 - p^2*t/2 + (p+1/m)*t^2/2 - t^3/3)
        ((x^2-p^2)/2 + x*((p+1/m)-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t^3/6) (x^2/2) x := by
      have hd := (hasDerivAt_pow 3 x).div_const 6
      exact hd.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ => p^2*t/2) (p^2/2) x := by
      have hd := (hasDerivAt_id x).const_mul (p^2/2)
      have hfeq : (fun y : ℝ => p^2/2 * id y) = (fun t : ℝ => p^2*t/2) := by
        funext t; simp; ring
      rw [hfeq] at hd
      have hveq : p^2/2 * (1:ℝ) = p^2/2 := by ring
      rwa [hveq] at hd
    have h3 : HasDerivAt (fun t : ℝ => (p+1/m)*t^2/2) ((p+1/m)*x) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul ((p+1/m)/2)
      have hfeq : (fun y : ℝ => (p+1/m)/2 * y^2) = (fun t : ℝ => (p+1/m)*t^2/2) := by
        funext t; ring
      rw [hfeq] at hd
      have hveq : (p+1/m)/2 * ((2:ℕ) * x^(2-1)) = (p+1/m)*x := by
        push_cast; ring
      rwa [hveq] at hd
    have h4 : HasDerivAt (fun t : ℝ => t^3/3) (x^2) x := by
      have hd := (hasDerivAt_pow 3 x).div_const 3
      exact hd.congr_deriv (by push_cast; ring)
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x^2-p^2)/2 + x*((p+1/m)-x)) volume p (p+1/m) :=
    (by fun_prop : Continuous (fun x : ℝ => (x^2-p^2)/2 + x*((p+1/m)-x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **The disjoint-cells integral, left case**: for `i < j`, `min x y = x` throughout
`cell i × cell j` (since `x ≤ (i+1)/m ≤ j/m ≤ y`), so the double integral collapses to a plain
product. -/
theorem cellIntegral_min_disjoint_left (m : ℕ) (hm : 0 < m) (i j : Fin m) (hij : (i : ℕ) < j) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, min x y) =
      ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ)) := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hijR : ((i:ℝ)+1) ≤ (j:ℝ) := by exact_mod_cast hij
  have hle : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m), ∀ y ∈ Set.Icc ((j:ℝ)/m) (((j:ℝ)+1)/m),
      x ≤ y := by
    intro x hx y hy
    have h1 : x ≤ ((i:ℝ)+1)/m := hx.2
    have h2 : ((i:ℝ)+1)/m ≤ (j:ℝ)/m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    have h3 : (j:ℝ)/m ≤ y := hy.1
    linarith
  have hcellle : ∀ k : ℕ, (k:ℝ)/m ≤ ((k:ℝ)+1)/m := fun k => by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  have hinner : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m),
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, min x y) = x * (1/(m:ℝ)) := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, min x y) = ∫ _y in (j:ℝ)/m..((j:ℝ)+1)/m, x := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      exact min_eq_left (hle x hx y hy)
    rw [h1, intervalIntegral.integral_const]; ring
  rw [integral_congr (g := fun x => x * (1/(m:ℝ))) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_mul_const, integral_id]

/-- **The disjoint-cells integral, right case**: for `j < i`, `min x y = y` throughout
`cell i × cell j` (since `y ≤ (j+1)/m ≤ i/m ≤ x`). -/
theorem cellIntegral_min_disjoint_right (m : ℕ) (hm : 0 < m) (i j : Fin m) (hji : (j : ℕ) < i) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, min x y) =
      ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ)) := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hjiR : ((j:ℝ)+1) ≤ (i:ℝ) := by exact_mod_cast hji
  have hLnn : (0:ℝ) ≤ 1/(m:ℝ) := by positivity
  have hge : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m), ∀ y ∈ Set.Icc ((j:ℝ)/m) (((j:ℝ)+1)/m),
      y ≤ x := by
    intro x hx y hy
    have h1 : y ≤ ((j:ℝ)+1)/m := hy.2
    have h2 : ((j:ℝ)+1)/m ≤ (i:ℝ)/m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    have h3 : (i:ℝ)/m ≤ x := hx.1
    linarith
  have hcellle : ∀ k : ℕ, (k:ℝ)/m ≤ ((k:ℝ)+1)/m := fun k => by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  have hinner : ∀ x ∈ Set.Icc ((i:ℝ)/m) (((i:ℝ)+1)/m),
      (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, min x y) =
        (((j:ℝ)+1)/m) ^ 2 / 2 - ((j:ℝ)/m) ^ 2 / 2 := by
    intro x hx
    have h1 : (∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, min x y) = ∫ y in (j:ℝ)/m..((j:ℝ)+1)/m, y := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le (hcellle j)] at hy
      exact min_eq_right (hge x hx y hy)
    rw [h1, integral_id]; ring
  rw [integral_congr (g := fun _ => (((j:ℝ)+1)/m) ^ 2 / 2 - ((j:ℝ)/m) ^ 2 / 2) (fun x hx =>
    hinner x (by rwa [Set.uIcc_of_le (hcellle i)] at hx))]
  rw [intervalIntegral.integral_const]; ring

/-- **The unified closed form**: case-split on whether `i = j`, `i < j`, or `j < i`. -/
theorem cellIntegral_min (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in (i : ℝ) / m..((i : ℝ) + 1) / m,
        ∫ y in (j : ℝ) / m..((j : ℝ) + 1) / m, min x y) =
      if i = j then
        (i : ℝ) / m * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3
      else if (i : ℕ) < j then
        ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ))
      else
        ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ)) := by
  rcases eq_or_ne i j with hij | hij
  · simp only [hij]
    exact hij ▸ cellIntegral_min_same m hm j
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · rw [ite_eq_left hlt]
      exact cellIntegral_min_disjoint_left m hm i j hlt
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact cellIntegral_min_disjoint_right m hm i j hgt

end SteinGate
