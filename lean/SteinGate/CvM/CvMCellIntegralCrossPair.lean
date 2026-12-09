/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The `d`-axis Fubini product assembly for the cross-corner cell integral (item 12.22c2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c2.

**What this closes.** `CvMCellIntegralMinKernel.lean`, `CvMCellIntegralMaxKernel.lean`,
`CvMCellIntegralHingeLeftKernel.lean`, and `CvMCellIntegralHingeRightKernel.lean` evaluate the
per-axis double cell integral of each of `crossFactorPair`'s four boolean branches. This file
closes the **`d`-axis Fubini product assembly**: the double cell integral of `crossPairProb`
(the product over `Fin d` of per-axis `crossFactorPair` factors) and of the `cornerCdf`-product
cross-term factorize into a product of per-axis double cell integrals.

## The generic factorization

The headline lemma `doubleCellIntegral_prod_eq_prod` is generic: for per-axis kernels
`f : Fin d → ℝ → ℝ → ℝ` and per-axis cells `iA iB : Fin d → Fin m`,
`∫_{x ∈ ∏ I_{iA k}} ∫_{y ∈ ∏ I_{iB k}} (∏_k f k (x k) (y k))`
equals `∏_k ∫_{x ∈ I_{iA k}} ∫_{y ∈ I_{iB k}} f k x y`, where `I_i` is the level-`m` dyadic cell
`(i/m, (i+1)/m)`. The proof factors the double integral twice with Mathlib's
`integral_fintype_prod_volume_eq_prod` (once over the inner `y`-cube, once over the outer
`x`-cube), folding the per-axis cell indicators into the per-coordinate factors. The `x`-integral
(the first-integrated cell `A`) stays outermost throughout, so the per-axis double integrals come
out in `f k x y`'s natural argument order, matching the kernel-branch theorems verbatim — and no
nested-interval Fubini swap (the "not a free rewrite" pitfall flagged in
`CvMCellIntegralMinKernel.lean`'s header) is ever invoked.

## Roadmap

* `cellInterval` — the level-`m` dyadic cell `(i/m, (i+1)/m)` as a `Set.Ioc` subset of `ℝ` — ✔
* `indicator_piCell_mul` — the cell-region indicator of a product of intervals is the
  pointwise product of per-axis indicator factors — ✔
* `setIntegral_piCell_mul` — the set-integral form of the previous — ✔
* `doubleCellIntegral_prod_eq_prod` — the generic `d`-axis Fubini product assembly — ✔
* `cellIntegral_crossFactorPair_false_false` / `_true_true` / `_true_false` / `_false_true` —
  the four per-axis closed forms of `crossFactorPair`, read off the corresponding
  kernel-branch theorem (variable order matched so no integral swap is needed) — ✔
* `cellIntegral_cornerCdf1_false` / `cellIntegral_cornerCdf1_true` — the elementary per-axis
  cell integrals of the corner-CDF factors `x` and `1-x` — ✔
* `cornerCdf_mul_prod` — `cornerCdf cA x · cornerCdf cB y` combines to a single product over
  `Fin d` of per-axis `cornerCdf1` factors — ✔
* `crossPairProb_doubleCellIntegral_eq_prod` — `crossPairProb`'s cell integral factorizes
  into per-axis `crossFactorPair` double cell integrals — ✔
* `cornerCdf_doubleCellIntegral_eq_prod` — the `cornerCdf`-product cross-term's cell
  integral factorizes into the product of the two corner-CDF cell integrals — ✔

## What remains open (12.22c's continuation)

Bridging these per-axis closed forms to the actual `cvmIndexMeasure d`/fiber-set-integral
formalism `CvMStepHaarCovarianceIntegral.lean` uses (the `S_{K,a} = {j | fixedRound (4^K) j = a}`
fiber identification, including the discrete corner factor of `cornerMeasure d`), assembling the
`CvMCov` double-cell integral from `crossPairProb` minus the `cornerCdf`-product term, and
finally the concrete `d=2, J=3` `256×256` matrix and `256×32` head basis (12.22c3).
-/
import Mathlib
import SteinGate.CvM.CvMCellIntegralMinKernel
import SteinGate.CvM.CvMCellIntegralMaxKernel
import SteinGate.CvM.CvMCellIntegralHingeLeftKernel
import SteinGate.CvM.CvMCellIntegralHingeRightKernel
import SteinGate.CvM.CvMEigenbasisD1
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners

namespace SteinGate

open MeasureTheory Real intervalIntegral

/-- The level-`m` dyadic cell `(i/m, (i+1)/m)` as a subset of `ℝ` (`Set.Ioc`, so the cell
`i = m-1` is `((m-1)/m, 1)`: the `x = 1` endpoint has zero Lebesgue measure and is irrelevant to
cell integrals). -/
noncomputable def cellInterval (m : ℕ) (i : Fin m) : Set ℝ :=
  Set.Ioc ((i : ℝ) / m) (((i : ℝ) + 1) / m)

/-- **The cell-region indicator of a product of intervals is the pointwise product of per-axis
indicator factors**: `(∏_k I_k).indicator F x = (∏_k (I_k).indicator 1 (x k)) · F x`. -/
lemma indicator_piCell_mul {d : ℕ} (A : Fin d → Set ℝ) (F : (Fin d → ℝ) → ℝ) :
    (fun x : Fin d → ℝ => (Set.pi Set.univ A).indicator F x) =
      fun x : Fin d → ℝ => (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) * F x := by
  funext x
  by_cases h : x ∈ Set.pi Set.univ A
  · have hx : ∀ k, x k ∈ A k := by simpa [Set.mem_pi] using h
    simp [h, hx, Finset.prod_eq_one]
  · simp [h]
    obtain ⟨k, hk⟩ : ∃ k, x k ∉ A k := by
      exact (not_forall.mp (by simpa [Set.mem_pi] using h))
    have hzero : (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) = 0 :=
      Finset.prod_eq_zero (s := Finset.univ) (Finset.mem_univ k) (by simp [hk])
    rw [hzero]
    simp

/-- **The set-integral form of `indicator_piCell_mul`**: `∫ x in (∏_k I_k), F x` equals
`∫ x, (∏_k (I_k).indicator 1 (x k)) · F x`. -/
lemma setIntegral_piCell_mul {d : ℕ} (A : Fin d → Set ℝ) (F : (Fin d → ℝ) → ℝ)
    (hA : MeasurableSet (Set.pi Set.univ A)) :
    (∫ x in Set.pi Set.univ A, F x) =
      ∫ x : Fin d → ℝ, (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) * F x := by
  rw [← MeasureTheory.integral_indicator hA]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  exact congr_fun (indicator_piCell_mul A F) x

/-- **The generic `d`-axis Fubini product assembly.** For per-axis kernels `f : Fin d → ℝ → ℝ → ℝ`
and per-axis cells `iA iB : Fin d → Fin m`,
`∫_{x ∈ ∏ I_{iA k}} ∫_{y ∈ ∏ I_{iB k}} (∏_k f k (x k) (y k))`
= `∏_k ∫_{x ∈ I_{iA k}} ∫_{y ∈ I_{iB k}} f k x y`. The `x`-integral (cell `A`) stays outermost
throughout, so the per-axis integrals come out in `f k x y`'s natural argument order and no
nested-interval Fubini swap is needed. -/
theorem doubleCellIntegral_prod_eq_prod {d m : ℕ} (hm : 0 < m)
    (f : Fin d → ℝ → ℝ → ℝ) (iA iB : Fin d → Fin m) :
    (∫ x : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iA k)),
      ∫ y : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iB k)),
        ∏ k : Fin d, f k (x k) (y k)) =
      ∏ k : Fin d, (∫ x in ((iA k : ℝ) / m)..(((iA k : ℝ) + 1) / m),
                      ∫ y in ((iB k : ℝ) / m)..(((iB k : ℝ) + 1) / m), f k x y) := by
  classical
  set A : Fin d → Set ℝ := fun k => cellInterval m (iA k) with hAdef
  set B : Fin d → Set ℝ := fun k => cellInterval m (iB k) with hBdef
  have hAmeas : MeasurableSet (Set.pi Set.univ A) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Ioc)
  have hBmeas : MeasurableSet (Set.pi Set.univ B) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Ioc)
  -- Convert both cell set-integrals to full-space integrals over indicator-folded integrands.
  have hleft : (∫ x : Fin d → ℝ in Set.pi Set.univ A,
      ∫ y : Fin d → ℝ in Set.pi Set.univ B, ∏ k : Fin d, f k (x k) (y k)) =
      (∫ x : Fin d → ℝ,
        (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) *
          (∫ y : Fin d → ℝ,
            (∏ k : Fin d, (B k).indicator (fun _ => (1:ℝ)) (y k)) *
              (∏ k : Fin d, f k (x k) (y k)))) := by
    rw [setIntegral_piCell_mul A (fun x => ∫ y : Fin d → ℝ in Set.pi Set.univ B,
        ∏ k : Fin d, f k (x k) (y k)) hAmeas]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [setIntegral_piCell_mul B (fun y => ∏ k : Fin d, f k (x k) (y k)) hBmeas]
  -- Inner factorization over the `y`-cube.
  have hinner : ∀ x : Fin d → ℝ,
      (∫ y : Fin d → ℝ,
        (∏ k : Fin d, (B k).indicator (fun _ => (1:ℝ)) (y k)) *
          (∏ k : Fin d, f k (x k) (y k))) =
      ∏ k : Fin d, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y) := by
    intro x
    calc
      (∫ y : Fin d → ℝ,
        (∏ k : Fin d, (B k).indicator (fun _ => (1:ℝ)) (y k)) *
          (∏ k : Fin d, f k (x k) (y k)))
          = (∫ y : Fin d → ℝ,
              ∏ k : Fin d, (B k).indicator (fun _ => (1:ℝ)) (y k) * f k (x k) (y k)) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with y
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k : Fin d, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y) := by
            rw [integral_fintype_prod_volume_eq_prod
              (fun k (y : ℝ) => (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y)]
  -- Fold the A-indicators back into per-coordinate factors and factorize the outer `x`-integral.
  have houter_pre : (∫ x : Fin d → ℝ,
      (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) *
        (∏ k : Fin d, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y))) =
      (∏ k : Fin d, ∫ x : ℝ, (A k).indicator (fun _ => (1:ℝ)) x *
        (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y)) := by
    calc
      (∫ x : Fin d → ℝ,
        (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) *
          (∏ k : Fin d, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y)))
          = ∫ x : Fin d → ℝ,
              (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k) *
                (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y)) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with x
            rw [Finset.prod_mul_distrib]
      _ = ∏ k : Fin d, ∫ x : ℝ, (A k).indicator (fun _ => (1:ℝ)) x *
            (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y) := by
            rw [integral_fintype_prod_volume_eq_prod
              (fun k (x : ℝ) => (A k).indicator (fun _ => (1:ℝ)) x *
                (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y))]
  -- Assemble the final per-axis set-integral closed form, then bridge to interval integrals.
  rw [hleft]
  have hmid : (∫ x : Fin d → ℝ,
      (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) *
        (∫ y : Fin d → ℝ,
          (∏ k : Fin d, (B k).indicator (fun _ => (1:ℝ)) (y k)) *
            (∏ k : Fin d, f k (x k) (y k)))) =
      (∫ x : Fin d → ℝ,
        (∏ k : Fin d, (A k).indicator (fun _ => (1:ℝ)) (x k)) *
          (∏ k : Fin d, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k (x k) y))) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [hinner x]
  rw [hmid]
  rw [houter_pre]
  apply Finset.prod_congr rfl
  intro k _
  have hAcell : (A k).indicator (fun _ => (1:ℝ)) = (cellInterval m (iA k)).indicator (fun _ => (1:ℝ)) := by
    rw [hAdef]
  have hBcell : (B k).indicator (fun _ => (1:ℝ)) = (cellInterval m (iB k)).indicator (fun _ => (1:ℝ)) := by
    rw [hBdef]
  have hBint : ∀ x : ℝ, (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y) =
      ∫ y : ℝ in cellInterval m (iB k), f k x y := by
    intro x
    rw [hBcell]
    rw [show (fun y : ℝ => (cellInterval m (iB k)).indicator (fun _ => (1:ℝ)) y * f k x y) =
        (cellInterval m (iB k)).indicator (fun y : ℝ => f k x y) from by
      funext y
      by_cases hy : y ∈ cellInterval m (iB k) <;> simp [hy]]
    exact MeasureTheory.integral_indicator measurableSet_Ioc
  rw [show (∫ x : ℝ, (A k).indicator (fun _ => (1:ℝ)) x *
      (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y)) =
      ∫ x : ℝ in cellInterval m (iA k), ∫ y : ℝ in cellInterval m (iB k), f k x y from by
    rw [hAcell]
    rw [show (fun x : ℝ => (cellInterval m (iA k)).indicator (fun _ => (1:ℝ)) x *
        (∫ y : ℝ, (B k).indicator (fun _ => (1:ℝ)) y * f k x y)) =
        (cellInterval m (iA k)).indicator (fun x : ℝ => ∫ y : ℝ in cellInterval m (iB k), f k x y) from by
      funext x
      by_cases hx : x ∈ cellInterval m (iA k) <;> simp [hx, hBint]]
    exact MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [show (∫ x : ℝ in cellInterval m (iA k), ∫ y : ℝ in cellInterval m (iB k), f k x y) =
      ∫ x in ((iA k : ℝ) / m)..(((iA k : ℝ) + 1) / m),
        ∫ y in ((iB k : ℝ) / m)..(((iB k : ℝ) + 1) / m), f k x y from by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hleA : (iA k : ℝ) / m ≤ ((iA k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    have hleB : (iB k : ℝ) / m ≤ ((iB k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    unfold cellInterval
    simp only [← intervalIntegral.integral_of_le hleB, ← intervalIntegral.integral_of_le hleA]]

/-- The `crossFactorPair` `cA=cB=false` branch: `∫∫ crossFactorPair false false x y` equals
`cellIntegral_min`'s closed form. -/
theorem cellIntegral_crossFactorPair_false_false (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
      ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), crossFactorPair false false x y) =
      (if i = j then
        (i : ℝ) / m * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3
      else if (i : ℕ) < j then
        ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ))
      else
        ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ))) := by
  simpa [crossFactorPair] using cellIntegral_min m hm i j

/-- The `crossFactorPair` `cA=cB=true` branch: `∫∫ crossFactorPair true true x y` equals
`cellIntegral_oneMinusMax`'s closed form. -/
theorem cellIntegral_crossFactorPair_true_true (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
      ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), crossFactorPair true true x y) =
      (if i = j then
        (1 - ((i : ℝ) + 1) / m) * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3
      else if (i : ℕ) < j then
        ((1 / (m : ℝ)) - (((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2)) * (1 / (m : ℝ))
      else
        ((1 / (m : ℝ)) - (((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2)) * (1 / (m : ℝ))) := by
  simpa [crossFactorPair] using cellIntegral_oneMinusMax m hm i j

/-- The `crossFactorPair` `cA=true,cB=false` hinge branch: `∫∫ crossFactorPair true false x y`
equals `cellIntegral_hingeRight`'s closed form (`max 0 (y-x)`). -/
theorem cellIntegral_crossFactorPair_true_false (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
      ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), crossFactorPair true false x y) =
      (if i = j then (1 / (m : ℝ)) ^ 3 / 6
      else if (i : ℕ) < j then
        (1 / (m : ℝ)) * ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 -
          (1 / (m : ℝ)) * ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2
      else 0) := by
  show (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
          ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), max 0 (y - x)) = _
  convert cellIntegral_hingeRight m hm i j using 0
  ring_nf

/-- The `crossFactorPair` `cA=false,cB=true` hinge branch: `∫∫ crossFactorPair false true x y`
equals `cellIntegral_hingeLeft`'s closed form (`max 0 (x-y)`). -/
theorem cellIntegral_crossFactorPair_false_true (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
      ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), crossFactorPair false true x y) =
      (if i = j then (1 / (m : ℝ)) ^ 3 / 6
      else if (i : ℕ) < j then 0
      else (1 / (m : ℝ)) * ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 -
        (1 / (m : ℝ)) * ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2) := by
  show (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
          ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), max 0 (x - y)) = _
  convert cellIntegral_hingeLeft m hm i j using 0
  -- (the residual `(.../m)^2 - (.../m)^2)/2 - (...)/2` is defeq-trivial)

/-- The per-axis cell integral of `cornerCdf1 false x = x`: `∫_{cell i} x =
((i+1)²-i²)/(2m²)`. -/
theorem cellIntegral_cornerCdf1_false (m : ℕ) (_hm : 0 < m) (i : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), cornerCdf1 false x) =
      ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 := by
  unfold cornerCdf1
  simp

/-- The per-axis cell integral of `cornerCdf1 true x = 1 - x`: `∫_{cell i} (1-x)`. -/
theorem cellIntegral_cornerCdf1_true (m : ℕ) (_hm : 0 < m) (i : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), cornerCdf1 true x) =
      (1 / (m : ℝ)) - ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 := by
  unfold cornerCdf1
  simp
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun x : ℝ => x)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, integral_id]
  ring

/-- **`cornerCdf cA x · cornerCdf cB y` combines into a single product over `Fin d` of per-axis
`cornerCdf1` factors.** -/
lemma cornerCdf_mul_prod {d : ℕ} (cA cB : Corner d) (x y : Fin d → ℝ) :
    cornerCdf cA x * cornerCdf cB y =
      ∏ k : Fin d, cornerCdf1 (cA k) (x k) * cornerCdf1 (cB k) (y k) := by
  unfold cornerCdf cornerCdf1
  rw [Finset.prod_mul_distrib]

/-- **`crossPairProb`'s cell integral factorizes into per-axis `crossFactorPair` double cell
integrals.** For corners `cA cB` and per-axis cells `iA iB`,
`∫_{x ∈ ∏ I_{iA k}} ∫_{y ∈ ∏ I_{iB k}} crossPairProb cA cB x y`
= `∏_k ∫_{x ∈ I_{iA k}} ∫_{y ∈ I_{iB k}} crossFactorPair (cA k) (cB k) x y`. -/
theorem crossPairProb_doubleCellIntegral_eq_prod {d m : ℕ} (hm : 0 < m)
    (cA cB : Corner d) (iA iB : Fin d → Fin m) :
    (∫ x : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iA k)),
      ∫ y : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iB k)),
        crossPairProb cA cB x y) =
      ∏ k : Fin d, (∫ x in ((iA k : ℝ) / m)..(((iA k : ℝ) + 1) / m),
                      ∫ y in ((iB k : ℝ) / m)..(((iB k : ℝ) + 1) / m),
                        crossFactorPair (cA k) (cB k) x y) := by
  unfold crossPairProb
  exact doubleCellIntegral_prod_eq_prod hm (fun k x y => crossFactorPair (cA k) (cB k) x y) iA iB

/-- **The `cornerCdf`-product cross-term's cell integral factorizes.**
`∫_{x ∈ ∏ I_{iA k}} ∫_{y ∈ ∏ I_{iB k}} cornerCdf cA x · cornerCdf cB y`
= `(∏_k ∫_{x ∈ I_{iA k}} cornerCdf1 (cA k) x) · (∏_k ∫_{y ∈ I_{iB k}} cornerCdf1 (cB k) y)`. -/
theorem cornerCdf_doubleCellIntegral_eq_prod {d m : ℕ} (hm : 0 < m)
    (cA cB : Corner d) (iA iB : Fin d → Fin m) :
    (∫ x : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iA k)),
      ∫ y : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iB k)),
        cornerCdf cA x * cornerCdf cB y) =
      (∏ k : Fin d, ∫ x in ((iA k : ℝ) / m)..(((iA k : ℝ) + 1) / m), cornerCdf1 (cA k) x) *
        (∏ k : Fin d, ∫ y in ((iB k : ℝ) / m)..(((iB k : ℝ) + 1) / m), cornerCdf1 (cB k) y) := by
  classical
  have hgen := doubleCellIntegral_prod_eq_prod (d := d) (m := m) hm
      (fun k x y => cornerCdf1 (cA k) x * cornerCdf1 (cB k) y) iA iB
  rw [show (∫ x : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iA k)),
      ∫ y : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iB k)),
        cornerCdf cA x * cornerCdf cB y) =
      (∫ x : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iA k)),
        ∫ y : Fin d → ℝ in Set.pi Set.univ (fun k => cellInterval m (iB k)),
          ∏ k : Fin d, cornerCdf1 (cA k) (x k) * cornerCdf1 (cB k) (y k)) from by
    simp_rw [cornerCdf_mul_prod]]
  rw [hgen]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

end SteinGate
