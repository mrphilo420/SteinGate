/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: the grid-to-rank bridge for the bivariate independence CvM statistic

This module connects the deterministic grid machinery of
`BivariateIndependenceCvMOrderGrid.lean` to the Efron–Stein rank count of
`BivariateIndependenceCvMMean.lean` / `BivariateIndependenceCvMEfronStein.lean`.

At an interior grid corner `(i+1, j+1)` — with `1 ≤ i, j ≤ n` — the joint empirical CDF of the
two samples equals `efronCRank n i j / n`, the normalised number of sample points lying in the
top-`i` `X`-set and the top-`j` `Y`-set simultaneously. Combined with `integral_efronC`, this
identifies the *centred* grid discrepancy with `(i j / n²) − efronC/n`, i.e. exactly the
quantity that the bounded-difference concentration inequality controls. It is the deterministic
half of the `hD` wiring; the probabilistic half (the corner union bound) is built on top.

## Roadmap

- ✔ `jointEdf_xGrid_yGrid_eq_efronCRank` — the corner bridge at `(i+1, j+1)`.
- ✔ `margProd_sub_jointEdf_eq_efronC` — the corner discrepancy in `efronC` form.
- ⏳ the per-corner tail and the `(n+1)²` union bound — the remaining part of P12 `hD`.
-/
import SteinGate.CvM.BivariateIndependenceCvMOrderGrid
import SteinGate.CvM.BivariateIndependenceCvMMean

namespace SteinGate
open MeasureTheory ProbabilityTheory Finset
open scoped Real NNReal ENNReal

/-- **Corner bridge.** At the interior order-statistic corner `(i+1, j+1)`, the joint empirical
CDF equals the rank count `efronCRank n i j` divided by `n`. -/
theorem jointEdf_xGrid_yGrid_eq_efronCRank (n i j : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ω : EfronOmega n)
    (hs : (Finset.univ : Finset (Fin n)).Nonempty)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))) :
    jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
        (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hXinj hs (i + 1))
        (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hYinj hs (j + 1)) ω
      = efronCRank n i j ω / (n : ℝ) := by
  classical
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [jointEdf_xGrid_yGrid_eq_rankSum (X := efronX n) (Y := efronY n)
    (s := (Finset.univ : Finset (Fin n))) (ω := ω) hXinj hYinj hs
    (k := i + 1) (l := j + 1) (by omega) (by omega) (by omega) (by omega)]
  unfold efronCRank
  have hsum : (∑ a ∈ (Finset.univ : Finset (Fin n)),
      (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ (i + 1) - 1
          ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ (j + 1) - 1
        then (1 : ℝ) else 0))
      = ∑ a : Fin n,
          (if (Finset.univ.filter (fun b => efronX n b ω ≤ efronX n a ω)).card ≤ i
              ∧ (Finset.univ.filter (fun b => efronY n b ω ≤ efronY n a ω)).card ≤ j
            then (1 : ℝ) else 0) := by
    rw [show i + 1 - 1 = i by omega, show j + 1 - 1 = j by omega]
  rw [hsum, div_eq_mul_inv, hcard]
  ring

/-- **The corner discrepancy in `efronC` form.** On the good set, the difference between the
product of the marginal EDFs and the joint EDF at the corner `(i+1, j+1)` is exactly
`|efronC - i j / n| / n`. -/
theorem margProd_sub_jointEdf_eq_efronC (n i j : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ω : EfronOmega n)
    (hs : (Finset.univ : Finset (Fin n)).Nonempty)
    (hXinj : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
    (hYinj : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))) :
    |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hXinj hs (i + 1)) ω
        * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hYinj hs (j + 1)) ω
      - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hXinj hs (i + 1))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hYinj hs (j + 1)) ω|
      = |(efronC n i j hi1 hj1 hin hjn ω : ℝ) - (i : ℝ) * (j : ℝ) / (n : ℝ)| / (n : ℝ) := by
  classical
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [margProd_xGrid_yGrid_eq (X := efronX n) (Y := efronY n)
      (s := (Finset.univ : Finset (Fin n))) (ω := ω) hXinj hYinj hs
      (k := i + 1) (l := j + 1) (by omega) (by omega) (by omega) (by omega)]
  rw [jointEdf_xGrid_yGrid_eq_efronCRank n i j hi1 hin hj1 hjn ω hs hXinj hYinj]
  rw [← efronC_eq_efronCRank_of_injOn n i j hi1 hj1 hin hjn ω hXinj hYinj]
  rw [hcard]
  have hi : i + 1 - 1 = i := by omega
  have hj : j + 1 - 1 = j := by omega
  rw [hi, hj]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  rw [abs_sub_comm]
  rw [show (efronC n i j hi1 hj1 hin hjn ω : ℝ) / (n : ℝ)
        - (i : ℝ) * (j : ℝ) / (n : ℝ) ^ 2
      = ((efronC n i j hi1 hj1 hin hjn ω : ℝ) - (i : ℝ) * (j : ℝ) / (n : ℝ)) / (n : ℝ) by
    field_simp]
  rw [abs_div, abs_of_pos hnpos]

end SteinGate
