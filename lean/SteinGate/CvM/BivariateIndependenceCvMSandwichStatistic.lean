/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: from the good-sample sandwich to a bound on `bkrStat`

`BivariateIndependenceCvMGridCornerTail.lean` proves that for a suitable grid the
pointwise discrepancy `jointEdf - margEdfX · margEdfY` is below `D + 2/n` at every
`(x, y)` for one good sample. This module turns that into the statistic-level
bound

`bkrStat X Y s ω ≤ (D + 2/n)^2`

by averaging the squared discrepancies at the sample points.

* `bkrStat_le_sq_of_pointwise` — if every pointwise discrepancy is bounded by
  `B ≥ 0`, then the averaged squared statistic is at most `B^2`.
* `exists_good_sample_sandwich` — the uniform-in-`(x,y)` form of the good-sample
  sandwich (the `ω` is chosen once, before `x` and `y`).
* `bkrStat_le_of_budget` — the finite-sample capstone.

## Roadmap

- ✔ `bkrStat_le_sq_of_pointwise`
- ✔ `exists_good_sample_sandwich`
- ✔ `bkrStat_le_of_budget`
- ⏳ a probabilistic (outer-expectation) version with the budget probability
-/
import SteinGate.CvM.BivariateIndependenceCvMGridCornerTail

open Real

namespace SteinGate
open scoped BigOperators

/-- **A pointwise discrepancy bound gives a bound on `bkrStat`.** If
`|jointEdf - margEdfX · margEdfY| ≤ B` at every point `(x,y)`, then the average
of the squared discrepancies at the sample points is at most `B^2`. -/
theorem bkrStat_le_sq_of_pointwise {ι Ω : Type*} (X Y : ι → Ω → ℝ) (s : Finset ι)
    (ω : Ω) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ x y : ℝ,
      |jointEdf X Y s x y ω - margEdfX X s x ω * margEdfY Y s y ω| ≤ B) :
    bkrStat X Y s ω ≤ B ^ 2 := by
  unfold bkrStat
  by_cases hs : s.card = 0
  · have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    simp [hempty]
    positivity
  · have hterm : ∀ k ∈ s,
        (jointEdf X Y s (X k ω) (Y k ω) ω
          - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2 ≤ B ^ 2 := by
      intro k _
      have hz := h (X k ω) (Y k ω)
      let z : ℝ := jointEdf X Y s (X k ω) (Y k ω) ω
        - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω
      have hz' : |z| ≤ B := hz
      have h2 : z ^ 2 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg z) hz' 2
        simpa [sq_abs] using this
      simpa [z] using h2
    have hsum : ∑ k ∈ s,
        (jointEdf X Y s (X k ω) (Y k ω) ω
          - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2
        ≤ s.card * B ^ 2 := by
      calc ∑ k ∈ s, (jointEdf X Y s (X k ω) (Y k ω) ω
            - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2
          ≤ ∑ _k ∈ s, B ^ 2 := Finset.sum_le_sum hterm
        _ = s.card * B ^ 2 := by simp
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
    calc (s.card : ℝ)⁻¹ * ∑ k ∈ s,
          (jointEdf X Y s (X k ω) (Y k ω) ω
            - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2
        ≤ (s.card : ℝ)⁻¹ * (s.card * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 := by
          field_simp [ne_of_gt hcard]

/-- **The good-sample sandwich, uniform in `(x,y)`.** The sample `ω` is chosen
before the evaluation point, so the bound holds simultaneously at every `(x,y)`. -/
theorem exists_good_sample_sandwich (n : ℕ) (hn : 0 < n) {D : ℝ} (hD : 0 < D)
    (hbudget : ((n : ℝ) ^ 2) *
      (2 * Real.exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2)))) < 1) :
    ∃ (ω : EfronOmega n)
      (_hx : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
      (_hy : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))),
      ∀ x y : ℝ,
        |margEdfX (efronX n) (Finset.univ : Finset (Fin n)) x ω
            * margEdfY (efronY n) (Finset.univ : Finset (Fin n)) y ω
          - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n)) x y ω|
          < D + 2 * (n : ℝ)⁻¹ := by
  classical
  obtain ⟨ω, hx, hy, hcorners⟩ := exists_good_grid_hD n hn hD hbudget
  refine ⟨ω, hx, hy, fun x y => ?_⟩
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hD' : ∀ k l, 1 ≤ k → k ≤ (Finset.univ : Finset (Fin n)).card + 1 →
      1 ≤ l → l ≤ (Finset.univ : Finset (Fin n)).card + 1 →
      |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k) ω
        * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω
        - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k)
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω| < D := by
    intro k l hk1 hkn hl1 hln
    exact hcorners k l hk1 (by simpa [hcard] using hkn) hl1 (by simpa [hcard] using hln)
  have h := bivariateIndependenceCvM_sandwich_of_hD (X := efronX n) (Y := efronY n)
    (s := (Finset.univ : Finset (Fin n))) (ω := ω) hx hy
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hD' x y
  simpa [hcard] using h

/-- **The statistic-level good-sample bound.** With the budget of the grid
concentration theorem, there is a sample for which `bkrStat` is at most
`(D + 2/n)^2`. -/
theorem bkrStat_le_of_budget (n : ℕ) (hn : 0 < n) {D : ℝ} (hD : 0 < D)
    (hbudget : ((n : ℝ) ^ 2) *
      (2 * Real.exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2)))) < 1) :
    ∃ (ω : EfronOmega n)
      (_hx : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
      (_hy : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))),
      bkrStat (efronX n) (efronY n) (Finset.univ : Finset (Fin n)) ω
        ≤ (D + 2 * (n : ℝ)⁻¹) ^ 2 := by
  obtain ⟨ω, hx, hy, h⟩ := exists_good_sample_sandwich n hn hD hbudget
  refine ⟨ω, hx, hy, ?_⟩
  refine bkrStat_le_sq_of_pointwise (efronX n) (efronY n)
    (Finset.univ : Finset (Fin n)) ω ?_ ?_
  · positivity
  · intro x y
    rw [abs_sub_comm]
    exact (h x y).le

end SteinGate
