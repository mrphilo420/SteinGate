/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-5 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 5 are bracketed by `D2CDFTable5`.

## Roadmap

- ✔ `d2_theta5_ge`, `d2_theta5_le`, `d2_theta5_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell5_0 … d2_cdf_cell5_63` — the 64 cell bounds.
- ✔ `table5_cellHi_sum_eq`, `table5_cellLo_sum_eq`,
  `table5_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable5

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 5 -/

/-- `223/1625 ≤ d2_theta5`. -/
theorem d2_theta5_ge : (223/1625 : ℝ) ≤ d2_theta5 := by
  have hb := d2_eigenvalues₀_bracket (5 : Fin 12)
  change (d2_bracketLo (5 : Fin 12) : ℝ) ≤ d2_theta5 ∧
    d2_theta5 ≤ (d2_bracketHi (5 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta5 ≤ 115/838`. -/
theorem d2_theta5_le : d2_theta5 ≤ (115/838 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (5 : Fin 12)
  change (d2_bracketLo (5 : Fin 12) : ℝ) ≤ d2_theta5 ∧
    d2_theta5 ≤ (d2_bracketHi (5 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta5 > 0`. -/
theorem d2_theta5_pos : 0 < d2_theta5 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 223/1625) d2_theta5_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo5 k = p/q` for the lower boundary bracket `(p, q) = table5RLo[k]`. -/
def rLo5 (k : ℕ) : ℚ :=
  ((table5RLo.getD k 0).1 : ℚ) / ((table5RLo.getD k 0).2 : ℚ)

/-- `rHi5 k = p/q` for the upper boundary bracket `(p, q) = table5RHi[k]`. -/
def rHi5 (k : ℕ) : ℚ :=
  ((table5RHi.getD k 0).1 : ℚ) / ((table5RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ5 (k : ℕ) : ℤ :=
  (tailLoFix (table5RHi.getD k 0).1 (table5RHi.getD k 0).2).lo
    - (tailHiFix (table5RLo.getD (k+1) 0).1 (table5RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ5 (k : ℕ) : ℤ :=
  (tailHiFix (table5RLo.getD k 0).1 (table5RLo.getD k 0).2).hi
    - (tailLoFix (table5RHi.getD (k+1) 0).1 (table5RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_0 :
    max 0 ((((table5CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 0 0 = cellLoZ5 0 := rfl
  have hCH : table5CellHi.getD 0 0 = cellHiZ5 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 0) (rAHi := rHi5 0)
    (rBLo := rLo5 (0 + 1)) (rBHi := rHi5 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 0) - tailHi (rLo5 (0 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 0 0).1 (table5RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (0 + 1))
          ≤ (((tailHiFix (table5RLo.getD (0 + 1) 0).1
              (table5RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 0) : ℚ) : ℝ) - ((tailHi (rLo5 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 0) - tailLo (rHi5 (0 + 1))
        ≤ (((cellHiZ5 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 0)
          ≤ (((tailHiFix (table5RLo.getD 0 0).1
              (table5RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (0 + 1) 0).1
            (table5RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 0) : ℚ) : ℝ) - ((tailLo (rHi5 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_1 :
    max 0 ((((table5CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 1 0 = cellLoZ5 1 := rfl
  have hCH : table5CellHi.getD 1 0 = cellHiZ5 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 1) (rAHi := rHi5 1)
    (rBLo := rLo5 (1 + 1)) (rBHi := rHi5 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 1) - tailHi (rLo5 (1 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 1 0).1 (table5RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (1 + 1))
          ≤ (((tailHiFix (table5RLo.getD (1 + 1) 0).1
              (table5RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 1) : ℚ) : ℝ) - ((tailHi (rLo5 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 1) - tailLo (rHi5 (1 + 1))
        ≤ (((cellHiZ5 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 1)
          ≤ (((tailHiFix (table5RLo.getD 1 0).1
              (table5RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (1 + 1) 0).1
            (table5RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 1) : ℚ) : ℝ) - ((tailLo (rHi5 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_2 :
    max 0 ((((table5CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 2 0 = cellLoZ5 2 := rfl
  have hCH : table5CellHi.getD 2 0 = cellHiZ5 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 2) (rAHi := rHi5 2)
    (rBLo := rLo5 (2 + 1)) (rBHi := rHi5 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 2) - tailHi (rLo5 (2 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 2 0).1 (table5RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (2 + 1))
          ≤ (((tailHiFix (table5RLo.getD (2 + 1) 0).1
              (table5RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 2) : ℚ) : ℝ) - ((tailHi (rLo5 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 2) - tailLo (rHi5 (2 + 1))
        ≤ (((cellHiZ5 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 2)
          ≤ (((tailHiFix (table5RLo.getD 2 0).1
              (table5RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (2 + 1) 0).1
            (table5RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 2) : ℚ) : ℝ) - ((tailLo (rHi5 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_3 :
    max 0 ((((table5CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 3 0 = cellLoZ5 3 := rfl
  have hCH : table5CellHi.getD 3 0 = cellHiZ5 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 3) (rAHi := rHi5 3)
    (rBLo := rLo5 (3 + 1)) (rBHi := rHi5 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 3) - tailHi (rLo5 (3 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 3 0).1 (table5RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (3 + 1))
          ≤ (((tailHiFix (table5RLo.getD (3 + 1) 0).1
              (table5RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 3) : ℚ) : ℝ) - ((tailHi (rLo5 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 3) - tailLo (rHi5 (3 + 1))
        ≤ (((cellHiZ5 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 3)
          ≤ (((tailHiFix (table5RLo.getD 3 0).1
              (table5RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (3 + 1) 0).1
            (table5RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 3) : ℚ) : ℝ) - ((tailLo (rHi5 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_4 :
    max 0 ((((table5CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 4 0 = cellLoZ5 4 := rfl
  have hCH : table5CellHi.getD 4 0 = cellHiZ5 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 4) (rAHi := rHi5 4)
    (rBLo := rLo5 (4 + 1)) (rBHi := rHi5 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 4) - tailHi (rLo5 (4 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 4 0).1 (table5RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (4 + 1))
          ≤ (((tailHiFix (table5RLo.getD (4 + 1) 0).1
              (table5RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 4) : ℚ) : ℝ) - ((tailHi (rLo5 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 4) - tailLo (rHi5 (4 + 1))
        ≤ (((cellHiZ5 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 4)
          ≤ (((tailHiFix (table5RLo.getD 4 0).1
              (table5RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (4 + 1) 0).1
            (table5RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 4) : ℚ) : ℝ) - ((tailLo (rHi5 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_5 :
    max 0 ((((table5CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 5 0 = cellLoZ5 5 := rfl
  have hCH : table5CellHi.getD 5 0 = cellHiZ5 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 5) (rAHi := rHi5 5)
    (rBLo := rLo5 (5 + 1)) (rBHi := rHi5 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 5) - tailHi (rLo5 (5 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 5 0).1 (table5RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (5 + 1))
          ≤ (((tailHiFix (table5RLo.getD (5 + 1) 0).1
              (table5RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 5) : ℚ) : ℝ) - ((tailHi (rLo5 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 5) - tailLo (rHi5 (5 + 1))
        ≤ (((cellHiZ5 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 5)
          ≤ (((tailHiFix (table5RLo.getD 5 0).1
              (table5RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (5 + 1) 0).1
            (table5RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 5) : ℚ) : ℝ) - ((tailLo (rHi5 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_6 :
    max 0 ((((table5CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 6 0 = cellLoZ5 6 := rfl
  have hCH : table5CellHi.getD 6 0 = cellHiZ5 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 6) (rAHi := rHi5 6)
    (rBLo := rLo5 (6 + 1)) (rBHi := rHi5 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 6) - tailHi (rLo5 (6 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 6 0).1 (table5RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (6 + 1))
          ≤ (((tailHiFix (table5RLo.getD (6 + 1) 0).1
              (table5RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 6) : ℚ) : ℝ) - ((tailHi (rLo5 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 6) - tailLo (rHi5 (6 + 1))
        ≤ (((cellHiZ5 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 6)
          ≤ (((tailHiFix (table5RLo.getD 6 0).1
              (table5RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (6 + 1) 0).1
            (table5RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 6) : ℚ) : ℝ) - ((tailLo (rHi5 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_7 :
    max 0 ((((table5CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 7 0 = cellLoZ5 7 := rfl
  have hCH : table5CellHi.getD 7 0 = cellHiZ5 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 7) (rAHi := rHi5 7)
    (rBLo := rLo5 (7 + 1)) (rBHi := rHi5 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 7) - tailHi (rLo5 (7 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 7 0).1 (table5RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (7 + 1))
          ≤ (((tailHiFix (table5RLo.getD (7 + 1) 0).1
              (table5RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 7) : ℚ) : ℝ) - ((tailHi (rLo5 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 7) - tailLo (rHi5 (7 + 1))
        ≤ (((cellHiZ5 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 7)
          ≤ (((tailHiFix (table5RLo.getD 7 0).1
              (table5RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (7 + 1) 0).1
            (table5RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 7) : ℚ) : ℝ) - ((tailLo (rHi5 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_8 :
    max 0 ((((table5CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 8 0 = cellLoZ5 8 := rfl
  have hCH : table5CellHi.getD 8 0 = cellHiZ5 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 8) (rAHi := rHi5 8)
    (rBLo := rLo5 (8 + 1)) (rBHi := rHi5 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 8) - tailHi (rLo5 (8 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 8 0).1 (table5RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (8 + 1))
          ≤ (((tailHiFix (table5RLo.getD (8 + 1) 0).1
              (table5RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 8) : ℚ) : ℝ) - ((tailHi (rLo5 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 8) - tailLo (rHi5 (8 + 1))
        ≤ (((cellHiZ5 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 8)
          ≤ (((tailHiFix (table5RLo.getD 8 0).1
              (table5RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (8 + 1) 0).1
            (table5RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 8) : ℚ) : ℝ) - ((tailLo (rHi5 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_9 :
    max 0 ((((table5CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 9 0 = cellLoZ5 9 := rfl
  have hCH : table5CellHi.getD 9 0 = cellHiZ5 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 9) (rAHi := rHi5 9)
    (rBLo := rLo5 (9 + 1)) (rBHi := rHi5 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 9) - tailHi (rLo5 (9 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 9 0).1 (table5RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (9 + 1))
          ≤ (((tailHiFix (table5RLo.getD (9 + 1) 0).1
              (table5RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 9) : ℚ) : ℝ) - ((tailHi (rLo5 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 9) - tailLo (rHi5 (9 + 1))
        ≤ (((cellHiZ5 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 9)
          ≤ (((tailHiFix (table5RLo.getD 9 0).1
              (table5RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (9 + 1) 0).1
            (table5RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 9) : ℚ) : ℝ) - ((tailLo (rHi5 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_10 :
    max 0 ((((table5CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 10 0 = cellLoZ5 10 := rfl
  have hCH : table5CellHi.getD 10 0 = cellHiZ5 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 10) (rAHi := rHi5 10)
    (rBLo := rLo5 (10 + 1)) (rBHi := rHi5 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 10) - tailHi (rLo5 (10 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 10 0).1 (table5RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (10 + 1))
          ≤ (((tailHiFix (table5RLo.getD (10 + 1) 0).1
              (table5RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 10) : ℚ) : ℝ) - ((tailHi (rLo5 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 10) - tailLo (rHi5 (10 + 1))
        ≤ (((cellHiZ5 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 10)
          ≤ (((tailHiFix (table5RLo.getD 10 0).1
              (table5RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (10 + 1) 0).1
            (table5RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 10) : ℚ) : ℝ) - ((tailLo (rHi5 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_11 :
    max 0 ((((table5CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 11 0 = cellLoZ5 11 := rfl
  have hCH : table5CellHi.getD 11 0 = cellHiZ5 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 11) (rAHi := rHi5 11)
    (rBLo := rLo5 (11 + 1)) (rBHi := rHi5 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 11) - tailHi (rLo5 (11 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 11 0).1 (table5RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (11 + 1))
          ≤ (((tailHiFix (table5RLo.getD (11 + 1) 0).1
              (table5RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 11) : ℚ) : ℝ) - ((tailHi (rLo5 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 11) - tailLo (rHi5 (11 + 1))
        ≤ (((cellHiZ5 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 11)
          ≤ (((tailHiFix (table5RLo.getD 11 0).1
              (table5RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (11 + 1) 0).1
            (table5RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 11) : ℚ) : ℝ) - ((tailLo (rHi5 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_12 :
    max 0 ((((table5CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 12 0 = cellLoZ5 12 := rfl
  have hCH : table5CellHi.getD 12 0 = cellHiZ5 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 12) (rAHi := rHi5 12)
    (rBLo := rLo5 (12 + 1)) (rBHi := rHi5 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 12) - tailHi (rLo5 (12 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 12 0).1 (table5RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (12 + 1))
          ≤ (((tailHiFix (table5RLo.getD (12 + 1) 0).1
              (table5RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 12) : ℚ) : ℝ) - ((tailHi (rLo5 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 12) - tailLo (rHi5 (12 + 1))
        ≤ (((cellHiZ5 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 12)
          ≤ (((tailHiFix (table5RLo.getD 12 0).1
              (table5RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (12 + 1) 0).1
            (table5RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 12) : ℚ) : ℝ) - ((tailLo (rHi5 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_13 :
    max 0 ((((table5CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 13 0 = cellLoZ5 13 := rfl
  have hCH : table5CellHi.getD 13 0 = cellHiZ5 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 13) (rAHi := rHi5 13)
    (rBLo := rLo5 (13 + 1)) (rBHi := rHi5 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 13) - tailHi (rLo5 (13 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 13 0).1 (table5RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (13 + 1))
          ≤ (((tailHiFix (table5RLo.getD (13 + 1) 0).1
              (table5RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 13) : ℚ) : ℝ) - ((tailHi (rLo5 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 13) - tailLo (rHi5 (13 + 1))
        ≤ (((cellHiZ5 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 13)
          ≤ (((tailHiFix (table5RLo.getD 13 0).1
              (table5RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (13 + 1) 0).1
            (table5RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 13) : ℚ) : ℝ) - ((tailLo (rHi5 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_14 :
    max 0 ((((table5CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 14 0 = cellLoZ5 14 := rfl
  have hCH : table5CellHi.getD 14 0 = cellHiZ5 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 14) (rAHi := rHi5 14)
    (rBLo := rLo5 (14 + 1)) (rBHi := rHi5 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 14) - tailHi (rLo5 (14 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 14 0).1 (table5RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (14 + 1))
          ≤ (((tailHiFix (table5RLo.getD (14 + 1) 0).1
              (table5RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 14) : ℚ) : ℝ) - ((tailHi (rLo5 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 14) - tailLo (rHi5 (14 + 1))
        ≤ (((cellHiZ5 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 14)
          ≤ (((tailHiFix (table5RLo.getD 14 0).1
              (table5RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (14 + 1) 0).1
            (table5RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 14) : ℚ) : ℝ) - ((tailLo (rHi5 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_15 :
    max 0 ((((table5CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 15 0 = cellLoZ5 15 := rfl
  have hCH : table5CellHi.getD 15 0 = cellHiZ5 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 15) (rAHi := rHi5 15)
    (rBLo := rLo5 (15 + 1)) (rBHi := rHi5 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 15) - tailHi (rLo5 (15 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 15 0).1 (table5RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (15 + 1))
          ≤ (((tailHiFix (table5RLo.getD (15 + 1) 0).1
              (table5RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 15) : ℚ) : ℝ) - ((tailHi (rLo5 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 15) - tailLo (rHi5 (15 + 1))
        ≤ (((cellHiZ5 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 15)
          ≤ (((tailHiFix (table5RLo.getD 15 0).1
              (table5RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (15 + 1) 0).1
            (table5RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 15) : ℚ) : ℝ) - ((tailLo (rHi5 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_16 :
    max 0 ((((table5CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 16 0 = cellLoZ5 16 := rfl
  have hCH : table5CellHi.getD 16 0 = cellHiZ5 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 16) (rAHi := rHi5 16)
    (rBLo := rLo5 (16 + 1)) (rBHi := rHi5 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 16) - tailHi (rLo5 (16 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 16 0).1 (table5RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (16 + 1))
          ≤ (((tailHiFix (table5RLo.getD (16 + 1) 0).1
              (table5RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 16) : ℚ) : ℝ) - ((tailHi (rLo5 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 16) - tailLo (rHi5 (16 + 1))
        ≤ (((cellHiZ5 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 16)
          ≤ (((tailHiFix (table5RLo.getD 16 0).1
              (table5RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (16 + 1) 0).1
            (table5RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 16) : ℚ) : ℝ) - ((tailLo (rHi5 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_17 :
    max 0 ((((table5CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 17 0 = cellLoZ5 17 := rfl
  have hCH : table5CellHi.getD 17 0 = cellHiZ5 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 17) (rAHi := rHi5 17)
    (rBLo := rLo5 (17 + 1)) (rBHi := rHi5 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 17) - tailHi (rLo5 (17 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 17 0).1 (table5RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (17 + 1))
          ≤ (((tailHiFix (table5RLo.getD (17 + 1) 0).1
              (table5RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 17) : ℚ) : ℝ) - ((tailHi (rLo5 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 17) - tailLo (rHi5 (17 + 1))
        ≤ (((cellHiZ5 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 17)
          ≤ (((tailHiFix (table5RLo.getD 17 0).1
              (table5RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (17 + 1) 0).1
            (table5RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 17) : ℚ) : ℝ) - ((tailLo (rHi5 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_18 :
    max 0 ((((table5CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 18 0 = cellLoZ5 18 := rfl
  have hCH : table5CellHi.getD 18 0 = cellHiZ5 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 18) (rAHi := rHi5 18)
    (rBLo := rLo5 (18 + 1)) (rBHi := rHi5 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 18) - tailHi (rLo5 (18 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 18 0).1 (table5RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (18 + 1))
          ≤ (((tailHiFix (table5RLo.getD (18 + 1) 0).1
              (table5RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 18) : ℚ) : ℝ) - ((tailHi (rLo5 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 18) - tailLo (rHi5 (18 + 1))
        ≤ (((cellHiZ5 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 18)
          ≤ (((tailHiFix (table5RLo.getD 18 0).1
              (table5RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (18 + 1) 0).1
            (table5RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 18) : ℚ) : ℝ) - ((tailLo (rHi5 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_19 :
    max 0 ((((table5CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 19 0 = cellLoZ5 19 := rfl
  have hCH : table5CellHi.getD 19 0 = cellHiZ5 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 19) (rAHi := rHi5 19)
    (rBLo := rLo5 (19 + 1)) (rBHi := rHi5 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 19) - tailHi (rLo5 (19 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 19 0).1 (table5RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (19 + 1))
          ≤ (((tailHiFix (table5RLo.getD (19 + 1) 0).1
              (table5RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 19) : ℚ) : ℝ) - ((tailHi (rLo5 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 19) - tailLo (rHi5 (19 + 1))
        ≤ (((cellHiZ5 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 19)
          ≤ (((tailHiFix (table5RLo.getD 19 0).1
              (table5RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (19 + 1) 0).1
            (table5RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 19) : ℚ) : ℝ) - ((tailLo (rHi5 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_20 :
    max 0 ((((table5CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 20 0 = cellLoZ5 20 := rfl
  have hCH : table5CellHi.getD 20 0 = cellHiZ5 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 20) (rAHi := rHi5 20)
    (rBLo := rLo5 (20 + 1)) (rBHi := rHi5 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 20) - tailHi (rLo5 (20 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 20 0).1 (table5RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (20 + 1))
          ≤ (((tailHiFix (table5RLo.getD (20 + 1) 0).1
              (table5RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 20) : ℚ) : ℝ) - ((tailHi (rLo5 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 20) - tailLo (rHi5 (20 + 1))
        ≤ (((cellHiZ5 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 20)
          ≤ (((tailHiFix (table5RLo.getD 20 0).1
              (table5RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (20 + 1) 0).1
            (table5RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 20) : ℚ) : ℝ) - ((tailLo (rHi5 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_21 :
    max 0 ((((table5CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 21 0 = cellLoZ5 21 := rfl
  have hCH : table5CellHi.getD 21 0 = cellHiZ5 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 21) (rAHi := rHi5 21)
    (rBLo := rLo5 (21 + 1)) (rBHi := rHi5 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 21) - tailHi (rLo5 (21 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 21 0).1 (table5RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (21 + 1))
          ≤ (((tailHiFix (table5RLo.getD (21 + 1) 0).1
              (table5RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 21) : ℚ) : ℝ) - ((tailHi (rLo5 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 21) - tailLo (rHi5 (21 + 1))
        ≤ (((cellHiZ5 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 21)
          ≤ (((tailHiFix (table5RLo.getD 21 0).1
              (table5RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (21 + 1) 0).1
            (table5RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 21) : ℚ) : ℝ) - ((tailLo (rHi5 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_22 :
    max 0 ((((table5CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 22 0 = cellLoZ5 22 := rfl
  have hCH : table5CellHi.getD 22 0 = cellHiZ5 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 22) (rAHi := rHi5 22)
    (rBLo := rLo5 (22 + 1)) (rBHi := rHi5 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 22) - tailHi (rLo5 (22 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 22 0).1 (table5RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (22 + 1))
          ≤ (((tailHiFix (table5RLo.getD (22 + 1) 0).1
              (table5RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 22) : ℚ) : ℝ) - ((tailHi (rLo5 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 22) - tailLo (rHi5 (22 + 1))
        ≤ (((cellHiZ5 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 22)
          ≤ (((tailHiFix (table5RLo.getD 22 0).1
              (table5RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (22 + 1) 0).1
            (table5RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 22) : ℚ) : ℝ) - ((tailLo (rHi5 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_23 :
    max 0 ((((table5CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 23 0 = cellLoZ5 23 := rfl
  have hCH : table5CellHi.getD 23 0 = cellHiZ5 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 23) (rAHi := rHi5 23)
    (rBLo := rLo5 (23 + 1)) (rBHi := rHi5 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 23) - tailHi (rLo5 (23 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 23 0).1 (table5RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (23 + 1))
          ≤ (((tailHiFix (table5RLo.getD (23 + 1) 0).1
              (table5RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 23) : ℚ) : ℝ) - ((tailHi (rLo5 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 23) - tailLo (rHi5 (23 + 1))
        ≤ (((cellHiZ5 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 23)
          ≤ (((tailHiFix (table5RLo.getD 23 0).1
              (table5RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (23 + 1) 0).1
            (table5RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 23) : ℚ) : ℝ) - ((tailLo (rHi5 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_24 :
    max 0 ((((table5CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 24 0 = cellLoZ5 24 := rfl
  have hCH : table5CellHi.getD 24 0 = cellHiZ5 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 24) (rAHi := rHi5 24)
    (rBLo := rLo5 (24 + 1)) (rBHi := rHi5 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 24) - tailHi (rLo5 (24 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 24 0).1 (table5RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (24 + 1))
          ≤ (((tailHiFix (table5RLo.getD (24 + 1) 0).1
              (table5RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 24) : ℚ) : ℝ) - ((tailHi (rLo5 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 24) - tailLo (rHi5 (24 + 1))
        ≤ (((cellHiZ5 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 24)
          ≤ (((tailHiFix (table5RLo.getD 24 0).1
              (table5RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (24 + 1) 0).1
            (table5RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 24) : ℚ) : ℝ) - ((tailLo (rHi5 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_25 :
    max 0 ((((table5CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 25 0 = cellLoZ5 25 := rfl
  have hCH : table5CellHi.getD 25 0 = cellHiZ5 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 25) (rAHi := rHi5 25)
    (rBLo := rLo5 (25 + 1)) (rBHi := rHi5 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 25) - tailHi (rLo5 (25 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 25 0).1 (table5RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (25 + 1))
          ≤ (((tailHiFix (table5RLo.getD (25 + 1) 0).1
              (table5RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 25) : ℚ) : ℝ) - ((tailHi (rLo5 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 25) - tailLo (rHi5 (25 + 1))
        ≤ (((cellHiZ5 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 25)
          ≤ (((tailHiFix (table5RLo.getD 25 0).1
              (table5RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (25 + 1) 0).1
            (table5RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 25) : ℚ) : ℝ) - ((tailLo (rHi5 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_26 :
    max 0 ((((table5CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 26 0 = cellLoZ5 26 := rfl
  have hCH : table5CellHi.getD 26 0 = cellHiZ5 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 26) (rAHi := rHi5 26)
    (rBLo := rLo5 (26 + 1)) (rBHi := rHi5 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 26) - tailHi (rLo5 (26 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 26 0).1 (table5RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (26 + 1))
          ≤ (((tailHiFix (table5RLo.getD (26 + 1) 0).1
              (table5RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 26) : ℚ) : ℝ) - ((tailHi (rLo5 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 26) - tailLo (rHi5 (26 + 1))
        ≤ (((cellHiZ5 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 26)
          ≤ (((tailHiFix (table5RLo.getD 26 0).1
              (table5RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (26 + 1) 0).1
            (table5RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 26) : ℚ) : ℝ) - ((tailLo (rHi5 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_27 :
    max 0 ((((table5CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 27 0 = cellLoZ5 27 := rfl
  have hCH : table5CellHi.getD 27 0 = cellHiZ5 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 27) (rAHi := rHi5 27)
    (rBLo := rLo5 (27 + 1)) (rBHi := rHi5 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 27) - tailHi (rLo5 (27 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 27 0).1 (table5RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (27 + 1))
          ≤ (((tailHiFix (table5RLo.getD (27 + 1) 0).1
              (table5RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 27) : ℚ) : ℝ) - ((tailHi (rLo5 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 27) - tailLo (rHi5 (27 + 1))
        ≤ (((cellHiZ5 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 27)
          ≤ (((tailHiFix (table5RLo.getD 27 0).1
              (table5RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (27 + 1) 0).1
            (table5RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 27) : ℚ) : ℝ) - ((tailLo (rHi5 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_28 :
    max 0 ((((table5CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 28 0 = cellLoZ5 28 := rfl
  have hCH : table5CellHi.getD 28 0 = cellHiZ5 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 28) (rAHi := rHi5 28)
    (rBLo := rLo5 (28 + 1)) (rBHi := rHi5 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 28) - tailHi (rLo5 (28 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 28 0).1 (table5RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (28 + 1))
          ≤ (((tailHiFix (table5RLo.getD (28 + 1) 0).1
              (table5RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 28) : ℚ) : ℝ) - ((tailHi (rLo5 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 28) - tailLo (rHi5 (28 + 1))
        ≤ (((cellHiZ5 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 28)
          ≤ (((tailHiFix (table5RLo.getD 28 0).1
              (table5RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (28 + 1) 0).1
            (table5RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 28) : ℚ) : ℝ) - ((tailLo (rHi5 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_29 :
    max 0 ((((table5CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 29 0 = cellLoZ5 29 := rfl
  have hCH : table5CellHi.getD 29 0 = cellHiZ5 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 29) (rAHi := rHi5 29)
    (rBLo := rLo5 (29 + 1)) (rBHi := rHi5 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 29) - tailHi (rLo5 (29 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 29 0).1 (table5RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (29 + 1))
          ≤ (((tailHiFix (table5RLo.getD (29 + 1) 0).1
              (table5RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 29) : ℚ) : ℝ) - ((tailHi (rLo5 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 29) - tailLo (rHi5 (29 + 1))
        ≤ (((cellHiZ5 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 29)
          ≤ (((tailHiFix (table5RLo.getD 29 0).1
              (table5RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (29 + 1) 0).1
            (table5RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 29) : ℚ) : ℝ) - ((tailLo (rHi5 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_30 :
    max 0 ((((table5CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 30 0 = cellLoZ5 30 := rfl
  have hCH : table5CellHi.getD 30 0 = cellHiZ5 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 30) (rAHi := rHi5 30)
    (rBLo := rLo5 (30 + 1)) (rBHi := rHi5 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 30) - tailHi (rLo5 (30 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 30 0).1 (table5RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (30 + 1))
          ≤ (((tailHiFix (table5RLo.getD (30 + 1) 0).1
              (table5RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 30) : ℚ) : ℝ) - ((tailHi (rLo5 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 30) - tailLo (rHi5 (30 + 1))
        ≤ (((cellHiZ5 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 30)
          ≤ (((tailHiFix (table5RLo.getD 30 0).1
              (table5RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (30 + 1) 0).1
            (table5RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 30) : ℚ) : ℝ) - ((tailLo (rHi5 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_31 :
    max 0 ((((table5CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 31 0 = cellLoZ5 31 := rfl
  have hCH : table5CellHi.getD 31 0 = cellHiZ5 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 31) (rAHi := rHi5 31)
    (rBLo := rLo5 (31 + 1)) (rBHi := rHi5 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 31) - tailHi (rLo5 (31 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 31 0).1 (table5RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (31 + 1))
          ≤ (((tailHiFix (table5RLo.getD (31 + 1) 0).1
              (table5RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 31) : ℚ) : ℝ) - ((tailHi (rLo5 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 31) - tailLo (rHi5 (31 + 1))
        ≤ (((cellHiZ5 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 31)
          ≤ (((tailHiFix (table5RLo.getD 31 0).1
              (table5RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (31 + 1) 0).1
            (table5RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 31) : ℚ) : ℝ) - ((tailLo (rHi5 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_32 :
    max 0 ((((table5CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 32 0 = cellLoZ5 32 := rfl
  have hCH : table5CellHi.getD 32 0 = cellHiZ5 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 32) (rAHi := rHi5 32)
    (rBLo := rLo5 (32 + 1)) (rBHi := rHi5 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 32) - tailHi (rLo5 (32 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 32 0).1 (table5RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (32 + 1))
          ≤ (((tailHiFix (table5RLo.getD (32 + 1) 0).1
              (table5RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 32) : ℚ) : ℝ) - ((tailHi (rLo5 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 32) - tailLo (rHi5 (32 + 1))
        ≤ (((cellHiZ5 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 32)
          ≤ (((tailHiFix (table5RLo.getD 32 0).1
              (table5RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (32 + 1) 0).1
            (table5RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 32) : ℚ) : ℝ) - ((tailLo (rHi5 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_33 :
    max 0 ((((table5CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 33 0 = cellLoZ5 33 := rfl
  have hCH : table5CellHi.getD 33 0 = cellHiZ5 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 33) (rAHi := rHi5 33)
    (rBLo := rLo5 (33 + 1)) (rBHi := rHi5 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 33) - tailHi (rLo5 (33 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 33 0).1 (table5RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (33 + 1))
          ≤ (((tailHiFix (table5RLo.getD (33 + 1) 0).1
              (table5RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 33) : ℚ) : ℝ) - ((tailHi (rLo5 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 33) - tailLo (rHi5 (33 + 1))
        ≤ (((cellHiZ5 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 33)
          ≤ (((tailHiFix (table5RLo.getD 33 0).1
              (table5RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (33 + 1) 0).1
            (table5RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 33) : ℚ) : ℝ) - ((tailLo (rHi5 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_34 :
    max 0 ((((table5CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 34 0 = cellLoZ5 34 := rfl
  have hCH : table5CellHi.getD 34 0 = cellHiZ5 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 34) (rAHi := rHi5 34)
    (rBLo := rLo5 (34 + 1)) (rBHi := rHi5 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 34) - tailHi (rLo5 (34 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 34 0).1 (table5RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (34 + 1))
          ≤ (((tailHiFix (table5RLo.getD (34 + 1) 0).1
              (table5RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 34) : ℚ) : ℝ) - ((tailHi (rLo5 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 34) - tailLo (rHi5 (34 + 1))
        ≤ (((cellHiZ5 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 34)
          ≤ (((tailHiFix (table5RLo.getD 34 0).1
              (table5RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (34 + 1) 0).1
            (table5RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 34) : ℚ) : ℝ) - ((tailLo (rHi5 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_35 :
    max 0 ((((table5CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 35 0 = cellLoZ5 35 := rfl
  have hCH : table5CellHi.getD 35 0 = cellHiZ5 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 35) (rAHi := rHi5 35)
    (rBLo := rLo5 (35 + 1)) (rBHi := rHi5 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 35) - tailHi (rLo5 (35 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 35 0).1 (table5RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (35 + 1))
          ≤ (((tailHiFix (table5RLo.getD (35 + 1) 0).1
              (table5RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 35) : ℚ) : ℝ) - ((tailHi (rLo5 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 35) - tailLo (rHi5 (35 + 1))
        ≤ (((cellHiZ5 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 35)
          ≤ (((tailHiFix (table5RLo.getD 35 0).1
              (table5RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (35 + 1) 0).1
            (table5RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 35) : ℚ) : ℝ) - ((tailLo (rHi5 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_36 :
    max 0 ((((table5CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 36 0 = cellLoZ5 36 := rfl
  have hCH : table5CellHi.getD 36 0 = cellHiZ5 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 36) (rAHi := rHi5 36)
    (rBLo := rLo5 (36 + 1)) (rBHi := rHi5 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 36) - tailHi (rLo5 (36 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 36 0).1 (table5RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (36 + 1))
          ≤ (((tailHiFix (table5RLo.getD (36 + 1) 0).1
              (table5RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 36) : ℚ) : ℝ) - ((tailHi (rLo5 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 36) - tailLo (rHi5 (36 + 1))
        ≤ (((cellHiZ5 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 36)
          ≤ (((tailHiFix (table5RLo.getD 36 0).1
              (table5RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (36 + 1) 0).1
            (table5RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 36) : ℚ) : ℝ) - ((tailLo (rHi5 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_37 :
    max 0 ((((table5CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 37 0 = cellLoZ5 37 := rfl
  have hCH : table5CellHi.getD 37 0 = cellHiZ5 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 37) (rAHi := rHi5 37)
    (rBLo := rLo5 (37 + 1)) (rBHi := rHi5 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 37) - tailHi (rLo5 (37 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 37 0).1 (table5RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (37 + 1))
          ≤ (((tailHiFix (table5RLo.getD (37 + 1) 0).1
              (table5RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 37) : ℚ) : ℝ) - ((tailHi (rLo5 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 37) - tailLo (rHi5 (37 + 1))
        ≤ (((cellHiZ5 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 37)
          ≤ (((tailHiFix (table5RLo.getD 37 0).1
              (table5RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (37 + 1) 0).1
            (table5RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 37) : ℚ) : ℝ) - ((tailLo (rHi5 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_38 :
    max 0 ((((table5CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 38 0 = cellLoZ5 38 := rfl
  have hCH : table5CellHi.getD 38 0 = cellHiZ5 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 38) (rAHi := rHi5 38)
    (rBLo := rLo5 (38 + 1)) (rBHi := rHi5 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 38) - tailHi (rLo5 (38 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 38 0).1 (table5RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (38 + 1))
          ≤ (((tailHiFix (table5RLo.getD (38 + 1) 0).1
              (table5RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 38) : ℚ) : ℝ) - ((tailHi (rLo5 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 38) - tailLo (rHi5 (38 + 1))
        ≤ (((cellHiZ5 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 38)
          ≤ (((tailHiFix (table5RLo.getD 38 0).1
              (table5RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (38 + 1) 0).1
            (table5RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 38) : ℚ) : ℝ) - ((tailLo (rHi5 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_39 :
    max 0 ((((table5CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 39 0 = cellLoZ5 39 := rfl
  have hCH : table5CellHi.getD 39 0 = cellHiZ5 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 39) (rAHi := rHi5 39)
    (rBLo := rLo5 (39 + 1)) (rBHi := rHi5 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 39) - tailHi (rLo5 (39 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 39 0).1 (table5RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (39 + 1))
          ≤ (((tailHiFix (table5RLo.getD (39 + 1) 0).1
              (table5RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 39) : ℚ) : ℝ) - ((tailHi (rLo5 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 39) - tailLo (rHi5 (39 + 1))
        ≤ (((cellHiZ5 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 39)
          ≤ (((tailHiFix (table5RLo.getD 39 0).1
              (table5RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (39 + 1) 0).1
            (table5RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 39) : ℚ) : ℝ) - ((tailLo (rHi5 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_40 :
    max 0 ((((table5CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 40 0 = cellLoZ5 40 := rfl
  have hCH : table5CellHi.getD 40 0 = cellHiZ5 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 40) (rAHi := rHi5 40)
    (rBLo := rLo5 (40 + 1)) (rBHi := rHi5 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 40) - tailHi (rLo5 (40 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 40 0).1 (table5RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (40 + 1))
          ≤ (((tailHiFix (table5RLo.getD (40 + 1) 0).1
              (table5RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 40) : ℚ) : ℝ) - ((tailHi (rLo5 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 40) - tailLo (rHi5 (40 + 1))
        ≤ (((cellHiZ5 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 40)
          ≤ (((tailHiFix (table5RLo.getD 40 0).1
              (table5RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (40 + 1) 0).1
            (table5RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 40) : ℚ) : ℝ) - ((tailLo (rHi5 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_41 :
    max 0 ((((table5CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 41 0 = cellLoZ5 41 := rfl
  have hCH : table5CellHi.getD 41 0 = cellHiZ5 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 41) (rAHi := rHi5 41)
    (rBLo := rLo5 (41 + 1)) (rBHi := rHi5 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 41) - tailHi (rLo5 (41 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 41 0).1 (table5RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (41 + 1))
          ≤ (((tailHiFix (table5RLo.getD (41 + 1) 0).1
              (table5RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 41) : ℚ) : ℝ) - ((tailHi (rLo5 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 41) - tailLo (rHi5 (41 + 1))
        ≤ (((cellHiZ5 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 41)
          ≤ (((tailHiFix (table5RLo.getD 41 0).1
              (table5RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (41 + 1) 0).1
            (table5RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 41) : ℚ) : ℝ) - ((tailLo (rHi5 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_42 :
    max 0 ((((table5CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 42 0 = cellLoZ5 42 := rfl
  have hCH : table5CellHi.getD 42 0 = cellHiZ5 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 42) (rAHi := rHi5 42)
    (rBLo := rLo5 (42 + 1)) (rBHi := rHi5 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 42) - tailHi (rLo5 (42 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 42 0).1 (table5RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (42 + 1))
          ≤ (((tailHiFix (table5RLo.getD (42 + 1) 0).1
              (table5RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 42) : ℚ) : ℝ) - ((tailHi (rLo5 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 42) - tailLo (rHi5 (42 + 1))
        ≤ (((cellHiZ5 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 42)
          ≤ (((tailHiFix (table5RLo.getD 42 0).1
              (table5RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (42 + 1) 0).1
            (table5RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 42) : ℚ) : ℝ) - ((tailLo (rHi5 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_43 :
    max 0 ((((table5CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 43 0 = cellLoZ5 43 := rfl
  have hCH : table5CellHi.getD 43 0 = cellHiZ5 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 43) (rAHi := rHi5 43)
    (rBLo := rLo5 (43 + 1)) (rBHi := rHi5 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 43) - tailHi (rLo5 (43 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 43 0).1 (table5RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (43 + 1))
          ≤ (((tailHiFix (table5RLo.getD (43 + 1) 0).1
              (table5RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 43) : ℚ) : ℝ) - ((tailHi (rLo5 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 43) - tailLo (rHi5 (43 + 1))
        ≤ (((cellHiZ5 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 43)
          ≤ (((tailHiFix (table5RLo.getD 43 0).1
              (table5RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (43 + 1) 0).1
            (table5RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 43) : ℚ) : ℝ) - ((tailLo (rHi5 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_44 :
    max 0 ((((table5CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 44 0 = cellLoZ5 44 := rfl
  have hCH : table5CellHi.getD 44 0 = cellHiZ5 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 44) (rAHi := rHi5 44)
    (rBLo := rLo5 (44 + 1)) (rBHi := rHi5 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 44) - tailHi (rLo5 (44 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 44 0).1 (table5RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (44 + 1))
          ≤ (((tailHiFix (table5RLo.getD (44 + 1) 0).1
              (table5RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 44) : ℚ) : ℝ) - ((tailHi (rLo5 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 44) - tailLo (rHi5 (44 + 1))
        ≤ (((cellHiZ5 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 44)
          ≤ (((tailHiFix (table5RLo.getD 44 0).1
              (table5RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (44 + 1) 0).1
            (table5RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 44) : ℚ) : ℝ) - ((tailLo (rHi5 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_45 :
    max 0 ((((table5CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 45 0 = cellLoZ5 45 := rfl
  have hCH : table5CellHi.getD 45 0 = cellHiZ5 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 45) (rAHi := rHi5 45)
    (rBLo := rLo5 (45 + 1)) (rBHi := rHi5 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 45) - tailHi (rLo5 (45 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 45 0).1 (table5RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (45 + 1))
          ≤ (((tailHiFix (table5RLo.getD (45 + 1) 0).1
              (table5RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 45) : ℚ) : ℝ) - ((tailHi (rLo5 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 45) - tailLo (rHi5 (45 + 1))
        ≤ (((cellHiZ5 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 45)
          ≤ (((tailHiFix (table5RLo.getD 45 0).1
              (table5RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (45 + 1) 0).1
            (table5RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 45) : ℚ) : ℝ) - ((tailLo (rHi5 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_46 :
    max 0 ((((table5CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 46 0 = cellLoZ5 46 := rfl
  have hCH : table5CellHi.getD 46 0 = cellHiZ5 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 46) (rAHi := rHi5 46)
    (rBLo := rLo5 (46 + 1)) (rBHi := rHi5 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 46) - tailHi (rLo5 (46 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 46 0).1 (table5RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (46 + 1))
          ≤ (((tailHiFix (table5RLo.getD (46 + 1) 0).1
              (table5RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 46) : ℚ) : ℝ) - ((tailHi (rLo5 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 46) - tailLo (rHi5 (46 + 1))
        ≤ (((cellHiZ5 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 46)
          ≤ (((tailHiFix (table5RLo.getD 46 0).1
              (table5RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (46 + 1) 0).1
            (table5RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 46) : ℚ) : ℝ) - ((tailLo (rHi5 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_47 :
    max 0 ((((table5CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 47 0 = cellLoZ5 47 := rfl
  have hCH : table5CellHi.getD 47 0 = cellHiZ5 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 47) (rAHi := rHi5 47)
    (rBLo := rLo5 (47 + 1)) (rBHi := rHi5 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 47) - tailHi (rLo5 (47 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 47 0).1 (table5RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (47 + 1))
          ≤ (((tailHiFix (table5RLo.getD (47 + 1) 0).1
              (table5RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 47) : ℚ) : ℝ) - ((tailHi (rLo5 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 47) - tailLo (rHi5 (47 + 1))
        ≤ (((cellHiZ5 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 47)
          ≤ (((tailHiFix (table5RLo.getD 47 0).1
              (table5RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (47 + 1) 0).1
            (table5RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 47) : ℚ) : ℝ) - ((tailLo (rHi5 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_48 :
    max 0 ((((table5CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 48 0 = cellLoZ5 48 := rfl
  have hCH : table5CellHi.getD 48 0 = cellHiZ5 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 48) (rAHi := rHi5 48)
    (rBLo := rLo5 (48 + 1)) (rBHi := rHi5 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 48) - tailHi (rLo5 (48 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 48 0).1 (table5RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (48 + 1))
          ≤ (((tailHiFix (table5RLo.getD (48 + 1) 0).1
              (table5RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 48) : ℚ) : ℝ) - ((tailHi (rLo5 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 48) - tailLo (rHi5 (48 + 1))
        ≤ (((cellHiZ5 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 48)
          ≤ (((tailHiFix (table5RLo.getD 48 0).1
              (table5RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (48 + 1) 0).1
            (table5RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 48) : ℚ) : ℝ) - ((tailLo (rHi5 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_49 :
    max 0 ((((table5CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 49 0 = cellLoZ5 49 := rfl
  have hCH : table5CellHi.getD 49 0 = cellHiZ5 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 49) (rAHi := rHi5 49)
    (rBLo := rLo5 (49 + 1)) (rBHi := rHi5 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 49) - tailHi (rLo5 (49 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 49 0).1 (table5RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (49 + 1))
          ≤ (((tailHiFix (table5RLo.getD (49 + 1) 0).1
              (table5RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 49) : ℚ) : ℝ) - ((tailHi (rLo5 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 49) - tailLo (rHi5 (49 + 1))
        ≤ (((cellHiZ5 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 49)
          ≤ (((tailHiFix (table5RLo.getD 49 0).1
              (table5RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (49 + 1) 0).1
            (table5RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 49) : ℚ) : ℝ) - ((tailLo (rHi5 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_50 :
    max 0 ((((table5CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 50 0 = cellLoZ5 50 := rfl
  have hCH : table5CellHi.getD 50 0 = cellHiZ5 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 50) (rAHi := rHi5 50)
    (rBLo := rLo5 (50 + 1)) (rBHi := rHi5 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 50) - tailHi (rLo5 (50 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 50 0).1 (table5RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (50 + 1))
          ≤ (((tailHiFix (table5RLo.getD (50 + 1) 0).1
              (table5RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 50) : ℚ) : ℝ) - ((tailHi (rLo5 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 50) - tailLo (rHi5 (50 + 1))
        ≤ (((cellHiZ5 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 50)
          ≤ (((tailHiFix (table5RLo.getD 50 0).1
              (table5RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (50 + 1) 0).1
            (table5RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 50) : ℚ) : ℝ) - ((tailLo (rHi5 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_51 :
    max 0 ((((table5CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 51 0 = cellLoZ5 51 := rfl
  have hCH : table5CellHi.getD 51 0 = cellHiZ5 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 51) (rAHi := rHi5 51)
    (rBLo := rLo5 (51 + 1)) (rBHi := rHi5 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 51) - tailHi (rLo5 (51 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 51 0).1 (table5RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (51 + 1))
          ≤ (((tailHiFix (table5RLo.getD (51 + 1) 0).1
              (table5RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 51) : ℚ) : ℝ) - ((tailHi (rLo5 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 51) - tailLo (rHi5 (51 + 1))
        ≤ (((cellHiZ5 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 51)
          ≤ (((tailHiFix (table5RLo.getD 51 0).1
              (table5RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (51 + 1) 0).1
            (table5RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 51) : ℚ) : ℝ) - ((tailLo (rHi5 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_52 :
    max 0 ((((table5CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 52 0 = cellLoZ5 52 := rfl
  have hCH : table5CellHi.getD 52 0 = cellHiZ5 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 52) (rAHi := rHi5 52)
    (rBLo := rLo5 (52 + 1)) (rBHi := rHi5 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 52) - tailHi (rLo5 (52 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 52 0).1 (table5RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (52 + 1))
          ≤ (((tailHiFix (table5RLo.getD (52 + 1) 0).1
              (table5RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 52) : ℚ) : ℝ) - ((tailHi (rLo5 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 52) - tailLo (rHi5 (52 + 1))
        ≤ (((cellHiZ5 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 52)
          ≤ (((tailHiFix (table5RLo.getD 52 0).1
              (table5RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (52 + 1) 0).1
            (table5RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 52) : ℚ) : ℝ) - ((tailLo (rHi5 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_53 :
    max 0 ((((table5CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 53 0 = cellLoZ5 53 := rfl
  have hCH : table5CellHi.getD 53 0 = cellHiZ5 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 53) (rAHi := rHi5 53)
    (rBLo := rLo5 (53 + 1)) (rBHi := rHi5 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 53) - tailHi (rLo5 (53 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 53 0).1 (table5RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (53 + 1))
          ≤ (((tailHiFix (table5RLo.getD (53 + 1) 0).1
              (table5RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 53) : ℚ) : ℝ) - ((tailHi (rLo5 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 53) - tailLo (rHi5 (53 + 1))
        ≤ (((cellHiZ5 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 53)
          ≤ (((tailHiFix (table5RLo.getD 53 0).1
              (table5RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (53 + 1) 0).1
            (table5RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 53) : ℚ) : ℝ) - ((tailLo (rHi5 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_54 :
    max 0 ((((table5CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 54 0 = cellLoZ5 54 := rfl
  have hCH : table5CellHi.getD 54 0 = cellHiZ5 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 54) (rAHi := rHi5 54)
    (rBLo := rLo5 (54 + 1)) (rBHi := rHi5 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 54) - tailHi (rLo5 (54 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 54 0).1 (table5RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (54 + 1))
          ≤ (((tailHiFix (table5RLo.getD (54 + 1) 0).1
              (table5RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 54) : ℚ) : ℝ) - ((tailHi (rLo5 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 54) - tailLo (rHi5 (54 + 1))
        ≤ (((cellHiZ5 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 54)
          ≤ (((tailHiFix (table5RLo.getD 54 0).1
              (table5RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (54 + 1) 0).1
            (table5RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 54) : ℚ) : ℝ) - ((tailLo (rHi5 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_55 :
    max 0 ((((table5CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 55 0 = cellLoZ5 55 := rfl
  have hCH : table5CellHi.getD 55 0 = cellHiZ5 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 55) (rAHi := rHi5 55)
    (rBLo := rLo5 (55 + 1)) (rBHi := rHi5 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 55) - tailHi (rLo5 (55 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 55 0).1 (table5RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (55 + 1))
          ≤ (((tailHiFix (table5RLo.getD (55 + 1) 0).1
              (table5RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 55) : ℚ) : ℝ) - ((tailHi (rLo5 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 55) - tailLo (rHi5 (55 + 1))
        ≤ (((cellHiZ5 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 55)
          ≤ (((tailHiFix (table5RLo.getD 55 0).1
              (table5RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (55 + 1) 0).1
            (table5RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 55) : ℚ) : ℝ) - ((tailLo (rHi5 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_56 :
    max 0 ((((table5CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 56 0 = cellLoZ5 56 := rfl
  have hCH : table5CellHi.getD 56 0 = cellHiZ5 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 56) (rAHi := rHi5 56)
    (rBLo := rLo5 (56 + 1)) (rBHi := rHi5 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 56) - tailHi (rLo5 (56 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 56 0).1 (table5RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (56 + 1))
          ≤ (((tailHiFix (table5RLo.getD (56 + 1) 0).1
              (table5RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 56) : ℚ) : ℝ) - ((tailHi (rLo5 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 56) - tailLo (rHi5 (56 + 1))
        ≤ (((cellHiZ5 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 56)
          ≤ (((tailHiFix (table5RLo.getD 56 0).1
              (table5RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (56 + 1) 0).1
            (table5RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 56) : ℚ) : ℝ) - ((tailLo (rHi5 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_57 :
    max 0 ((((table5CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 57 0 = cellLoZ5 57 := rfl
  have hCH : table5CellHi.getD 57 0 = cellHiZ5 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 57) (rAHi := rHi5 57)
    (rBLo := rLo5 (57 + 1)) (rBHi := rHi5 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 57) - tailHi (rLo5 (57 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 57 0).1 (table5RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (57 + 1))
          ≤ (((tailHiFix (table5RLo.getD (57 + 1) 0).1
              (table5RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 57) : ℚ) : ℝ) - ((tailHi (rLo5 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 57) - tailLo (rHi5 (57 + 1))
        ≤ (((cellHiZ5 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 57)
          ≤ (((tailHiFix (table5RLo.getD 57 0).1
              (table5RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (57 + 1) 0).1
            (table5RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 57) : ℚ) : ℝ) - ((tailLo (rHi5 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_58 :
    max 0 ((((table5CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 58 0 = cellLoZ5 58 := rfl
  have hCH : table5CellHi.getD 58 0 = cellHiZ5 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 58) (rAHi := rHi5 58)
    (rBLo := rLo5 (58 + 1)) (rBHi := rHi5 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 58) - tailHi (rLo5 (58 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 58 0).1 (table5RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (58 + 1))
          ≤ (((tailHiFix (table5RLo.getD (58 + 1) 0).1
              (table5RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 58) : ℚ) : ℝ) - ((tailHi (rLo5 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 58) - tailLo (rHi5 (58 + 1))
        ≤ (((cellHiZ5 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 58)
          ≤ (((tailHiFix (table5RLo.getD 58 0).1
              (table5RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (58 + 1) 0).1
            (table5RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 58) : ℚ) : ℝ) - ((tailLo (rHi5 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_59 :
    max 0 ((((table5CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 59 0 = cellLoZ5 59 := rfl
  have hCH : table5CellHi.getD 59 0 = cellHiZ5 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 59) (rAHi := rHi5 59)
    (rBLo := rLo5 (59 + 1)) (rBHi := rHi5 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 59) - tailHi (rLo5 (59 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 59 0).1 (table5RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (59 + 1))
          ≤ (((tailHiFix (table5RLo.getD (59 + 1) 0).1
              (table5RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 59) : ℚ) : ℝ) - ((tailHi (rLo5 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 59) - tailLo (rHi5 (59 + 1))
        ≤ (((cellHiZ5 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 59)
          ≤ (((tailHiFix (table5RLo.getD 59 0).1
              (table5RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (59 + 1) 0).1
            (table5RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 59) : ℚ) : ℝ) - ((tailLo (rHi5 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_60 :
    max 0 ((((table5CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 60 0 = cellLoZ5 60 := rfl
  have hCH : table5CellHi.getD 60 0 = cellHiZ5 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 60) (rAHi := rHi5 60)
    (rBLo := rLo5 (60 + 1)) (rBHi := rHi5 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 60) - tailHi (rLo5 (60 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 60 0).1 (table5RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (60 + 1))
          ≤ (((tailHiFix (table5RLo.getD (60 + 1) 0).1
              (table5RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 60) : ℚ) : ℝ) - ((tailHi (rLo5 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 60) - tailLo (rHi5 (60 + 1))
        ≤ (((cellHiZ5 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 60)
          ≤ (((tailHiFix (table5RLo.getD 60 0).1
              (table5RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (60 + 1) 0).1
            (table5RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 60) : ℚ) : ℝ) - ((tailLo (rHi5 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_61 :
    max 0 ((((table5CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 61 0 = cellLoZ5 61 := rfl
  have hCH : table5CellHi.getD 61 0 = cellHiZ5 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 61) (rAHi := rHi5 61)
    (rBLo := rLo5 (61 + 1)) (rBHi := rHi5 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 61) - tailHi (rLo5 (61 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 61 0).1 (table5RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (61 + 1))
          ≤ (((tailHiFix (table5RLo.getD (61 + 1) 0).1
              (table5RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 61) : ℚ) : ℝ) - ((tailHi (rLo5 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 61) - tailLo (rHi5 (61 + 1))
        ≤ (((cellHiZ5 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 61)
          ≤ (((tailHiFix (table5RLo.getD 61 0).1
              (table5RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (61 + 1) 0).1
            (table5RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 61) : ℚ) : ℝ) - ((tailLo (rHi5 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_62 :
    max 0 ((((table5CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 62 0 = cellLoZ5 62 := rfl
  have hCH : table5CellHi.getD 62 0 = cellHiZ5 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 62) (rAHi := rHi5 62)
    (rBLo := rLo5 (62 + 1)) (rBHi := rHi5 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 62) - tailHi (rLo5 (62 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 62 0).1 (table5RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (62 + 1))
          ≤ (((tailHiFix (table5RLo.getD (62 + 1) 0).1
              (table5RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 62) : ℚ) : ℝ) - ((tailHi (rLo5 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 62) - tailLo (rHi5 (62 + 1))
        ≤ (((cellHiZ5 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 62)
          ≤ (((tailHiFix (table5RLo.getD 62 0).1
              (table5RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (62 + 1) 0).1
            (table5RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 62) : ℚ) : ℝ) - ((tailLo (rHi5 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 5, cell `k`**: the mass of `{z | θ5 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table5CellLo[k]` / `table5CellHi[k]`. -/
theorem d2_cdf_cell5_63 :
    max 0 ((((table5CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta5 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table5CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table5CellLo.getD 63 0 = cellLoZ5 63 := rfl
  have hCH : table5CellHi.getD 63 0 = cellHiZ5 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
        (by norm_num) (by norm_num) d2_theta5_pos]
  have hALo : ((rLo5 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  have hBLo : ((rLo5 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (115/838 : ℝ)) (by norm_num) d2_theta5_pos
      d2_theta5_le ?_ ?_
    · norm_num [rLo5, table5RLo, List.getD]
    · unfold rLo5
      norm_num [table5RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)
      ≤ ((rHi5 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta5) (w := (223/1625 : ℝ)) (by norm_num) (by norm_num)
      d2_theta5_ge ?_ ?_
    · norm_num [rHi5, table5RHi, List.getD]
    · unfold rHi5
      norm_num [table5RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta5)
    (by norm_num) (by norm_num) d2_theta5_pos
    (rALo := rLo5 63) (rAHi := rHi5 63)
    (rBLo := rLo5 (63 + 1)) (rBHi := rHi5 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo5, table5RLo, List.getD])
    (by norm_num [rLo5, table5RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ5 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi5 63) - tailHi (rLo5 (63 + 1)) := by
      have h1 : (((tailLoFix (table5RHi.getD 63 0).1 (table5RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi5 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo5 (63 + 1))
          ≤ (((tailHiFix (table5RLo.getD (63 + 1) 0).1
              (table5RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ5 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi5 63) : ℚ) : ℝ) - ((tailHi (rLo5 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta5)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta5_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo5 63) - tailLo (rHi5 (63 + 1))
        ≤ (((cellHiZ5 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo5 63)
          ≤ (((tailHiFix (table5RLo.getD 63 0).1
              (table5RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table5RHi.getD (63 + 1) 0).1
            (table5RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi5 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ5]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo5 63) : ℚ) : ℝ) - ((tailLo (rHi5 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ5 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table5_cellHi_sum_eq :
    table5CellHi.sum = 10000335436231731608179085121291276629895 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table5_cellLo_sum_eq :
    table5CellLo.sum = 9999664563768268391820910878708723370104 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table5_cellLo_clamped_sum_eq :
    (table5CellLo.map (fun x => max 0 x)).sum = 9999664563772703965859906617025676188901 := by decide

end SteinGate
