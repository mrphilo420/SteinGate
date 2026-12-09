/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-1 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 1 are bracketed by `D2CDFTable1`.

## Roadmap

- ✔ `d2_theta1_ge`, `d2_theta1_le`, `d2_theta1_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell1_0 … d2_cdf_cell1_63` — the 64 cell bounds.
- ✔ `table1_cellHi_sum_eq`, `table1_cellLo_sum_eq`,
  `table1_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable1

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 1 -/

/-- `97/5595 ≤ d2_theta1`. -/
theorem d2_theta1_ge : (97/5595 : ℝ) ≤ d2_theta1 := by
  have hb := d2_eigenvalues₀_bracket (1 : Fin 12)
  change (d2_bracketLo (1 : Fin 12) : ℝ) ≤ d2_theta1 ∧
    d2_theta1 ≤ (d2_bracketHi (1 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta1 ≤ 25/1442`. -/
theorem d2_theta1_le : d2_theta1 ≤ (25/1442 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (1 : Fin 12)
  change (d2_bracketLo (1 : Fin 12) : ℝ) ≤ d2_theta1 ∧
    d2_theta1 ≤ (d2_bracketHi (1 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta1 > 0`. -/
theorem d2_theta1_pos : 0 < d2_theta1 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 97/5595) d2_theta1_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo1 k = p/q` for the lower boundary bracket `(p, q) = table1RLo[k]`. -/
def rLo1 (k : ℕ) : ℚ :=
  ((table1RLo.getD k 0).1 : ℚ) / ((table1RLo.getD k 0).2 : ℚ)

/-- `rHi1 k = p/q` for the upper boundary bracket `(p, q) = table1RHi[k]`. -/
def rHi1 (k : ℕ) : ℚ :=
  ((table1RHi.getD k 0).1 : ℚ) / ((table1RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ1 (k : ℕ) : ℤ :=
  (tailLoFix (table1RHi.getD k 0).1 (table1RHi.getD k 0).2).lo
    - (tailHiFix (table1RLo.getD (k+1) 0).1 (table1RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ1 (k : ℕ) : ℤ :=
  (tailHiFix (table1RLo.getD k 0).1 (table1RLo.getD k 0).2).hi
    - (tailLoFix (table1RHi.getD (k+1) 0).1 (table1RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_0 :
    max 0 ((((table1CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 0 0 = cellLoZ1 0 := rfl
  have hCH : table1CellHi.getD 0 0 = cellHiZ1 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 0) (rAHi := rHi1 0)
    (rBLo := rLo1 (0 + 1)) (rBHi := rHi1 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 0) - tailHi (rLo1 (0 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 0 0).1 (table1RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (0 + 1))
          ≤ (((tailHiFix (table1RLo.getD (0 + 1) 0).1
              (table1RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 0) : ℚ) : ℝ) - ((tailHi (rLo1 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 0) - tailLo (rHi1 (0 + 1))
        ≤ (((cellHiZ1 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 0)
          ≤ (((tailHiFix (table1RLo.getD 0 0).1
              (table1RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (0 + 1) 0).1
            (table1RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 0) : ℚ) : ℝ) - ((tailLo (rHi1 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_1 :
    max 0 ((((table1CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 1 0 = cellLoZ1 1 := rfl
  have hCH : table1CellHi.getD 1 0 = cellHiZ1 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 1) (rAHi := rHi1 1)
    (rBLo := rLo1 (1 + 1)) (rBHi := rHi1 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 1) - tailHi (rLo1 (1 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 1 0).1 (table1RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (1 + 1))
          ≤ (((tailHiFix (table1RLo.getD (1 + 1) 0).1
              (table1RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 1) : ℚ) : ℝ) - ((tailHi (rLo1 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 1) - tailLo (rHi1 (1 + 1))
        ≤ (((cellHiZ1 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 1)
          ≤ (((tailHiFix (table1RLo.getD 1 0).1
              (table1RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (1 + 1) 0).1
            (table1RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 1) : ℚ) : ℝ) - ((tailLo (rHi1 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_2 :
    max 0 ((((table1CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 2 0 = cellLoZ1 2 := rfl
  have hCH : table1CellHi.getD 2 0 = cellHiZ1 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 2) (rAHi := rHi1 2)
    (rBLo := rLo1 (2 + 1)) (rBHi := rHi1 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 2) - tailHi (rLo1 (2 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 2 0).1 (table1RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (2 + 1))
          ≤ (((tailHiFix (table1RLo.getD (2 + 1) 0).1
              (table1RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 2) : ℚ) : ℝ) - ((tailHi (rLo1 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 2) - tailLo (rHi1 (2 + 1))
        ≤ (((cellHiZ1 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 2)
          ≤ (((tailHiFix (table1RLo.getD 2 0).1
              (table1RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (2 + 1) 0).1
            (table1RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 2) : ℚ) : ℝ) - ((tailLo (rHi1 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_3 :
    max 0 ((((table1CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 3 0 = cellLoZ1 3 := rfl
  have hCH : table1CellHi.getD 3 0 = cellHiZ1 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 3) (rAHi := rHi1 3)
    (rBLo := rLo1 (3 + 1)) (rBHi := rHi1 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 3) - tailHi (rLo1 (3 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 3 0).1 (table1RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (3 + 1))
          ≤ (((tailHiFix (table1RLo.getD (3 + 1) 0).1
              (table1RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 3) : ℚ) : ℝ) - ((tailHi (rLo1 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 3) - tailLo (rHi1 (3 + 1))
        ≤ (((cellHiZ1 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 3)
          ≤ (((tailHiFix (table1RLo.getD 3 0).1
              (table1RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (3 + 1) 0).1
            (table1RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 3) : ℚ) : ℝ) - ((tailLo (rHi1 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_4 :
    max 0 ((((table1CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 4 0 = cellLoZ1 4 := rfl
  have hCH : table1CellHi.getD 4 0 = cellHiZ1 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 4) (rAHi := rHi1 4)
    (rBLo := rLo1 (4 + 1)) (rBHi := rHi1 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 4) - tailHi (rLo1 (4 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 4 0).1 (table1RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (4 + 1))
          ≤ (((tailHiFix (table1RLo.getD (4 + 1) 0).1
              (table1RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 4) : ℚ) : ℝ) - ((tailHi (rLo1 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 4) - tailLo (rHi1 (4 + 1))
        ≤ (((cellHiZ1 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 4)
          ≤ (((tailHiFix (table1RLo.getD 4 0).1
              (table1RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (4 + 1) 0).1
            (table1RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 4) : ℚ) : ℝ) - ((tailLo (rHi1 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_5 :
    max 0 ((((table1CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 5 0 = cellLoZ1 5 := rfl
  have hCH : table1CellHi.getD 5 0 = cellHiZ1 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 5) (rAHi := rHi1 5)
    (rBLo := rLo1 (5 + 1)) (rBHi := rHi1 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 5) - tailHi (rLo1 (5 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 5 0).1 (table1RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (5 + 1))
          ≤ (((tailHiFix (table1RLo.getD (5 + 1) 0).1
              (table1RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 5) : ℚ) : ℝ) - ((tailHi (rLo1 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 5) - tailLo (rHi1 (5 + 1))
        ≤ (((cellHiZ1 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 5)
          ≤ (((tailHiFix (table1RLo.getD 5 0).1
              (table1RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (5 + 1) 0).1
            (table1RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 5) : ℚ) : ℝ) - ((tailLo (rHi1 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_6 :
    max 0 ((((table1CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 6 0 = cellLoZ1 6 := rfl
  have hCH : table1CellHi.getD 6 0 = cellHiZ1 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 6) (rAHi := rHi1 6)
    (rBLo := rLo1 (6 + 1)) (rBHi := rHi1 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 6) - tailHi (rLo1 (6 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 6 0).1 (table1RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (6 + 1))
          ≤ (((tailHiFix (table1RLo.getD (6 + 1) 0).1
              (table1RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 6) : ℚ) : ℝ) - ((tailHi (rLo1 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 6) - tailLo (rHi1 (6 + 1))
        ≤ (((cellHiZ1 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 6)
          ≤ (((tailHiFix (table1RLo.getD 6 0).1
              (table1RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (6 + 1) 0).1
            (table1RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 6) : ℚ) : ℝ) - ((tailLo (rHi1 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_7 :
    max 0 ((((table1CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 7 0 = cellLoZ1 7 := rfl
  have hCH : table1CellHi.getD 7 0 = cellHiZ1 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 7) (rAHi := rHi1 7)
    (rBLo := rLo1 (7 + 1)) (rBHi := rHi1 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 7) - tailHi (rLo1 (7 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 7 0).1 (table1RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (7 + 1))
          ≤ (((tailHiFix (table1RLo.getD (7 + 1) 0).1
              (table1RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 7) : ℚ) : ℝ) - ((tailHi (rLo1 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 7) - tailLo (rHi1 (7 + 1))
        ≤ (((cellHiZ1 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 7)
          ≤ (((tailHiFix (table1RLo.getD 7 0).1
              (table1RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (7 + 1) 0).1
            (table1RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 7) : ℚ) : ℝ) - ((tailLo (rHi1 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_8 :
    max 0 ((((table1CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 8 0 = cellLoZ1 8 := rfl
  have hCH : table1CellHi.getD 8 0 = cellHiZ1 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 8) (rAHi := rHi1 8)
    (rBLo := rLo1 (8 + 1)) (rBHi := rHi1 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 8) - tailHi (rLo1 (8 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 8 0).1 (table1RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (8 + 1))
          ≤ (((tailHiFix (table1RLo.getD (8 + 1) 0).1
              (table1RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 8) : ℚ) : ℝ) - ((tailHi (rLo1 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 8) - tailLo (rHi1 (8 + 1))
        ≤ (((cellHiZ1 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 8)
          ≤ (((tailHiFix (table1RLo.getD 8 0).1
              (table1RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (8 + 1) 0).1
            (table1RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 8) : ℚ) : ℝ) - ((tailLo (rHi1 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_9 :
    max 0 ((((table1CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 9 0 = cellLoZ1 9 := rfl
  have hCH : table1CellHi.getD 9 0 = cellHiZ1 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 9) (rAHi := rHi1 9)
    (rBLo := rLo1 (9 + 1)) (rBHi := rHi1 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 9) - tailHi (rLo1 (9 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 9 0).1 (table1RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (9 + 1))
          ≤ (((tailHiFix (table1RLo.getD (9 + 1) 0).1
              (table1RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 9) : ℚ) : ℝ) - ((tailHi (rLo1 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 9) - tailLo (rHi1 (9 + 1))
        ≤ (((cellHiZ1 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 9)
          ≤ (((tailHiFix (table1RLo.getD 9 0).1
              (table1RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (9 + 1) 0).1
            (table1RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 9) : ℚ) : ℝ) - ((tailLo (rHi1 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_10 :
    max 0 ((((table1CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 10 0 = cellLoZ1 10 := rfl
  have hCH : table1CellHi.getD 10 0 = cellHiZ1 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 10) (rAHi := rHi1 10)
    (rBLo := rLo1 (10 + 1)) (rBHi := rHi1 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 10) - tailHi (rLo1 (10 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 10 0).1 (table1RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (10 + 1))
          ≤ (((tailHiFix (table1RLo.getD (10 + 1) 0).1
              (table1RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 10) : ℚ) : ℝ) - ((tailHi (rLo1 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 10) - tailLo (rHi1 (10 + 1))
        ≤ (((cellHiZ1 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 10)
          ≤ (((tailHiFix (table1RLo.getD 10 0).1
              (table1RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (10 + 1) 0).1
            (table1RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 10) : ℚ) : ℝ) - ((tailLo (rHi1 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_11 :
    max 0 ((((table1CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 11 0 = cellLoZ1 11 := rfl
  have hCH : table1CellHi.getD 11 0 = cellHiZ1 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 11) (rAHi := rHi1 11)
    (rBLo := rLo1 (11 + 1)) (rBHi := rHi1 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 11) - tailHi (rLo1 (11 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 11 0).1 (table1RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (11 + 1))
          ≤ (((tailHiFix (table1RLo.getD (11 + 1) 0).1
              (table1RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 11) : ℚ) : ℝ) - ((tailHi (rLo1 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 11) - tailLo (rHi1 (11 + 1))
        ≤ (((cellHiZ1 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 11)
          ≤ (((tailHiFix (table1RLo.getD 11 0).1
              (table1RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (11 + 1) 0).1
            (table1RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 11) : ℚ) : ℝ) - ((tailLo (rHi1 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_12 :
    max 0 ((((table1CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 12 0 = cellLoZ1 12 := rfl
  have hCH : table1CellHi.getD 12 0 = cellHiZ1 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 12) (rAHi := rHi1 12)
    (rBLo := rLo1 (12 + 1)) (rBHi := rHi1 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 12) - tailHi (rLo1 (12 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 12 0).1 (table1RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (12 + 1))
          ≤ (((tailHiFix (table1RLo.getD (12 + 1) 0).1
              (table1RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 12) : ℚ) : ℝ) - ((tailHi (rLo1 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 12) - tailLo (rHi1 (12 + 1))
        ≤ (((cellHiZ1 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 12)
          ≤ (((tailHiFix (table1RLo.getD 12 0).1
              (table1RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (12 + 1) 0).1
            (table1RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 12) : ℚ) : ℝ) - ((tailLo (rHi1 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_13 :
    max 0 ((((table1CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 13 0 = cellLoZ1 13 := rfl
  have hCH : table1CellHi.getD 13 0 = cellHiZ1 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 13) (rAHi := rHi1 13)
    (rBLo := rLo1 (13 + 1)) (rBHi := rHi1 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 13) - tailHi (rLo1 (13 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 13 0).1 (table1RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (13 + 1))
          ≤ (((tailHiFix (table1RLo.getD (13 + 1) 0).1
              (table1RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 13) : ℚ) : ℝ) - ((tailHi (rLo1 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 13) - tailLo (rHi1 (13 + 1))
        ≤ (((cellHiZ1 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 13)
          ≤ (((tailHiFix (table1RLo.getD 13 0).1
              (table1RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (13 + 1) 0).1
            (table1RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 13) : ℚ) : ℝ) - ((tailLo (rHi1 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_14 :
    max 0 ((((table1CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 14 0 = cellLoZ1 14 := rfl
  have hCH : table1CellHi.getD 14 0 = cellHiZ1 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 14) (rAHi := rHi1 14)
    (rBLo := rLo1 (14 + 1)) (rBHi := rHi1 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 14) - tailHi (rLo1 (14 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 14 0).1 (table1RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (14 + 1))
          ≤ (((tailHiFix (table1RLo.getD (14 + 1) 0).1
              (table1RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 14) : ℚ) : ℝ) - ((tailHi (rLo1 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 14) - tailLo (rHi1 (14 + 1))
        ≤ (((cellHiZ1 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 14)
          ≤ (((tailHiFix (table1RLo.getD 14 0).1
              (table1RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (14 + 1) 0).1
            (table1RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 14) : ℚ) : ℝ) - ((tailLo (rHi1 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_15 :
    max 0 ((((table1CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 15 0 = cellLoZ1 15 := rfl
  have hCH : table1CellHi.getD 15 0 = cellHiZ1 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 15) (rAHi := rHi1 15)
    (rBLo := rLo1 (15 + 1)) (rBHi := rHi1 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 15) - tailHi (rLo1 (15 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 15 0).1 (table1RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (15 + 1))
          ≤ (((tailHiFix (table1RLo.getD (15 + 1) 0).1
              (table1RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 15) : ℚ) : ℝ) - ((tailHi (rLo1 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 15) - tailLo (rHi1 (15 + 1))
        ≤ (((cellHiZ1 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 15)
          ≤ (((tailHiFix (table1RLo.getD 15 0).1
              (table1RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (15 + 1) 0).1
            (table1RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 15) : ℚ) : ℝ) - ((tailLo (rHi1 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_16 :
    max 0 ((((table1CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 16 0 = cellLoZ1 16 := rfl
  have hCH : table1CellHi.getD 16 0 = cellHiZ1 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 16) (rAHi := rHi1 16)
    (rBLo := rLo1 (16 + 1)) (rBHi := rHi1 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 16) - tailHi (rLo1 (16 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 16 0).1 (table1RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (16 + 1))
          ≤ (((tailHiFix (table1RLo.getD (16 + 1) 0).1
              (table1RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 16) : ℚ) : ℝ) - ((tailHi (rLo1 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 16) - tailLo (rHi1 (16 + 1))
        ≤ (((cellHiZ1 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 16)
          ≤ (((tailHiFix (table1RLo.getD 16 0).1
              (table1RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (16 + 1) 0).1
            (table1RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 16) : ℚ) : ℝ) - ((tailLo (rHi1 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_17 :
    max 0 ((((table1CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 17 0 = cellLoZ1 17 := rfl
  have hCH : table1CellHi.getD 17 0 = cellHiZ1 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 17) (rAHi := rHi1 17)
    (rBLo := rLo1 (17 + 1)) (rBHi := rHi1 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 17) - tailHi (rLo1 (17 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 17 0).1 (table1RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (17 + 1))
          ≤ (((tailHiFix (table1RLo.getD (17 + 1) 0).1
              (table1RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 17) : ℚ) : ℝ) - ((tailHi (rLo1 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 17) - tailLo (rHi1 (17 + 1))
        ≤ (((cellHiZ1 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 17)
          ≤ (((tailHiFix (table1RLo.getD 17 0).1
              (table1RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (17 + 1) 0).1
            (table1RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 17) : ℚ) : ℝ) - ((tailLo (rHi1 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_18 :
    max 0 ((((table1CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 18 0 = cellLoZ1 18 := rfl
  have hCH : table1CellHi.getD 18 0 = cellHiZ1 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 18) (rAHi := rHi1 18)
    (rBLo := rLo1 (18 + 1)) (rBHi := rHi1 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 18) - tailHi (rLo1 (18 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 18 0).1 (table1RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (18 + 1))
          ≤ (((tailHiFix (table1RLo.getD (18 + 1) 0).1
              (table1RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 18) : ℚ) : ℝ) - ((tailHi (rLo1 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 18) - tailLo (rHi1 (18 + 1))
        ≤ (((cellHiZ1 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 18)
          ≤ (((tailHiFix (table1RLo.getD 18 0).1
              (table1RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (18 + 1) 0).1
            (table1RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 18) : ℚ) : ℝ) - ((tailLo (rHi1 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_19 :
    max 0 ((((table1CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 19 0 = cellLoZ1 19 := rfl
  have hCH : table1CellHi.getD 19 0 = cellHiZ1 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 19) (rAHi := rHi1 19)
    (rBLo := rLo1 (19 + 1)) (rBHi := rHi1 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 19) - tailHi (rLo1 (19 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 19 0).1 (table1RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (19 + 1))
          ≤ (((tailHiFix (table1RLo.getD (19 + 1) 0).1
              (table1RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 19) : ℚ) : ℝ) - ((tailHi (rLo1 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 19) - tailLo (rHi1 (19 + 1))
        ≤ (((cellHiZ1 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 19)
          ≤ (((tailHiFix (table1RLo.getD 19 0).1
              (table1RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (19 + 1) 0).1
            (table1RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 19) : ℚ) : ℝ) - ((tailLo (rHi1 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_20 :
    max 0 ((((table1CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 20 0 = cellLoZ1 20 := rfl
  have hCH : table1CellHi.getD 20 0 = cellHiZ1 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 20) (rAHi := rHi1 20)
    (rBLo := rLo1 (20 + 1)) (rBHi := rHi1 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 20) - tailHi (rLo1 (20 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 20 0).1 (table1RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (20 + 1))
          ≤ (((tailHiFix (table1RLo.getD (20 + 1) 0).1
              (table1RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 20) : ℚ) : ℝ) - ((tailHi (rLo1 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 20) - tailLo (rHi1 (20 + 1))
        ≤ (((cellHiZ1 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 20)
          ≤ (((tailHiFix (table1RLo.getD 20 0).1
              (table1RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (20 + 1) 0).1
            (table1RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 20) : ℚ) : ℝ) - ((tailLo (rHi1 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_21 :
    max 0 ((((table1CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 21 0 = cellLoZ1 21 := rfl
  have hCH : table1CellHi.getD 21 0 = cellHiZ1 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 21) (rAHi := rHi1 21)
    (rBLo := rLo1 (21 + 1)) (rBHi := rHi1 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 21) - tailHi (rLo1 (21 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 21 0).1 (table1RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (21 + 1))
          ≤ (((tailHiFix (table1RLo.getD (21 + 1) 0).1
              (table1RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 21) : ℚ) : ℝ) - ((tailHi (rLo1 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 21) - tailLo (rHi1 (21 + 1))
        ≤ (((cellHiZ1 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 21)
          ≤ (((tailHiFix (table1RLo.getD 21 0).1
              (table1RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (21 + 1) 0).1
            (table1RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 21) : ℚ) : ℝ) - ((tailLo (rHi1 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_22 :
    max 0 ((((table1CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 22 0 = cellLoZ1 22 := rfl
  have hCH : table1CellHi.getD 22 0 = cellHiZ1 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 22) (rAHi := rHi1 22)
    (rBLo := rLo1 (22 + 1)) (rBHi := rHi1 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 22) - tailHi (rLo1 (22 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 22 0).1 (table1RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (22 + 1))
          ≤ (((tailHiFix (table1RLo.getD (22 + 1) 0).1
              (table1RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 22) : ℚ) : ℝ) - ((tailHi (rLo1 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 22) - tailLo (rHi1 (22 + 1))
        ≤ (((cellHiZ1 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 22)
          ≤ (((tailHiFix (table1RLo.getD 22 0).1
              (table1RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (22 + 1) 0).1
            (table1RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 22) : ℚ) : ℝ) - ((tailLo (rHi1 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_23 :
    max 0 ((((table1CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 23 0 = cellLoZ1 23 := rfl
  have hCH : table1CellHi.getD 23 0 = cellHiZ1 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 23) (rAHi := rHi1 23)
    (rBLo := rLo1 (23 + 1)) (rBHi := rHi1 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 23) - tailHi (rLo1 (23 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 23 0).1 (table1RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (23 + 1))
          ≤ (((tailHiFix (table1RLo.getD (23 + 1) 0).1
              (table1RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 23) : ℚ) : ℝ) - ((tailHi (rLo1 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 23) - tailLo (rHi1 (23 + 1))
        ≤ (((cellHiZ1 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 23)
          ≤ (((tailHiFix (table1RLo.getD 23 0).1
              (table1RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (23 + 1) 0).1
            (table1RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 23) : ℚ) : ℝ) - ((tailLo (rHi1 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_24 :
    max 0 ((((table1CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 24 0 = cellLoZ1 24 := rfl
  have hCH : table1CellHi.getD 24 0 = cellHiZ1 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 24) (rAHi := rHi1 24)
    (rBLo := rLo1 (24 + 1)) (rBHi := rHi1 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 24) - tailHi (rLo1 (24 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 24 0).1 (table1RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (24 + 1))
          ≤ (((tailHiFix (table1RLo.getD (24 + 1) 0).1
              (table1RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 24) : ℚ) : ℝ) - ((tailHi (rLo1 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 24) - tailLo (rHi1 (24 + 1))
        ≤ (((cellHiZ1 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 24)
          ≤ (((tailHiFix (table1RLo.getD 24 0).1
              (table1RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (24 + 1) 0).1
            (table1RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 24) : ℚ) : ℝ) - ((tailLo (rHi1 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_25 :
    max 0 ((((table1CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 25 0 = cellLoZ1 25 := rfl
  have hCH : table1CellHi.getD 25 0 = cellHiZ1 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 25) (rAHi := rHi1 25)
    (rBLo := rLo1 (25 + 1)) (rBHi := rHi1 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 25) - tailHi (rLo1 (25 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 25 0).1 (table1RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (25 + 1))
          ≤ (((tailHiFix (table1RLo.getD (25 + 1) 0).1
              (table1RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 25) : ℚ) : ℝ) - ((tailHi (rLo1 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 25) - tailLo (rHi1 (25 + 1))
        ≤ (((cellHiZ1 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 25)
          ≤ (((tailHiFix (table1RLo.getD 25 0).1
              (table1RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (25 + 1) 0).1
            (table1RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 25) : ℚ) : ℝ) - ((tailLo (rHi1 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_26 :
    max 0 ((((table1CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 26 0 = cellLoZ1 26 := rfl
  have hCH : table1CellHi.getD 26 0 = cellHiZ1 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 26) (rAHi := rHi1 26)
    (rBLo := rLo1 (26 + 1)) (rBHi := rHi1 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 26) - tailHi (rLo1 (26 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 26 0).1 (table1RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (26 + 1))
          ≤ (((tailHiFix (table1RLo.getD (26 + 1) 0).1
              (table1RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 26) : ℚ) : ℝ) - ((tailHi (rLo1 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 26) - tailLo (rHi1 (26 + 1))
        ≤ (((cellHiZ1 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 26)
          ≤ (((tailHiFix (table1RLo.getD 26 0).1
              (table1RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (26 + 1) 0).1
            (table1RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 26) : ℚ) : ℝ) - ((tailLo (rHi1 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_27 :
    max 0 ((((table1CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 27 0 = cellLoZ1 27 := rfl
  have hCH : table1CellHi.getD 27 0 = cellHiZ1 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 27) (rAHi := rHi1 27)
    (rBLo := rLo1 (27 + 1)) (rBHi := rHi1 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 27) - tailHi (rLo1 (27 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 27 0).1 (table1RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (27 + 1))
          ≤ (((tailHiFix (table1RLo.getD (27 + 1) 0).1
              (table1RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 27) : ℚ) : ℝ) - ((tailHi (rLo1 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 27) - tailLo (rHi1 (27 + 1))
        ≤ (((cellHiZ1 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 27)
          ≤ (((tailHiFix (table1RLo.getD 27 0).1
              (table1RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (27 + 1) 0).1
            (table1RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 27) : ℚ) : ℝ) - ((tailLo (rHi1 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_28 :
    max 0 ((((table1CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 28 0 = cellLoZ1 28 := rfl
  have hCH : table1CellHi.getD 28 0 = cellHiZ1 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 28) (rAHi := rHi1 28)
    (rBLo := rLo1 (28 + 1)) (rBHi := rHi1 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 28) - tailHi (rLo1 (28 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 28 0).1 (table1RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (28 + 1))
          ≤ (((tailHiFix (table1RLo.getD (28 + 1) 0).1
              (table1RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 28) : ℚ) : ℝ) - ((tailHi (rLo1 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 28) - tailLo (rHi1 (28 + 1))
        ≤ (((cellHiZ1 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 28)
          ≤ (((tailHiFix (table1RLo.getD 28 0).1
              (table1RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (28 + 1) 0).1
            (table1RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 28) : ℚ) : ℝ) - ((tailLo (rHi1 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_29 :
    max 0 ((((table1CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 29 0 = cellLoZ1 29 := rfl
  have hCH : table1CellHi.getD 29 0 = cellHiZ1 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 29) (rAHi := rHi1 29)
    (rBLo := rLo1 (29 + 1)) (rBHi := rHi1 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 29) - tailHi (rLo1 (29 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 29 0).1 (table1RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (29 + 1))
          ≤ (((tailHiFix (table1RLo.getD (29 + 1) 0).1
              (table1RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 29) : ℚ) : ℝ) - ((tailHi (rLo1 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 29) - tailLo (rHi1 (29 + 1))
        ≤ (((cellHiZ1 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 29)
          ≤ (((tailHiFix (table1RLo.getD 29 0).1
              (table1RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (29 + 1) 0).1
            (table1RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 29) : ℚ) : ℝ) - ((tailLo (rHi1 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_30 :
    max 0 ((((table1CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 30 0 = cellLoZ1 30 := rfl
  have hCH : table1CellHi.getD 30 0 = cellHiZ1 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 30) (rAHi := rHi1 30)
    (rBLo := rLo1 (30 + 1)) (rBHi := rHi1 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 30) - tailHi (rLo1 (30 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 30 0).1 (table1RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (30 + 1))
          ≤ (((tailHiFix (table1RLo.getD (30 + 1) 0).1
              (table1RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 30) : ℚ) : ℝ) - ((tailHi (rLo1 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 30) - tailLo (rHi1 (30 + 1))
        ≤ (((cellHiZ1 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 30)
          ≤ (((tailHiFix (table1RLo.getD 30 0).1
              (table1RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (30 + 1) 0).1
            (table1RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 30) : ℚ) : ℝ) - ((tailLo (rHi1 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_31 :
    max 0 ((((table1CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 31 0 = cellLoZ1 31 := rfl
  have hCH : table1CellHi.getD 31 0 = cellHiZ1 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 31) (rAHi := rHi1 31)
    (rBLo := rLo1 (31 + 1)) (rBHi := rHi1 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 31) - tailHi (rLo1 (31 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 31 0).1 (table1RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (31 + 1))
          ≤ (((tailHiFix (table1RLo.getD (31 + 1) 0).1
              (table1RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 31) : ℚ) : ℝ) - ((tailHi (rLo1 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 31) - tailLo (rHi1 (31 + 1))
        ≤ (((cellHiZ1 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 31)
          ≤ (((tailHiFix (table1RLo.getD 31 0).1
              (table1RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (31 + 1) 0).1
            (table1RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 31) : ℚ) : ℝ) - ((tailLo (rHi1 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_32 :
    max 0 ((((table1CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 32 0 = cellLoZ1 32 := rfl
  have hCH : table1CellHi.getD 32 0 = cellHiZ1 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 32) (rAHi := rHi1 32)
    (rBLo := rLo1 (32 + 1)) (rBHi := rHi1 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 32) - tailHi (rLo1 (32 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 32 0).1 (table1RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (32 + 1))
          ≤ (((tailHiFix (table1RLo.getD (32 + 1) 0).1
              (table1RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 32) : ℚ) : ℝ) - ((tailHi (rLo1 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 32) - tailLo (rHi1 (32 + 1))
        ≤ (((cellHiZ1 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 32)
          ≤ (((tailHiFix (table1RLo.getD 32 0).1
              (table1RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (32 + 1) 0).1
            (table1RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 32) : ℚ) : ℝ) - ((tailLo (rHi1 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_33 :
    max 0 ((((table1CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 33 0 = cellLoZ1 33 := rfl
  have hCH : table1CellHi.getD 33 0 = cellHiZ1 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 33) (rAHi := rHi1 33)
    (rBLo := rLo1 (33 + 1)) (rBHi := rHi1 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 33) - tailHi (rLo1 (33 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 33 0).1 (table1RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (33 + 1))
          ≤ (((tailHiFix (table1RLo.getD (33 + 1) 0).1
              (table1RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 33) : ℚ) : ℝ) - ((tailHi (rLo1 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 33) - tailLo (rHi1 (33 + 1))
        ≤ (((cellHiZ1 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 33)
          ≤ (((tailHiFix (table1RLo.getD 33 0).1
              (table1RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (33 + 1) 0).1
            (table1RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 33) : ℚ) : ℝ) - ((tailLo (rHi1 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_34 :
    max 0 ((((table1CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 34 0 = cellLoZ1 34 := rfl
  have hCH : table1CellHi.getD 34 0 = cellHiZ1 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 34) (rAHi := rHi1 34)
    (rBLo := rLo1 (34 + 1)) (rBHi := rHi1 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 34) - tailHi (rLo1 (34 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 34 0).1 (table1RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (34 + 1))
          ≤ (((tailHiFix (table1RLo.getD (34 + 1) 0).1
              (table1RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 34) : ℚ) : ℝ) - ((tailHi (rLo1 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 34) - tailLo (rHi1 (34 + 1))
        ≤ (((cellHiZ1 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 34)
          ≤ (((tailHiFix (table1RLo.getD 34 0).1
              (table1RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (34 + 1) 0).1
            (table1RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 34) : ℚ) : ℝ) - ((tailLo (rHi1 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_35 :
    max 0 ((((table1CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 35 0 = cellLoZ1 35 := rfl
  have hCH : table1CellHi.getD 35 0 = cellHiZ1 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 35) (rAHi := rHi1 35)
    (rBLo := rLo1 (35 + 1)) (rBHi := rHi1 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 35) - tailHi (rLo1 (35 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 35 0).1 (table1RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (35 + 1))
          ≤ (((tailHiFix (table1RLo.getD (35 + 1) 0).1
              (table1RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 35) : ℚ) : ℝ) - ((tailHi (rLo1 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 35) - tailLo (rHi1 (35 + 1))
        ≤ (((cellHiZ1 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 35)
          ≤ (((tailHiFix (table1RLo.getD 35 0).1
              (table1RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (35 + 1) 0).1
            (table1RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 35) : ℚ) : ℝ) - ((tailLo (rHi1 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_36 :
    max 0 ((((table1CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 36 0 = cellLoZ1 36 := rfl
  have hCH : table1CellHi.getD 36 0 = cellHiZ1 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 36) (rAHi := rHi1 36)
    (rBLo := rLo1 (36 + 1)) (rBHi := rHi1 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 36) - tailHi (rLo1 (36 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 36 0).1 (table1RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (36 + 1))
          ≤ (((tailHiFix (table1RLo.getD (36 + 1) 0).1
              (table1RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 36) : ℚ) : ℝ) - ((tailHi (rLo1 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 36) - tailLo (rHi1 (36 + 1))
        ≤ (((cellHiZ1 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 36)
          ≤ (((tailHiFix (table1RLo.getD 36 0).1
              (table1RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (36 + 1) 0).1
            (table1RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 36) : ℚ) : ℝ) - ((tailLo (rHi1 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_37 :
    max 0 ((((table1CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 37 0 = cellLoZ1 37 := rfl
  have hCH : table1CellHi.getD 37 0 = cellHiZ1 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 37) (rAHi := rHi1 37)
    (rBLo := rLo1 (37 + 1)) (rBHi := rHi1 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 37) - tailHi (rLo1 (37 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 37 0).1 (table1RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (37 + 1))
          ≤ (((tailHiFix (table1RLo.getD (37 + 1) 0).1
              (table1RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 37) : ℚ) : ℝ) - ((tailHi (rLo1 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 37) - tailLo (rHi1 (37 + 1))
        ≤ (((cellHiZ1 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 37)
          ≤ (((tailHiFix (table1RLo.getD 37 0).1
              (table1RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (37 + 1) 0).1
            (table1RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 37) : ℚ) : ℝ) - ((tailLo (rHi1 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_38 :
    max 0 ((((table1CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 38 0 = cellLoZ1 38 := rfl
  have hCH : table1CellHi.getD 38 0 = cellHiZ1 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 38) (rAHi := rHi1 38)
    (rBLo := rLo1 (38 + 1)) (rBHi := rHi1 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 38) - tailHi (rLo1 (38 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 38 0).1 (table1RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (38 + 1))
          ≤ (((tailHiFix (table1RLo.getD (38 + 1) 0).1
              (table1RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 38) : ℚ) : ℝ) - ((tailHi (rLo1 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 38) - tailLo (rHi1 (38 + 1))
        ≤ (((cellHiZ1 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 38)
          ≤ (((tailHiFix (table1RLo.getD 38 0).1
              (table1RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (38 + 1) 0).1
            (table1RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 38) : ℚ) : ℝ) - ((tailLo (rHi1 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_39 :
    max 0 ((((table1CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 39 0 = cellLoZ1 39 := rfl
  have hCH : table1CellHi.getD 39 0 = cellHiZ1 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 39) (rAHi := rHi1 39)
    (rBLo := rLo1 (39 + 1)) (rBHi := rHi1 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 39) - tailHi (rLo1 (39 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 39 0).1 (table1RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (39 + 1))
          ≤ (((tailHiFix (table1RLo.getD (39 + 1) 0).1
              (table1RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 39) : ℚ) : ℝ) - ((tailHi (rLo1 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 39) - tailLo (rHi1 (39 + 1))
        ≤ (((cellHiZ1 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 39)
          ≤ (((tailHiFix (table1RLo.getD 39 0).1
              (table1RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (39 + 1) 0).1
            (table1RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 39) : ℚ) : ℝ) - ((tailLo (rHi1 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_40 :
    max 0 ((((table1CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 40 0 = cellLoZ1 40 := rfl
  have hCH : table1CellHi.getD 40 0 = cellHiZ1 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 40) (rAHi := rHi1 40)
    (rBLo := rLo1 (40 + 1)) (rBHi := rHi1 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 40) - tailHi (rLo1 (40 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 40 0).1 (table1RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (40 + 1))
          ≤ (((tailHiFix (table1RLo.getD (40 + 1) 0).1
              (table1RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 40) : ℚ) : ℝ) - ((tailHi (rLo1 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 40) - tailLo (rHi1 (40 + 1))
        ≤ (((cellHiZ1 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 40)
          ≤ (((tailHiFix (table1RLo.getD 40 0).1
              (table1RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (40 + 1) 0).1
            (table1RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 40) : ℚ) : ℝ) - ((tailLo (rHi1 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_41 :
    max 0 ((((table1CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 41 0 = cellLoZ1 41 := rfl
  have hCH : table1CellHi.getD 41 0 = cellHiZ1 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 41) (rAHi := rHi1 41)
    (rBLo := rLo1 (41 + 1)) (rBHi := rHi1 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 41) - tailHi (rLo1 (41 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 41 0).1 (table1RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (41 + 1))
          ≤ (((tailHiFix (table1RLo.getD (41 + 1) 0).1
              (table1RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 41) : ℚ) : ℝ) - ((tailHi (rLo1 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 41) - tailLo (rHi1 (41 + 1))
        ≤ (((cellHiZ1 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 41)
          ≤ (((tailHiFix (table1RLo.getD 41 0).1
              (table1RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (41 + 1) 0).1
            (table1RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 41) : ℚ) : ℝ) - ((tailLo (rHi1 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_42 :
    max 0 ((((table1CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 42 0 = cellLoZ1 42 := rfl
  have hCH : table1CellHi.getD 42 0 = cellHiZ1 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 42) (rAHi := rHi1 42)
    (rBLo := rLo1 (42 + 1)) (rBHi := rHi1 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 42) - tailHi (rLo1 (42 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 42 0).1 (table1RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (42 + 1))
          ≤ (((tailHiFix (table1RLo.getD (42 + 1) 0).1
              (table1RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 42) : ℚ) : ℝ) - ((tailHi (rLo1 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 42) - tailLo (rHi1 (42 + 1))
        ≤ (((cellHiZ1 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 42)
          ≤ (((tailHiFix (table1RLo.getD 42 0).1
              (table1RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (42 + 1) 0).1
            (table1RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 42) : ℚ) : ℝ) - ((tailLo (rHi1 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_43 :
    max 0 ((((table1CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 43 0 = cellLoZ1 43 := rfl
  have hCH : table1CellHi.getD 43 0 = cellHiZ1 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 43) (rAHi := rHi1 43)
    (rBLo := rLo1 (43 + 1)) (rBHi := rHi1 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 43) - tailHi (rLo1 (43 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 43 0).1 (table1RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (43 + 1))
          ≤ (((tailHiFix (table1RLo.getD (43 + 1) 0).1
              (table1RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 43) : ℚ) : ℝ) - ((tailHi (rLo1 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 43) - tailLo (rHi1 (43 + 1))
        ≤ (((cellHiZ1 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 43)
          ≤ (((tailHiFix (table1RLo.getD 43 0).1
              (table1RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (43 + 1) 0).1
            (table1RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 43) : ℚ) : ℝ) - ((tailLo (rHi1 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_44 :
    max 0 ((((table1CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 44 0 = cellLoZ1 44 := rfl
  have hCH : table1CellHi.getD 44 0 = cellHiZ1 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 44) (rAHi := rHi1 44)
    (rBLo := rLo1 (44 + 1)) (rBHi := rHi1 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 44) - tailHi (rLo1 (44 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 44 0).1 (table1RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (44 + 1))
          ≤ (((tailHiFix (table1RLo.getD (44 + 1) 0).1
              (table1RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 44) : ℚ) : ℝ) - ((tailHi (rLo1 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 44) - tailLo (rHi1 (44 + 1))
        ≤ (((cellHiZ1 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 44)
          ≤ (((tailHiFix (table1RLo.getD 44 0).1
              (table1RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (44 + 1) 0).1
            (table1RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 44) : ℚ) : ℝ) - ((tailLo (rHi1 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_45 :
    max 0 ((((table1CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 45 0 = cellLoZ1 45 := rfl
  have hCH : table1CellHi.getD 45 0 = cellHiZ1 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 45) (rAHi := rHi1 45)
    (rBLo := rLo1 (45 + 1)) (rBHi := rHi1 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 45) - tailHi (rLo1 (45 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 45 0).1 (table1RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (45 + 1))
          ≤ (((tailHiFix (table1RLo.getD (45 + 1) 0).1
              (table1RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 45) : ℚ) : ℝ) - ((tailHi (rLo1 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 45) - tailLo (rHi1 (45 + 1))
        ≤ (((cellHiZ1 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 45)
          ≤ (((tailHiFix (table1RLo.getD 45 0).1
              (table1RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (45 + 1) 0).1
            (table1RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 45) : ℚ) : ℝ) - ((tailLo (rHi1 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_46 :
    max 0 ((((table1CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 46 0 = cellLoZ1 46 := rfl
  have hCH : table1CellHi.getD 46 0 = cellHiZ1 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 46) (rAHi := rHi1 46)
    (rBLo := rLo1 (46 + 1)) (rBHi := rHi1 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 46) - tailHi (rLo1 (46 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 46 0).1 (table1RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (46 + 1))
          ≤ (((tailHiFix (table1RLo.getD (46 + 1) 0).1
              (table1RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 46) : ℚ) : ℝ) - ((tailHi (rLo1 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 46) - tailLo (rHi1 (46 + 1))
        ≤ (((cellHiZ1 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 46)
          ≤ (((tailHiFix (table1RLo.getD 46 0).1
              (table1RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (46 + 1) 0).1
            (table1RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 46) : ℚ) : ℝ) - ((tailLo (rHi1 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_47 :
    max 0 ((((table1CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 47 0 = cellLoZ1 47 := rfl
  have hCH : table1CellHi.getD 47 0 = cellHiZ1 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 47) (rAHi := rHi1 47)
    (rBLo := rLo1 (47 + 1)) (rBHi := rHi1 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 47) - tailHi (rLo1 (47 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 47 0).1 (table1RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (47 + 1))
          ≤ (((tailHiFix (table1RLo.getD (47 + 1) 0).1
              (table1RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 47) : ℚ) : ℝ) - ((tailHi (rLo1 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 47) - tailLo (rHi1 (47 + 1))
        ≤ (((cellHiZ1 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 47)
          ≤ (((tailHiFix (table1RLo.getD 47 0).1
              (table1RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (47 + 1) 0).1
            (table1RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 47) : ℚ) : ℝ) - ((tailLo (rHi1 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_48 :
    max 0 ((((table1CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 48 0 = cellLoZ1 48 := rfl
  have hCH : table1CellHi.getD 48 0 = cellHiZ1 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 48) (rAHi := rHi1 48)
    (rBLo := rLo1 (48 + 1)) (rBHi := rHi1 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 48) - tailHi (rLo1 (48 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 48 0).1 (table1RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (48 + 1))
          ≤ (((tailHiFix (table1RLo.getD (48 + 1) 0).1
              (table1RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 48) : ℚ) : ℝ) - ((tailHi (rLo1 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 48) - tailLo (rHi1 (48 + 1))
        ≤ (((cellHiZ1 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 48)
          ≤ (((tailHiFix (table1RLo.getD 48 0).1
              (table1RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (48 + 1) 0).1
            (table1RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 48) : ℚ) : ℝ) - ((tailLo (rHi1 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_49 :
    max 0 ((((table1CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 49 0 = cellLoZ1 49 := rfl
  have hCH : table1CellHi.getD 49 0 = cellHiZ1 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 49) (rAHi := rHi1 49)
    (rBLo := rLo1 (49 + 1)) (rBHi := rHi1 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 49) - tailHi (rLo1 (49 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 49 0).1 (table1RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (49 + 1))
          ≤ (((tailHiFix (table1RLo.getD (49 + 1) 0).1
              (table1RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 49) : ℚ) : ℝ) - ((tailHi (rLo1 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 49) - tailLo (rHi1 (49 + 1))
        ≤ (((cellHiZ1 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 49)
          ≤ (((tailHiFix (table1RLo.getD 49 0).1
              (table1RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (49 + 1) 0).1
            (table1RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 49) : ℚ) : ℝ) - ((tailLo (rHi1 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_50 :
    max 0 ((((table1CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 50 0 = cellLoZ1 50 := rfl
  have hCH : table1CellHi.getD 50 0 = cellHiZ1 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 50) (rAHi := rHi1 50)
    (rBLo := rLo1 (50 + 1)) (rBHi := rHi1 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 50) - tailHi (rLo1 (50 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 50 0).1 (table1RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (50 + 1))
          ≤ (((tailHiFix (table1RLo.getD (50 + 1) 0).1
              (table1RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 50) : ℚ) : ℝ) - ((tailHi (rLo1 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 50) - tailLo (rHi1 (50 + 1))
        ≤ (((cellHiZ1 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 50)
          ≤ (((tailHiFix (table1RLo.getD 50 0).1
              (table1RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (50 + 1) 0).1
            (table1RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 50) : ℚ) : ℝ) - ((tailLo (rHi1 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_51 :
    max 0 ((((table1CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 51 0 = cellLoZ1 51 := rfl
  have hCH : table1CellHi.getD 51 0 = cellHiZ1 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 51) (rAHi := rHi1 51)
    (rBLo := rLo1 (51 + 1)) (rBHi := rHi1 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 51) - tailHi (rLo1 (51 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 51 0).1 (table1RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (51 + 1))
          ≤ (((tailHiFix (table1RLo.getD (51 + 1) 0).1
              (table1RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 51) : ℚ) : ℝ) - ((tailHi (rLo1 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 51) - tailLo (rHi1 (51 + 1))
        ≤ (((cellHiZ1 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 51)
          ≤ (((tailHiFix (table1RLo.getD 51 0).1
              (table1RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (51 + 1) 0).1
            (table1RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 51) : ℚ) : ℝ) - ((tailLo (rHi1 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_52 :
    max 0 ((((table1CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 52 0 = cellLoZ1 52 := rfl
  have hCH : table1CellHi.getD 52 0 = cellHiZ1 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 52) (rAHi := rHi1 52)
    (rBLo := rLo1 (52 + 1)) (rBHi := rHi1 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 52) - tailHi (rLo1 (52 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 52 0).1 (table1RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (52 + 1))
          ≤ (((tailHiFix (table1RLo.getD (52 + 1) 0).1
              (table1RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 52) : ℚ) : ℝ) - ((tailHi (rLo1 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 52) - tailLo (rHi1 (52 + 1))
        ≤ (((cellHiZ1 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 52)
          ≤ (((tailHiFix (table1RLo.getD 52 0).1
              (table1RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (52 + 1) 0).1
            (table1RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 52) : ℚ) : ℝ) - ((tailLo (rHi1 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_53 :
    max 0 ((((table1CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 53 0 = cellLoZ1 53 := rfl
  have hCH : table1CellHi.getD 53 0 = cellHiZ1 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 53) (rAHi := rHi1 53)
    (rBLo := rLo1 (53 + 1)) (rBHi := rHi1 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 53) - tailHi (rLo1 (53 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 53 0).1 (table1RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (53 + 1))
          ≤ (((tailHiFix (table1RLo.getD (53 + 1) 0).1
              (table1RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 53) : ℚ) : ℝ) - ((tailHi (rLo1 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 53) - tailLo (rHi1 (53 + 1))
        ≤ (((cellHiZ1 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 53)
          ≤ (((tailHiFix (table1RLo.getD 53 0).1
              (table1RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (53 + 1) 0).1
            (table1RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 53) : ℚ) : ℝ) - ((tailLo (rHi1 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_54 :
    max 0 ((((table1CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 54 0 = cellLoZ1 54 := rfl
  have hCH : table1CellHi.getD 54 0 = cellHiZ1 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 54) (rAHi := rHi1 54)
    (rBLo := rLo1 (54 + 1)) (rBHi := rHi1 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 54) - tailHi (rLo1 (54 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 54 0).1 (table1RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (54 + 1))
          ≤ (((tailHiFix (table1RLo.getD (54 + 1) 0).1
              (table1RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 54) : ℚ) : ℝ) - ((tailHi (rLo1 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 54) - tailLo (rHi1 (54 + 1))
        ≤ (((cellHiZ1 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 54)
          ≤ (((tailHiFix (table1RLo.getD 54 0).1
              (table1RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (54 + 1) 0).1
            (table1RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 54) : ℚ) : ℝ) - ((tailLo (rHi1 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_55 :
    max 0 ((((table1CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 55 0 = cellLoZ1 55 := rfl
  have hCH : table1CellHi.getD 55 0 = cellHiZ1 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 55) (rAHi := rHi1 55)
    (rBLo := rLo1 (55 + 1)) (rBHi := rHi1 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 55) - tailHi (rLo1 (55 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 55 0).1 (table1RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (55 + 1))
          ≤ (((tailHiFix (table1RLo.getD (55 + 1) 0).1
              (table1RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 55) : ℚ) : ℝ) - ((tailHi (rLo1 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 55) - tailLo (rHi1 (55 + 1))
        ≤ (((cellHiZ1 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 55)
          ≤ (((tailHiFix (table1RLo.getD 55 0).1
              (table1RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (55 + 1) 0).1
            (table1RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 55) : ℚ) : ℝ) - ((tailLo (rHi1 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_56 :
    max 0 ((((table1CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 56 0 = cellLoZ1 56 := rfl
  have hCH : table1CellHi.getD 56 0 = cellHiZ1 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 56) (rAHi := rHi1 56)
    (rBLo := rLo1 (56 + 1)) (rBHi := rHi1 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 56) - tailHi (rLo1 (56 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 56 0).1 (table1RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (56 + 1))
          ≤ (((tailHiFix (table1RLo.getD (56 + 1) 0).1
              (table1RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 56) : ℚ) : ℝ) - ((tailHi (rLo1 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 56) - tailLo (rHi1 (56 + 1))
        ≤ (((cellHiZ1 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 56)
          ≤ (((tailHiFix (table1RLo.getD 56 0).1
              (table1RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (56 + 1) 0).1
            (table1RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 56) : ℚ) : ℝ) - ((tailLo (rHi1 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_57 :
    max 0 ((((table1CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 57 0 = cellLoZ1 57 := rfl
  have hCH : table1CellHi.getD 57 0 = cellHiZ1 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 57) (rAHi := rHi1 57)
    (rBLo := rLo1 (57 + 1)) (rBHi := rHi1 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 57) - tailHi (rLo1 (57 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 57 0).1 (table1RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (57 + 1))
          ≤ (((tailHiFix (table1RLo.getD (57 + 1) 0).1
              (table1RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 57) : ℚ) : ℝ) - ((tailHi (rLo1 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 57) - tailLo (rHi1 (57 + 1))
        ≤ (((cellHiZ1 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 57)
          ≤ (((tailHiFix (table1RLo.getD 57 0).1
              (table1RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (57 + 1) 0).1
            (table1RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 57) : ℚ) : ℝ) - ((tailLo (rHi1 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_58 :
    max 0 ((((table1CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 58 0 = cellLoZ1 58 := rfl
  have hCH : table1CellHi.getD 58 0 = cellHiZ1 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 58) (rAHi := rHi1 58)
    (rBLo := rLo1 (58 + 1)) (rBHi := rHi1 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 58) - tailHi (rLo1 (58 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 58 0).1 (table1RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (58 + 1))
          ≤ (((tailHiFix (table1RLo.getD (58 + 1) 0).1
              (table1RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 58) : ℚ) : ℝ) - ((tailHi (rLo1 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 58) - tailLo (rHi1 (58 + 1))
        ≤ (((cellHiZ1 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 58)
          ≤ (((tailHiFix (table1RLo.getD 58 0).1
              (table1RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (58 + 1) 0).1
            (table1RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 58) : ℚ) : ℝ) - ((tailLo (rHi1 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_59 :
    max 0 ((((table1CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 59 0 = cellLoZ1 59 := rfl
  have hCH : table1CellHi.getD 59 0 = cellHiZ1 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 59) (rAHi := rHi1 59)
    (rBLo := rLo1 (59 + 1)) (rBHi := rHi1 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 59) - tailHi (rLo1 (59 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 59 0).1 (table1RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (59 + 1))
          ≤ (((tailHiFix (table1RLo.getD (59 + 1) 0).1
              (table1RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 59) : ℚ) : ℝ) - ((tailHi (rLo1 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 59) - tailLo (rHi1 (59 + 1))
        ≤ (((cellHiZ1 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 59)
          ≤ (((tailHiFix (table1RLo.getD 59 0).1
              (table1RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (59 + 1) 0).1
            (table1RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 59) : ℚ) : ℝ) - ((tailLo (rHi1 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_60 :
    max 0 ((((table1CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 60 0 = cellLoZ1 60 := rfl
  have hCH : table1CellHi.getD 60 0 = cellHiZ1 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 60) (rAHi := rHi1 60)
    (rBLo := rLo1 (60 + 1)) (rBHi := rHi1 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 60) - tailHi (rLo1 (60 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 60 0).1 (table1RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (60 + 1))
          ≤ (((tailHiFix (table1RLo.getD (60 + 1) 0).1
              (table1RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 60) : ℚ) : ℝ) - ((tailHi (rLo1 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 60) - tailLo (rHi1 (60 + 1))
        ≤ (((cellHiZ1 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 60)
          ≤ (((tailHiFix (table1RLo.getD 60 0).1
              (table1RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (60 + 1) 0).1
            (table1RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 60) : ℚ) : ℝ) - ((tailLo (rHi1 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_61 :
    max 0 ((((table1CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 61 0 = cellLoZ1 61 := rfl
  have hCH : table1CellHi.getD 61 0 = cellHiZ1 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 61) (rAHi := rHi1 61)
    (rBLo := rLo1 (61 + 1)) (rBHi := rHi1 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 61) - tailHi (rLo1 (61 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 61 0).1 (table1RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (61 + 1))
          ≤ (((tailHiFix (table1RLo.getD (61 + 1) 0).1
              (table1RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 61) : ℚ) : ℝ) - ((tailHi (rLo1 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 61) - tailLo (rHi1 (61 + 1))
        ≤ (((cellHiZ1 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 61)
          ≤ (((tailHiFix (table1RLo.getD 61 0).1
              (table1RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (61 + 1) 0).1
            (table1RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 61) : ℚ) : ℝ) - ((tailLo (rHi1 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_62 :
    max 0 ((((table1CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 62 0 = cellLoZ1 62 := rfl
  have hCH : table1CellHi.getD 62 0 = cellHiZ1 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 62) (rAHi := rHi1 62)
    (rBLo := rLo1 (62 + 1)) (rBHi := rHi1 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 62) - tailHi (rLo1 (62 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 62 0).1 (table1RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (62 + 1))
          ≤ (((tailHiFix (table1RLo.getD (62 + 1) 0).1
              (table1RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 62) : ℚ) : ℝ) - ((tailHi (rLo1 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 62) - tailLo (rHi1 (62 + 1))
        ≤ (((cellHiZ1 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 62)
          ≤ (((tailHiFix (table1RLo.getD 62 0).1
              (table1RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (62 + 1) 0).1
            (table1RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 62) : ℚ) : ℝ) - ((tailLo (rHi1 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 1, cell `k`**: the mass of `{z | θ1 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table1CellLo[k]` / `table1CellHi[k]`. -/
theorem d2_cdf_cell1_63 :
    max 0 ((((table1CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta1 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table1CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table1CellLo.getD 63 0 = cellLoZ1 63 := rfl
  have hCH : table1CellHi.getD 63 0 = cellHiZ1 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
        (by norm_num) (by norm_num) d2_theta1_pos]
  have hALo : ((rLo1 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  have hBLo : ((rLo1 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (25/1442 : ℝ)) (by norm_num) d2_theta1_pos
      d2_theta1_le ?_ ?_
    · norm_num [rLo1, table1RLo, List.getD]
    · unfold rLo1
      norm_num [table1RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)
      ≤ ((rHi1 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta1) (w := (97/5595 : ℝ)) (by norm_num) (by norm_num)
      d2_theta1_ge ?_ ?_
    · norm_num [rHi1, table1RHi, List.getD]
    · unfold rHi1
      norm_num [table1RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta1)
    (by norm_num) (by norm_num) d2_theta1_pos
    (rALo := rLo1 63) (rAHi := rHi1 63)
    (rBLo := rLo1 (63 + 1)) (rBHi := rHi1 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo1, table1RLo, List.getD])
    (by norm_num [rLo1, table1RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ1 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi1 63) - tailHi (rLo1 (63 + 1)) := by
      have h1 : (((tailLoFix (table1RHi.getD 63 0).1 (table1RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi1 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo1 (63 + 1))
          ≤ (((tailHiFix (table1RLo.getD (63 + 1) 0).1
              (table1RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ1 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi1 63) : ℚ) : ℝ) - ((tailHi (rLo1 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta1)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta1_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo1 63) - tailLo (rHi1 (63 + 1))
        ≤ (((cellHiZ1 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo1 63)
          ≤ (((tailHiFix (table1RLo.getD 63 0).1
              (table1RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table1RHi.getD (63 + 1) 0).1
            (table1RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi1 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ1]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo1 63) : ℚ) : ℝ) - ((tailLo (rHi1 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ1 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table1_cellHi_sum_eq :
    table1CellHi.sum = 10000000001329381168471426114215593463334 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table1_cellLo_sum_eq :
    table1CellLo.sum = 9999999998670618831528569885784406536665 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table1_cellLo_clamped_sum_eq :
    (table1CellLo.map (fun x => max 0 x)).sum = 9999999998670618831528569885784442611555 := by decide

end SteinGate
