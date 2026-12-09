/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-2 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 2 are bracketed by `D2CDFTable2`.

## Roadmap

- ✔ `d2_theta2_ge`, `d2_theta2_le`, `d2_theta2_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell2_0 … d2_cdf_cell2_63` — the 64 cell bounds.
- ✔ `table2_cellHi_sum_eq`, `table2_cellLo_sum_eq`,
  `table2_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable2

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 2 -/

/-- `53/2251 ≤ d2_theta2`. -/
theorem d2_theta2_ge : (53/2251 : ℝ) ≤ d2_theta2 := by
  have hb := d2_eigenvalues₀_bracket (2 : Fin 12)
  change (d2_bracketLo (2 : Fin 12) : ℝ) ≤ d2_theta2 ∧
    d2_theta2 ≤ (d2_bracketHi (2 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta2 ≤ 70/2973`. -/
theorem d2_theta2_le : d2_theta2 ≤ (70/2973 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (2 : Fin 12)
  change (d2_bracketLo (2 : Fin 12) : ℝ) ≤ d2_theta2 ∧
    d2_theta2 ≤ (d2_bracketHi (2 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta2 > 0`. -/
theorem d2_theta2_pos : 0 < d2_theta2 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 53/2251) d2_theta2_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo2 k = p/q` for the lower boundary bracket `(p, q) = table2RLo[k]`. -/
def rLo2 (k : ℕ) : ℚ :=
  ((table2RLo.getD k 0).1 : ℚ) / ((table2RLo.getD k 0).2 : ℚ)

/-- `rHi2 k = p/q` for the upper boundary bracket `(p, q) = table2RHi[k]`. -/
def rHi2 (k : ℕ) : ℚ :=
  ((table2RHi.getD k 0).1 : ℚ) / ((table2RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ2 (k : ℕ) : ℤ :=
  (tailLoFix (table2RHi.getD k 0).1 (table2RHi.getD k 0).2).lo
    - (tailHiFix (table2RLo.getD (k+1) 0).1 (table2RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ2 (k : ℕ) : ℤ :=
  (tailHiFix (table2RLo.getD k 0).1 (table2RLo.getD k 0).2).hi
    - (tailLoFix (table2RHi.getD (k+1) 0).1 (table2RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_0 :
    max 0 ((((table2CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 0 0 = cellLoZ2 0 := rfl
  have hCH : table2CellHi.getD 0 0 = cellHiZ2 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 0) (rAHi := rHi2 0)
    (rBLo := rLo2 (0 + 1)) (rBHi := rHi2 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 0) - tailHi (rLo2 (0 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 0 0).1 (table2RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (0 + 1))
          ≤ (((tailHiFix (table2RLo.getD (0 + 1) 0).1
              (table2RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 0) : ℚ) : ℝ) - ((tailHi (rLo2 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 0) - tailLo (rHi2 (0 + 1))
        ≤ (((cellHiZ2 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 0)
          ≤ (((tailHiFix (table2RLo.getD 0 0).1
              (table2RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (0 + 1) 0).1
            (table2RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 0) : ℚ) : ℝ) - ((tailLo (rHi2 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_1 :
    max 0 ((((table2CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 1 0 = cellLoZ2 1 := rfl
  have hCH : table2CellHi.getD 1 0 = cellHiZ2 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 1) (rAHi := rHi2 1)
    (rBLo := rLo2 (1 + 1)) (rBHi := rHi2 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 1) - tailHi (rLo2 (1 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 1 0).1 (table2RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (1 + 1))
          ≤ (((tailHiFix (table2RLo.getD (1 + 1) 0).1
              (table2RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 1) : ℚ) : ℝ) - ((tailHi (rLo2 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 1) - tailLo (rHi2 (1 + 1))
        ≤ (((cellHiZ2 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 1)
          ≤ (((tailHiFix (table2RLo.getD 1 0).1
              (table2RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (1 + 1) 0).1
            (table2RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 1) : ℚ) : ℝ) - ((tailLo (rHi2 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_2 :
    max 0 ((((table2CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 2 0 = cellLoZ2 2 := rfl
  have hCH : table2CellHi.getD 2 0 = cellHiZ2 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 2) (rAHi := rHi2 2)
    (rBLo := rLo2 (2 + 1)) (rBHi := rHi2 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 2) - tailHi (rLo2 (2 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 2 0).1 (table2RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (2 + 1))
          ≤ (((tailHiFix (table2RLo.getD (2 + 1) 0).1
              (table2RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 2) : ℚ) : ℝ) - ((tailHi (rLo2 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 2) - tailLo (rHi2 (2 + 1))
        ≤ (((cellHiZ2 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 2)
          ≤ (((tailHiFix (table2RLo.getD 2 0).1
              (table2RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (2 + 1) 0).1
            (table2RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 2) : ℚ) : ℝ) - ((tailLo (rHi2 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_3 :
    max 0 ((((table2CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 3 0 = cellLoZ2 3 := rfl
  have hCH : table2CellHi.getD 3 0 = cellHiZ2 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 3) (rAHi := rHi2 3)
    (rBLo := rLo2 (3 + 1)) (rBHi := rHi2 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 3) - tailHi (rLo2 (3 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 3 0).1 (table2RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (3 + 1))
          ≤ (((tailHiFix (table2RLo.getD (3 + 1) 0).1
              (table2RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 3) : ℚ) : ℝ) - ((tailHi (rLo2 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 3) - tailLo (rHi2 (3 + 1))
        ≤ (((cellHiZ2 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 3)
          ≤ (((tailHiFix (table2RLo.getD 3 0).1
              (table2RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (3 + 1) 0).1
            (table2RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 3) : ℚ) : ℝ) - ((tailLo (rHi2 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_4 :
    max 0 ((((table2CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 4 0 = cellLoZ2 4 := rfl
  have hCH : table2CellHi.getD 4 0 = cellHiZ2 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 4) (rAHi := rHi2 4)
    (rBLo := rLo2 (4 + 1)) (rBHi := rHi2 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 4) - tailHi (rLo2 (4 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 4 0).1 (table2RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (4 + 1))
          ≤ (((tailHiFix (table2RLo.getD (4 + 1) 0).1
              (table2RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 4) : ℚ) : ℝ) - ((tailHi (rLo2 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 4) - tailLo (rHi2 (4 + 1))
        ≤ (((cellHiZ2 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 4)
          ≤ (((tailHiFix (table2RLo.getD 4 0).1
              (table2RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (4 + 1) 0).1
            (table2RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 4) : ℚ) : ℝ) - ((tailLo (rHi2 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_5 :
    max 0 ((((table2CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 5 0 = cellLoZ2 5 := rfl
  have hCH : table2CellHi.getD 5 0 = cellHiZ2 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 5) (rAHi := rHi2 5)
    (rBLo := rLo2 (5 + 1)) (rBHi := rHi2 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 5) - tailHi (rLo2 (5 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 5 0).1 (table2RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (5 + 1))
          ≤ (((tailHiFix (table2RLo.getD (5 + 1) 0).1
              (table2RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 5) : ℚ) : ℝ) - ((tailHi (rLo2 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 5) - tailLo (rHi2 (5 + 1))
        ≤ (((cellHiZ2 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 5)
          ≤ (((tailHiFix (table2RLo.getD 5 0).1
              (table2RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (5 + 1) 0).1
            (table2RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 5) : ℚ) : ℝ) - ((tailLo (rHi2 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_6 :
    max 0 ((((table2CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 6 0 = cellLoZ2 6 := rfl
  have hCH : table2CellHi.getD 6 0 = cellHiZ2 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 6) (rAHi := rHi2 6)
    (rBLo := rLo2 (6 + 1)) (rBHi := rHi2 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 6) - tailHi (rLo2 (6 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 6 0).1 (table2RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (6 + 1))
          ≤ (((tailHiFix (table2RLo.getD (6 + 1) 0).1
              (table2RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 6) : ℚ) : ℝ) - ((tailHi (rLo2 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 6) - tailLo (rHi2 (6 + 1))
        ≤ (((cellHiZ2 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 6)
          ≤ (((tailHiFix (table2RLo.getD 6 0).1
              (table2RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (6 + 1) 0).1
            (table2RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 6) : ℚ) : ℝ) - ((tailLo (rHi2 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_7 :
    max 0 ((((table2CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 7 0 = cellLoZ2 7 := rfl
  have hCH : table2CellHi.getD 7 0 = cellHiZ2 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 7) (rAHi := rHi2 7)
    (rBLo := rLo2 (7 + 1)) (rBHi := rHi2 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 7) - tailHi (rLo2 (7 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 7 0).1 (table2RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (7 + 1))
          ≤ (((tailHiFix (table2RLo.getD (7 + 1) 0).1
              (table2RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 7) : ℚ) : ℝ) - ((tailHi (rLo2 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 7) - tailLo (rHi2 (7 + 1))
        ≤ (((cellHiZ2 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 7)
          ≤ (((tailHiFix (table2RLo.getD 7 0).1
              (table2RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (7 + 1) 0).1
            (table2RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 7) : ℚ) : ℝ) - ((tailLo (rHi2 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_8 :
    max 0 ((((table2CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 8 0 = cellLoZ2 8 := rfl
  have hCH : table2CellHi.getD 8 0 = cellHiZ2 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 8) (rAHi := rHi2 8)
    (rBLo := rLo2 (8 + 1)) (rBHi := rHi2 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 8) - tailHi (rLo2 (8 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 8 0).1 (table2RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (8 + 1))
          ≤ (((tailHiFix (table2RLo.getD (8 + 1) 0).1
              (table2RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 8) : ℚ) : ℝ) - ((tailHi (rLo2 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 8) - tailLo (rHi2 (8 + 1))
        ≤ (((cellHiZ2 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 8)
          ≤ (((tailHiFix (table2RLo.getD 8 0).1
              (table2RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (8 + 1) 0).1
            (table2RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 8) : ℚ) : ℝ) - ((tailLo (rHi2 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_9 :
    max 0 ((((table2CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 9 0 = cellLoZ2 9 := rfl
  have hCH : table2CellHi.getD 9 0 = cellHiZ2 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 9) (rAHi := rHi2 9)
    (rBLo := rLo2 (9 + 1)) (rBHi := rHi2 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 9) - tailHi (rLo2 (9 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 9 0).1 (table2RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (9 + 1))
          ≤ (((tailHiFix (table2RLo.getD (9 + 1) 0).1
              (table2RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 9) : ℚ) : ℝ) - ((tailHi (rLo2 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 9) - tailLo (rHi2 (9 + 1))
        ≤ (((cellHiZ2 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 9)
          ≤ (((tailHiFix (table2RLo.getD 9 0).1
              (table2RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (9 + 1) 0).1
            (table2RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 9) : ℚ) : ℝ) - ((tailLo (rHi2 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_10 :
    max 0 ((((table2CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 10 0 = cellLoZ2 10 := rfl
  have hCH : table2CellHi.getD 10 0 = cellHiZ2 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 10) (rAHi := rHi2 10)
    (rBLo := rLo2 (10 + 1)) (rBHi := rHi2 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 10) - tailHi (rLo2 (10 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 10 0).1 (table2RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (10 + 1))
          ≤ (((tailHiFix (table2RLo.getD (10 + 1) 0).1
              (table2RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 10) : ℚ) : ℝ) - ((tailHi (rLo2 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 10) - tailLo (rHi2 (10 + 1))
        ≤ (((cellHiZ2 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 10)
          ≤ (((tailHiFix (table2RLo.getD 10 0).1
              (table2RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (10 + 1) 0).1
            (table2RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 10) : ℚ) : ℝ) - ((tailLo (rHi2 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_11 :
    max 0 ((((table2CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 11 0 = cellLoZ2 11 := rfl
  have hCH : table2CellHi.getD 11 0 = cellHiZ2 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 11) (rAHi := rHi2 11)
    (rBLo := rLo2 (11 + 1)) (rBHi := rHi2 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 11) - tailHi (rLo2 (11 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 11 0).1 (table2RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (11 + 1))
          ≤ (((tailHiFix (table2RLo.getD (11 + 1) 0).1
              (table2RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 11) : ℚ) : ℝ) - ((tailHi (rLo2 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 11) - tailLo (rHi2 (11 + 1))
        ≤ (((cellHiZ2 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 11)
          ≤ (((tailHiFix (table2RLo.getD 11 0).1
              (table2RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (11 + 1) 0).1
            (table2RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 11) : ℚ) : ℝ) - ((tailLo (rHi2 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_12 :
    max 0 ((((table2CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 12 0 = cellLoZ2 12 := rfl
  have hCH : table2CellHi.getD 12 0 = cellHiZ2 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 12) (rAHi := rHi2 12)
    (rBLo := rLo2 (12 + 1)) (rBHi := rHi2 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 12) - tailHi (rLo2 (12 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 12 0).1 (table2RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (12 + 1))
          ≤ (((tailHiFix (table2RLo.getD (12 + 1) 0).1
              (table2RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 12) : ℚ) : ℝ) - ((tailHi (rLo2 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 12) - tailLo (rHi2 (12 + 1))
        ≤ (((cellHiZ2 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 12)
          ≤ (((tailHiFix (table2RLo.getD 12 0).1
              (table2RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (12 + 1) 0).1
            (table2RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 12) : ℚ) : ℝ) - ((tailLo (rHi2 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_13 :
    max 0 ((((table2CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 13 0 = cellLoZ2 13 := rfl
  have hCH : table2CellHi.getD 13 0 = cellHiZ2 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 13) (rAHi := rHi2 13)
    (rBLo := rLo2 (13 + 1)) (rBHi := rHi2 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 13) - tailHi (rLo2 (13 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 13 0).1 (table2RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (13 + 1))
          ≤ (((tailHiFix (table2RLo.getD (13 + 1) 0).1
              (table2RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 13) : ℚ) : ℝ) - ((tailHi (rLo2 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 13) - tailLo (rHi2 (13 + 1))
        ≤ (((cellHiZ2 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 13)
          ≤ (((tailHiFix (table2RLo.getD 13 0).1
              (table2RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (13 + 1) 0).1
            (table2RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 13) : ℚ) : ℝ) - ((tailLo (rHi2 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_14 :
    max 0 ((((table2CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 14 0 = cellLoZ2 14 := rfl
  have hCH : table2CellHi.getD 14 0 = cellHiZ2 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 14) (rAHi := rHi2 14)
    (rBLo := rLo2 (14 + 1)) (rBHi := rHi2 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 14) - tailHi (rLo2 (14 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 14 0).1 (table2RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (14 + 1))
          ≤ (((tailHiFix (table2RLo.getD (14 + 1) 0).1
              (table2RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 14) : ℚ) : ℝ) - ((tailHi (rLo2 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 14) - tailLo (rHi2 (14 + 1))
        ≤ (((cellHiZ2 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 14)
          ≤ (((tailHiFix (table2RLo.getD 14 0).1
              (table2RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (14 + 1) 0).1
            (table2RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 14) : ℚ) : ℝ) - ((tailLo (rHi2 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_15 :
    max 0 ((((table2CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 15 0 = cellLoZ2 15 := rfl
  have hCH : table2CellHi.getD 15 0 = cellHiZ2 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 15) (rAHi := rHi2 15)
    (rBLo := rLo2 (15 + 1)) (rBHi := rHi2 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 15) - tailHi (rLo2 (15 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 15 0).1 (table2RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (15 + 1))
          ≤ (((tailHiFix (table2RLo.getD (15 + 1) 0).1
              (table2RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 15) : ℚ) : ℝ) - ((tailHi (rLo2 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 15) - tailLo (rHi2 (15 + 1))
        ≤ (((cellHiZ2 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 15)
          ≤ (((tailHiFix (table2RLo.getD 15 0).1
              (table2RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (15 + 1) 0).1
            (table2RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 15) : ℚ) : ℝ) - ((tailLo (rHi2 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_16 :
    max 0 ((((table2CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 16 0 = cellLoZ2 16 := rfl
  have hCH : table2CellHi.getD 16 0 = cellHiZ2 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 16) (rAHi := rHi2 16)
    (rBLo := rLo2 (16 + 1)) (rBHi := rHi2 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 16) - tailHi (rLo2 (16 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 16 0).1 (table2RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (16 + 1))
          ≤ (((tailHiFix (table2RLo.getD (16 + 1) 0).1
              (table2RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 16) : ℚ) : ℝ) - ((tailHi (rLo2 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 16) - tailLo (rHi2 (16 + 1))
        ≤ (((cellHiZ2 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 16)
          ≤ (((tailHiFix (table2RLo.getD 16 0).1
              (table2RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (16 + 1) 0).1
            (table2RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 16) : ℚ) : ℝ) - ((tailLo (rHi2 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_17 :
    max 0 ((((table2CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 17 0 = cellLoZ2 17 := rfl
  have hCH : table2CellHi.getD 17 0 = cellHiZ2 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 17) (rAHi := rHi2 17)
    (rBLo := rLo2 (17 + 1)) (rBHi := rHi2 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 17) - tailHi (rLo2 (17 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 17 0).1 (table2RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (17 + 1))
          ≤ (((tailHiFix (table2RLo.getD (17 + 1) 0).1
              (table2RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 17) : ℚ) : ℝ) - ((tailHi (rLo2 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 17) - tailLo (rHi2 (17 + 1))
        ≤ (((cellHiZ2 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 17)
          ≤ (((tailHiFix (table2RLo.getD 17 0).1
              (table2RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (17 + 1) 0).1
            (table2RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 17) : ℚ) : ℝ) - ((tailLo (rHi2 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_18 :
    max 0 ((((table2CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 18 0 = cellLoZ2 18 := rfl
  have hCH : table2CellHi.getD 18 0 = cellHiZ2 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 18) (rAHi := rHi2 18)
    (rBLo := rLo2 (18 + 1)) (rBHi := rHi2 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 18) - tailHi (rLo2 (18 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 18 0).1 (table2RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (18 + 1))
          ≤ (((tailHiFix (table2RLo.getD (18 + 1) 0).1
              (table2RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 18) : ℚ) : ℝ) - ((tailHi (rLo2 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 18) - tailLo (rHi2 (18 + 1))
        ≤ (((cellHiZ2 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 18)
          ≤ (((tailHiFix (table2RLo.getD 18 0).1
              (table2RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (18 + 1) 0).1
            (table2RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 18) : ℚ) : ℝ) - ((tailLo (rHi2 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_19 :
    max 0 ((((table2CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 19 0 = cellLoZ2 19 := rfl
  have hCH : table2CellHi.getD 19 0 = cellHiZ2 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 19) (rAHi := rHi2 19)
    (rBLo := rLo2 (19 + 1)) (rBHi := rHi2 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 19) - tailHi (rLo2 (19 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 19 0).1 (table2RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (19 + 1))
          ≤ (((tailHiFix (table2RLo.getD (19 + 1) 0).1
              (table2RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 19) : ℚ) : ℝ) - ((tailHi (rLo2 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 19) - tailLo (rHi2 (19 + 1))
        ≤ (((cellHiZ2 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 19)
          ≤ (((tailHiFix (table2RLo.getD 19 0).1
              (table2RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (19 + 1) 0).1
            (table2RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 19) : ℚ) : ℝ) - ((tailLo (rHi2 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_20 :
    max 0 ((((table2CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 20 0 = cellLoZ2 20 := rfl
  have hCH : table2CellHi.getD 20 0 = cellHiZ2 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 20) (rAHi := rHi2 20)
    (rBLo := rLo2 (20 + 1)) (rBHi := rHi2 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 20) - tailHi (rLo2 (20 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 20 0).1 (table2RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (20 + 1))
          ≤ (((tailHiFix (table2RLo.getD (20 + 1) 0).1
              (table2RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 20) : ℚ) : ℝ) - ((tailHi (rLo2 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 20) - tailLo (rHi2 (20 + 1))
        ≤ (((cellHiZ2 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 20)
          ≤ (((tailHiFix (table2RLo.getD 20 0).1
              (table2RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (20 + 1) 0).1
            (table2RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 20) : ℚ) : ℝ) - ((tailLo (rHi2 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_21 :
    max 0 ((((table2CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 21 0 = cellLoZ2 21 := rfl
  have hCH : table2CellHi.getD 21 0 = cellHiZ2 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 21) (rAHi := rHi2 21)
    (rBLo := rLo2 (21 + 1)) (rBHi := rHi2 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 21) - tailHi (rLo2 (21 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 21 0).1 (table2RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (21 + 1))
          ≤ (((tailHiFix (table2RLo.getD (21 + 1) 0).1
              (table2RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 21) : ℚ) : ℝ) - ((tailHi (rLo2 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 21) - tailLo (rHi2 (21 + 1))
        ≤ (((cellHiZ2 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 21)
          ≤ (((tailHiFix (table2RLo.getD 21 0).1
              (table2RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (21 + 1) 0).1
            (table2RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 21) : ℚ) : ℝ) - ((tailLo (rHi2 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_22 :
    max 0 ((((table2CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 22 0 = cellLoZ2 22 := rfl
  have hCH : table2CellHi.getD 22 0 = cellHiZ2 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 22) (rAHi := rHi2 22)
    (rBLo := rLo2 (22 + 1)) (rBHi := rHi2 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 22) - tailHi (rLo2 (22 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 22 0).1 (table2RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (22 + 1))
          ≤ (((tailHiFix (table2RLo.getD (22 + 1) 0).1
              (table2RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 22) : ℚ) : ℝ) - ((tailHi (rLo2 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 22) - tailLo (rHi2 (22 + 1))
        ≤ (((cellHiZ2 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 22)
          ≤ (((tailHiFix (table2RLo.getD 22 0).1
              (table2RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (22 + 1) 0).1
            (table2RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 22) : ℚ) : ℝ) - ((tailLo (rHi2 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_23 :
    max 0 ((((table2CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 23 0 = cellLoZ2 23 := rfl
  have hCH : table2CellHi.getD 23 0 = cellHiZ2 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 23) (rAHi := rHi2 23)
    (rBLo := rLo2 (23 + 1)) (rBHi := rHi2 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 23) - tailHi (rLo2 (23 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 23 0).1 (table2RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (23 + 1))
          ≤ (((tailHiFix (table2RLo.getD (23 + 1) 0).1
              (table2RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 23) : ℚ) : ℝ) - ((tailHi (rLo2 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 23) - tailLo (rHi2 (23 + 1))
        ≤ (((cellHiZ2 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 23)
          ≤ (((tailHiFix (table2RLo.getD 23 0).1
              (table2RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (23 + 1) 0).1
            (table2RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 23) : ℚ) : ℝ) - ((tailLo (rHi2 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_24 :
    max 0 ((((table2CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 24 0 = cellLoZ2 24 := rfl
  have hCH : table2CellHi.getD 24 0 = cellHiZ2 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 24) (rAHi := rHi2 24)
    (rBLo := rLo2 (24 + 1)) (rBHi := rHi2 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 24) - tailHi (rLo2 (24 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 24 0).1 (table2RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (24 + 1))
          ≤ (((tailHiFix (table2RLo.getD (24 + 1) 0).1
              (table2RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 24) : ℚ) : ℝ) - ((tailHi (rLo2 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 24) - tailLo (rHi2 (24 + 1))
        ≤ (((cellHiZ2 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 24)
          ≤ (((tailHiFix (table2RLo.getD 24 0).1
              (table2RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (24 + 1) 0).1
            (table2RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 24) : ℚ) : ℝ) - ((tailLo (rHi2 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_25 :
    max 0 ((((table2CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 25 0 = cellLoZ2 25 := rfl
  have hCH : table2CellHi.getD 25 0 = cellHiZ2 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 25) (rAHi := rHi2 25)
    (rBLo := rLo2 (25 + 1)) (rBHi := rHi2 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 25) - tailHi (rLo2 (25 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 25 0).1 (table2RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (25 + 1))
          ≤ (((tailHiFix (table2RLo.getD (25 + 1) 0).1
              (table2RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 25) : ℚ) : ℝ) - ((tailHi (rLo2 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 25) - tailLo (rHi2 (25 + 1))
        ≤ (((cellHiZ2 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 25)
          ≤ (((tailHiFix (table2RLo.getD 25 0).1
              (table2RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (25 + 1) 0).1
            (table2RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 25) : ℚ) : ℝ) - ((tailLo (rHi2 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_26 :
    max 0 ((((table2CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 26 0 = cellLoZ2 26 := rfl
  have hCH : table2CellHi.getD 26 0 = cellHiZ2 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 26) (rAHi := rHi2 26)
    (rBLo := rLo2 (26 + 1)) (rBHi := rHi2 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 26) - tailHi (rLo2 (26 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 26 0).1 (table2RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (26 + 1))
          ≤ (((tailHiFix (table2RLo.getD (26 + 1) 0).1
              (table2RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 26) : ℚ) : ℝ) - ((tailHi (rLo2 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 26) - tailLo (rHi2 (26 + 1))
        ≤ (((cellHiZ2 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 26)
          ≤ (((tailHiFix (table2RLo.getD 26 0).1
              (table2RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (26 + 1) 0).1
            (table2RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 26) : ℚ) : ℝ) - ((tailLo (rHi2 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_27 :
    max 0 ((((table2CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 27 0 = cellLoZ2 27 := rfl
  have hCH : table2CellHi.getD 27 0 = cellHiZ2 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 27) (rAHi := rHi2 27)
    (rBLo := rLo2 (27 + 1)) (rBHi := rHi2 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 27) - tailHi (rLo2 (27 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 27 0).1 (table2RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (27 + 1))
          ≤ (((tailHiFix (table2RLo.getD (27 + 1) 0).1
              (table2RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 27) : ℚ) : ℝ) - ((tailHi (rLo2 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 27) - tailLo (rHi2 (27 + 1))
        ≤ (((cellHiZ2 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 27)
          ≤ (((tailHiFix (table2RLo.getD 27 0).1
              (table2RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (27 + 1) 0).1
            (table2RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 27) : ℚ) : ℝ) - ((tailLo (rHi2 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_28 :
    max 0 ((((table2CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 28 0 = cellLoZ2 28 := rfl
  have hCH : table2CellHi.getD 28 0 = cellHiZ2 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 28) (rAHi := rHi2 28)
    (rBLo := rLo2 (28 + 1)) (rBHi := rHi2 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 28) - tailHi (rLo2 (28 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 28 0).1 (table2RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (28 + 1))
          ≤ (((tailHiFix (table2RLo.getD (28 + 1) 0).1
              (table2RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 28) : ℚ) : ℝ) - ((tailHi (rLo2 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 28) - tailLo (rHi2 (28 + 1))
        ≤ (((cellHiZ2 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 28)
          ≤ (((tailHiFix (table2RLo.getD 28 0).1
              (table2RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (28 + 1) 0).1
            (table2RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 28) : ℚ) : ℝ) - ((tailLo (rHi2 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_29 :
    max 0 ((((table2CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 29 0 = cellLoZ2 29 := rfl
  have hCH : table2CellHi.getD 29 0 = cellHiZ2 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 29) (rAHi := rHi2 29)
    (rBLo := rLo2 (29 + 1)) (rBHi := rHi2 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 29) - tailHi (rLo2 (29 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 29 0).1 (table2RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (29 + 1))
          ≤ (((tailHiFix (table2RLo.getD (29 + 1) 0).1
              (table2RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 29) : ℚ) : ℝ) - ((tailHi (rLo2 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 29) - tailLo (rHi2 (29 + 1))
        ≤ (((cellHiZ2 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 29)
          ≤ (((tailHiFix (table2RLo.getD 29 0).1
              (table2RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (29 + 1) 0).1
            (table2RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 29) : ℚ) : ℝ) - ((tailLo (rHi2 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_30 :
    max 0 ((((table2CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 30 0 = cellLoZ2 30 := rfl
  have hCH : table2CellHi.getD 30 0 = cellHiZ2 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 30) (rAHi := rHi2 30)
    (rBLo := rLo2 (30 + 1)) (rBHi := rHi2 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 30) - tailHi (rLo2 (30 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 30 0).1 (table2RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (30 + 1))
          ≤ (((tailHiFix (table2RLo.getD (30 + 1) 0).1
              (table2RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 30) : ℚ) : ℝ) - ((tailHi (rLo2 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 30) - tailLo (rHi2 (30 + 1))
        ≤ (((cellHiZ2 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 30)
          ≤ (((tailHiFix (table2RLo.getD 30 0).1
              (table2RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (30 + 1) 0).1
            (table2RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 30) : ℚ) : ℝ) - ((tailLo (rHi2 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_31 :
    max 0 ((((table2CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 31 0 = cellLoZ2 31 := rfl
  have hCH : table2CellHi.getD 31 0 = cellHiZ2 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 31) (rAHi := rHi2 31)
    (rBLo := rLo2 (31 + 1)) (rBHi := rHi2 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 31) - tailHi (rLo2 (31 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 31 0).1 (table2RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (31 + 1))
          ≤ (((tailHiFix (table2RLo.getD (31 + 1) 0).1
              (table2RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 31) : ℚ) : ℝ) - ((tailHi (rLo2 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 31) - tailLo (rHi2 (31 + 1))
        ≤ (((cellHiZ2 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 31)
          ≤ (((tailHiFix (table2RLo.getD 31 0).1
              (table2RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (31 + 1) 0).1
            (table2RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 31) : ℚ) : ℝ) - ((tailLo (rHi2 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_32 :
    max 0 ((((table2CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 32 0 = cellLoZ2 32 := rfl
  have hCH : table2CellHi.getD 32 0 = cellHiZ2 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 32) (rAHi := rHi2 32)
    (rBLo := rLo2 (32 + 1)) (rBHi := rHi2 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 32) - tailHi (rLo2 (32 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 32 0).1 (table2RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (32 + 1))
          ≤ (((tailHiFix (table2RLo.getD (32 + 1) 0).1
              (table2RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 32) : ℚ) : ℝ) - ((tailHi (rLo2 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 32) - tailLo (rHi2 (32 + 1))
        ≤ (((cellHiZ2 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 32)
          ≤ (((tailHiFix (table2RLo.getD 32 0).1
              (table2RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (32 + 1) 0).1
            (table2RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 32) : ℚ) : ℝ) - ((tailLo (rHi2 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_33 :
    max 0 ((((table2CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 33 0 = cellLoZ2 33 := rfl
  have hCH : table2CellHi.getD 33 0 = cellHiZ2 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 33) (rAHi := rHi2 33)
    (rBLo := rLo2 (33 + 1)) (rBHi := rHi2 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 33) - tailHi (rLo2 (33 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 33 0).1 (table2RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (33 + 1))
          ≤ (((tailHiFix (table2RLo.getD (33 + 1) 0).1
              (table2RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 33) : ℚ) : ℝ) - ((tailHi (rLo2 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 33) - tailLo (rHi2 (33 + 1))
        ≤ (((cellHiZ2 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 33)
          ≤ (((tailHiFix (table2RLo.getD 33 0).1
              (table2RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (33 + 1) 0).1
            (table2RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 33) : ℚ) : ℝ) - ((tailLo (rHi2 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_34 :
    max 0 ((((table2CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 34 0 = cellLoZ2 34 := rfl
  have hCH : table2CellHi.getD 34 0 = cellHiZ2 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 34) (rAHi := rHi2 34)
    (rBLo := rLo2 (34 + 1)) (rBHi := rHi2 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 34) - tailHi (rLo2 (34 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 34 0).1 (table2RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (34 + 1))
          ≤ (((tailHiFix (table2RLo.getD (34 + 1) 0).1
              (table2RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 34) : ℚ) : ℝ) - ((tailHi (rLo2 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 34) - tailLo (rHi2 (34 + 1))
        ≤ (((cellHiZ2 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 34)
          ≤ (((tailHiFix (table2RLo.getD 34 0).1
              (table2RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (34 + 1) 0).1
            (table2RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 34) : ℚ) : ℝ) - ((tailLo (rHi2 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_35 :
    max 0 ((((table2CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 35 0 = cellLoZ2 35 := rfl
  have hCH : table2CellHi.getD 35 0 = cellHiZ2 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 35) (rAHi := rHi2 35)
    (rBLo := rLo2 (35 + 1)) (rBHi := rHi2 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 35) - tailHi (rLo2 (35 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 35 0).1 (table2RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (35 + 1))
          ≤ (((tailHiFix (table2RLo.getD (35 + 1) 0).1
              (table2RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 35) : ℚ) : ℝ) - ((tailHi (rLo2 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 35) - tailLo (rHi2 (35 + 1))
        ≤ (((cellHiZ2 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 35)
          ≤ (((tailHiFix (table2RLo.getD 35 0).1
              (table2RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (35 + 1) 0).1
            (table2RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 35) : ℚ) : ℝ) - ((tailLo (rHi2 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_36 :
    max 0 ((((table2CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 36 0 = cellLoZ2 36 := rfl
  have hCH : table2CellHi.getD 36 0 = cellHiZ2 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 36) (rAHi := rHi2 36)
    (rBLo := rLo2 (36 + 1)) (rBHi := rHi2 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 36) - tailHi (rLo2 (36 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 36 0).1 (table2RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (36 + 1))
          ≤ (((tailHiFix (table2RLo.getD (36 + 1) 0).1
              (table2RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 36) : ℚ) : ℝ) - ((tailHi (rLo2 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 36) - tailLo (rHi2 (36 + 1))
        ≤ (((cellHiZ2 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 36)
          ≤ (((tailHiFix (table2RLo.getD 36 0).1
              (table2RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (36 + 1) 0).1
            (table2RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 36) : ℚ) : ℝ) - ((tailLo (rHi2 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_37 :
    max 0 ((((table2CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 37 0 = cellLoZ2 37 := rfl
  have hCH : table2CellHi.getD 37 0 = cellHiZ2 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 37) (rAHi := rHi2 37)
    (rBLo := rLo2 (37 + 1)) (rBHi := rHi2 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 37) - tailHi (rLo2 (37 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 37 0).1 (table2RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (37 + 1))
          ≤ (((tailHiFix (table2RLo.getD (37 + 1) 0).1
              (table2RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 37) : ℚ) : ℝ) - ((tailHi (rLo2 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 37) - tailLo (rHi2 (37 + 1))
        ≤ (((cellHiZ2 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 37)
          ≤ (((tailHiFix (table2RLo.getD 37 0).1
              (table2RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (37 + 1) 0).1
            (table2RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 37) : ℚ) : ℝ) - ((tailLo (rHi2 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_38 :
    max 0 ((((table2CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 38 0 = cellLoZ2 38 := rfl
  have hCH : table2CellHi.getD 38 0 = cellHiZ2 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 38) (rAHi := rHi2 38)
    (rBLo := rLo2 (38 + 1)) (rBHi := rHi2 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 38) - tailHi (rLo2 (38 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 38 0).1 (table2RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (38 + 1))
          ≤ (((tailHiFix (table2RLo.getD (38 + 1) 0).1
              (table2RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 38) : ℚ) : ℝ) - ((tailHi (rLo2 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 38) - tailLo (rHi2 (38 + 1))
        ≤ (((cellHiZ2 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 38)
          ≤ (((tailHiFix (table2RLo.getD 38 0).1
              (table2RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (38 + 1) 0).1
            (table2RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 38) : ℚ) : ℝ) - ((tailLo (rHi2 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_39 :
    max 0 ((((table2CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 39 0 = cellLoZ2 39 := rfl
  have hCH : table2CellHi.getD 39 0 = cellHiZ2 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 39) (rAHi := rHi2 39)
    (rBLo := rLo2 (39 + 1)) (rBHi := rHi2 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 39) - tailHi (rLo2 (39 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 39 0).1 (table2RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (39 + 1))
          ≤ (((tailHiFix (table2RLo.getD (39 + 1) 0).1
              (table2RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 39) : ℚ) : ℝ) - ((tailHi (rLo2 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 39) - tailLo (rHi2 (39 + 1))
        ≤ (((cellHiZ2 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 39)
          ≤ (((tailHiFix (table2RLo.getD 39 0).1
              (table2RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (39 + 1) 0).1
            (table2RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 39) : ℚ) : ℝ) - ((tailLo (rHi2 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_40 :
    max 0 ((((table2CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 40 0 = cellLoZ2 40 := rfl
  have hCH : table2CellHi.getD 40 0 = cellHiZ2 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 40) (rAHi := rHi2 40)
    (rBLo := rLo2 (40 + 1)) (rBHi := rHi2 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 40) - tailHi (rLo2 (40 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 40 0).1 (table2RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (40 + 1))
          ≤ (((tailHiFix (table2RLo.getD (40 + 1) 0).1
              (table2RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 40) : ℚ) : ℝ) - ((tailHi (rLo2 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 40) - tailLo (rHi2 (40 + 1))
        ≤ (((cellHiZ2 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 40)
          ≤ (((tailHiFix (table2RLo.getD 40 0).1
              (table2RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (40 + 1) 0).1
            (table2RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 40) : ℚ) : ℝ) - ((tailLo (rHi2 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_41 :
    max 0 ((((table2CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 41 0 = cellLoZ2 41 := rfl
  have hCH : table2CellHi.getD 41 0 = cellHiZ2 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 41) (rAHi := rHi2 41)
    (rBLo := rLo2 (41 + 1)) (rBHi := rHi2 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 41) - tailHi (rLo2 (41 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 41 0).1 (table2RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (41 + 1))
          ≤ (((tailHiFix (table2RLo.getD (41 + 1) 0).1
              (table2RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 41) : ℚ) : ℝ) - ((tailHi (rLo2 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 41) - tailLo (rHi2 (41 + 1))
        ≤ (((cellHiZ2 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 41)
          ≤ (((tailHiFix (table2RLo.getD 41 0).1
              (table2RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (41 + 1) 0).1
            (table2RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 41) : ℚ) : ℝ) - ((tailLo (rHi2 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_42 :
    max 0 ((((table2CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 42 0 = cellLoZ2 42 := rfl
  have hCH : table2CellHi.getD 42 0 = cellHiZ2 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 42) (rAHi := rHi2 42)
    (rBLo := rLo2 (42 + 1)) (rBHi := rHi2 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 42) - tailHi (rLo2 (42 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 42 0).1 (table2RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (42 + 1))
          ≤ (((tailHiFix (table2RLo.getD (42 + 1) 0).1
              (table2RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 42) : ℚ) : ℝ) - ((tailHi (rLo2 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 42) - tailLo (rHi2 (42 + 1))
        ≤ (((cellHiZ2 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 42)
          ≤ (((tailHiFix (table2RLo.getD 42 0).1
              (table2RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (42 + 1) 0).1
            (table2RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 42) : ℚ) : ℝ) - ((tailLo (rHi2 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_43 :
    max 0 ((((table2CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 43 0 = cellLoZ2 43 := rfl
  have hCH : table2CellHi.getD 43 0 = cellHiZ2 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 43) (rAHi := rHi2 43)
    (rBLo := rLo2 (43 + 1)) (rBHi := rHi2 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 43) - tailHi (rLo2 (43 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 43 0).1 (table2RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (43 + 1))
          ≤ (((tailHiFix (table2RLo.getD (43 + 1) 0).1
              (table2RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 43) : ℚ) : ℝ) - ((tailHi (rLo2 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 43) - tailLo (rHi2 (43 + 1))
        ≤ (((cellHiZ2 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 43)
          ≤ (((tailHiFix (table2RLo.getD 43 0).1
              (table2RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (43 + 1) 0).1
            (table2RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 43) : ℚ) : ℝ) - ((tailLo (rHi2 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_44 :
    max 0 ((((table2CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 44 0 = cellLoZ2 44 := rfl
  have hCH : table2CellHi.getD 44 0 = cellHiZ2 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 44) (rAHi := rHi2 44)
    (rBLo := rLo2 (44 + 1)) (rBHi := rHi2 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 44) - tailHi (rLo2 (44 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 44 0).1 (table2RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (44 + 1))
          ≤ (((tailHiFix (table2RLo.getD (44 + 1) 0).1
              (table2RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 44) : ℚ) : ℝ) - ((tailHi (rLo2 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 44) - tailLo (rHi2 (44 + 1))
        ≤ (((cellHiZ2 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 44)
          ≤ (((tailHiFix (table2RLo.getD 44 0).1
              (table2RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (44 + 1) 0).1
            (table2RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 44) : ℚ) : ℝ) - ((tailLo (rHi2 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_45 :
    max 0 ((((table2CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 45 0 = cellLoZ2 45 := rfl
  have hCH : table2CellHi.getD 45 0 = cellHiZ2 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 45) (rAHi := rHi2 45)
    (rBLo := rLo2 (45 + 1)) (rBHi := rHi2 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 45) - tailHi (rLo2 (45 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 45 0).1 (table2RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (45 + 1))
          ≤ (((tailHiFix (table2RLo.getD (45 + 1) 0).1
              (table2RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 45) : ℚ) : ℝ) - ((tailHi (rLo2 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 45) - tailLo (rHi2 (45 + 1))
        ≤ (((cellHiZ2 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 45)
          ≤ (((tailHiFix (table2RLo.getD 45 0).1
              (table2RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (45 + 1) 0).1
            (table2RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 45) : ℚ) : ℝ) - ((tailLo (rHi2 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_46 :
    max 0 ((((table2CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 46 0 = cellLoZ2 46 := rfl
  have hCH : table2CellHi.getD 46 0 = cellHiZ2 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 46) (rAHi := rHi2 46)
    (rBLo := rLo2 (46 + 1)) (rBHi := rHi2 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 46) - tailHi (rLo2 (46 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 46 0).1 (table2RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (46 + 1))
          ≤ (((tailHiFix (table2RLo.getD (46 + 1) 0).1
              (table2RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 46) : ℚ) : ℝ) - ((tailHi (rLo2 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 46) - tailLo (rHi2 (46 + 1))
        ≤ (((cellHiZ2 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 46)
          ≤ (((tailHiFix (table2RLo.getD 46 0).1
              (table2RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (46 + 1) 0).1
            (table2RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 46) : ℚ) : ℝ) - ((tailLo (rHi2 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_47 :
    max 0 ((((table2CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 47 0 = cellLoZ2 47 := rfl
  have hCH : table2CellHi.getD 47 0 = cellHiZ2 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 47) (rAHi := rHi2 47)
    (rBLo := rLo2 (47 + 1)) (rBHi := rHi2 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 47) - tailHi (rLo2 (47 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 47 0).1 (table2RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (47 + 1))
          ≤ (((tailHiFix (table2RLo.getD (47 + 1) 0).1
              (table2RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 47) : ℚ) : ℝ) - ((tailHi (rLo2 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 47) - tailLo (rHi2 (47 + 1))
        ≤ (((cellHiZ2 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 47)
          ≤ (((tailHiFix (table2RLo.getD 47 0).1
              (table2RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (47 + 1) 0).1
            (table2RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 47) : ℚ) : ℝ) - ((tailLo (rHi2 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_48 :
    max 0 ((((table2CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 48 0 = cellLoZ2 48 := rfl
  have hCH : table2CellHi.getD 48 0 = cellHiZ2 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 48) (rAHi := rHi2 48)
    (rBLo := rLo2 (48 + 1)) (rBHi := rHi2 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 48) - tailHi (rLo2 (48 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 48 0).1 (table2RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (48 + 1))
          ≤ (((tailHiFix (table2RLo.getD (48 + 1) 0).1
              (table2RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 48) : ℚ) : ℝ) - ((tailHi (rLo2 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 48) - tailLo (rHi2 (48 + 1))
        ≤ (((cellHiZ2 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 48)
          ≤ (((tailHiFix (table2RLo.getD 48 0).1
              (table2RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (48 + 1) 0).1
            (table2RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 48) : ℚ) : ℝ) - ((tailLo (rHi2 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_49 :
    max 0 ((((table2CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 49 0 = cellLoZ2 49 := rfl
  have hCH : table2CellHi.getD 49 0 = cellHiZ2 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 49) (rAHi := rHi2 49)
    (rBLo := rLo2 (49 + 1)) (rBHi := rHi2 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 49) - tailHi (rLo2 (49 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 49 0).1 (table2RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (49 + 1))
          ≤ (((tailHiFix (table2RLo.getD (49 + 1) 0).1
              (table2RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 49) : ℚ) : ℝ) - ((tailHi (rLo2 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 49) - tailLo (rHi2 (49 + 1))
        ≤ (((cellHiZ2 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 49)
          ≤ (((tailHiFix (table2RLo.getD 49 0).1
              (table2RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (49 + 1) 0).1
            (table2RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 49) : ℚ) : ℝ) - ((tailLo (rHi2 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_50 :
    max 0 ((((table2CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 50 0 = cellLoZ2 50 := rfl
  have hCH : table2CellHi.getD 50 0 = cellHiZ2 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 50) (rAHi := rHi2 50)
    (rBLo := rLo2 (50 + 1)) (rBHi := rHi2 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 50) - tailHi (rLo2 (50 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 50 0).1 (table2RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (50 + 1))
          ≤ (((tailHiFix (table2RLo.getD (50 + 1) 0).1
              (table2RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 50) : ℚ) : ℝ) - ((tailHi (rLo2 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 50) - tailLo (rHi2 (50 + 1))
        ≤ (((cellHiZ2 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 50)
          ≤ (((tailHiFix (table2RLo.getD 50 0).1
              (table2RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (50 + 1) 0).1
            (table2RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 50) : ℚ) : ℝ) - ((tailLo (rHi2 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_51 :
    max 0 ((((table2CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 51 0 = cellLoZ2 51 := rfl
  have hCH : table2CellHi.getD 51 0 = cellHiZ2 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 51) (rAHi := rHi2 51)
    (rBLo := rLo2 (51 + 1)) (rBHi := rHi2 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 51) - tailHi (rLo2 (51 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 51 0).1 (table2RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (51 + 1))
          ≤ (((tailHiFix (table2RLo.getD (51 + 1) 0).1
              (table2RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 51) : ℚ) : ℝ) - ((tailHi (rLo2 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 51) - tailLo (rHi2 (51 + 1))
        ≤ (((cellHiZ2 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 51)
          ≤ (((tailHiFix (table2RLo.getD 51 0).1
              (table2RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (51 + 1) 0).1
            (table2RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 51) : ℚ) : ℝ) - ((tailLo (rHi2 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_52 :
    max 0 ((((table2CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 52 0 = cellLoZ2 52 := rfl
  have hCH : table2CellHi.getD 52 0 = cellHiZ2 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 52) (rAHi := rHi2 52)
    (rBLo := rLo2 (52 + 1)) (rBHi := rHi2 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 52) - tailHi (rLo2 (52 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 52 0).1 (table2RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (52 + 1))
          ≤ (((tailHiFix (table2RLo.getD (52 + 1) 0).1
              (table2RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 52) : ℚ) : ℝ) - ((tailHi (rLo2 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 52) - tailLo (rHi2 (52 + 1))
        ≤ (((cellHiZ2 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 52)
          ≤ (((tailHiFix (table2RLo.getD 52 0).1
              (table2RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (52 + 1) 0).1
            (table2RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 52) : ℚ) : ℝ) - ((tailLo (rHi2 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_53 :
    max 0 ((((table2CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 53 0 = cellLoZ2 53 := rfl
  have hCH : table2CellHi.getD 53 0 = cellHiZ2 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 53) (rAHi := rHi2 53)
    (rBLo := rLo2 (53 + 1)) (rBHi := rHi2 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 53) - tailHi (rLo2 (53 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 53 0).1 (table2RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (53 + 1))
          ≤ (((tailHiFix (table2RLo.getD (53 + 1) 0).1
              (table2RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 53) : ℚ) : ℝ) - ((tailHi (rLo2 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 53) - tailLo (rHi2 (53 + 1))
        ≤ (((cellHiZ2 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 53)
          ≤ (((tailHiFix (table2RLo.getD 53 0).1
              (table2RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (53 + 1) 0).1
            (table2RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 53) : ℚ) : ℝ) - ((tailLo (rHi2 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_54 :
    max 0 ((((table2CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 54 0 = cellLoZ2 54 := rfl
  have hCH : table2CellHi.getD 54 0 = cellHiZ2 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 54) (rAHi := rHi2 54)
    (rBLo := rLo2 (54 + 1)) (rBHi := rHi2 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 54) - tailHi (rLo2 (54 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 54 0).1 (table2RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (54 + 1))
          ≤ (((tailHiFix (table2RLo.getD (54 + 1) 0).1
              (table2RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 54) : ℚ) : ℝ) - ((tailHi (rLo2 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 54) - tailLo (rHi2 (54 + 1))
        ≤ (((cellHiZ2 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 54)
          ≤ (((tailHiFix (table2RLo.getD 54 0).1
              (table2RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (54 + 1) 0).1
            (table2RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 54) : ℚ) : ℝ) - ((tailLo (rHi2 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_55 :
    max 0 ((((table2CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 55 0 = cellLoZ2 55 := rfl
  have hCH : table2CellHi.getD 55 0 = cellHiZ2 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 55) (rAHi := rHi2 55)
    (rBLo := rLo2 (55 + 1)) (rBHi := rHi2 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 55) - tailHi (rLo2 (55 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 55 0).1 (table2RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (55 + 1))
          ≤ (((tailHiFix (table2RLo.getD (55 + 1) 0).1
              (table2RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 55) : ℚ) : ℝ) - ((tailHi (rLo2 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 55) - tailLo (rHi2 (55 + 1))
        ≤ (((cellHiZ2 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 55)
          ≤ (((tailHiFix (table2RLo.getD 55 0).1
              (table2RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (55 + 1) 0).1
            (table2RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 55) : ℚ) : ℝ) - ((tailLo (rHi2 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_56 :
    max 0 ((((table2CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 56 0 = cellLoZ2 56 := rfl
  have hCH : table2CellHi.getD 56 0 = cellHiZ2 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 56) (rAHi := rHi2 56)
    (rBLo := rLo2 (56 + 1)) (rBHi := rHi2 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 56) - tailHi (rLo2 (56 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 56 0).1 (table2RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (56 + 1))
          ≤ (((tailHiFix (table2RLo.getD (56 + 1) 0).1
              (table2RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 56) : ℚ) : ℝ) - ((tailHi (rLo2 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 56) - tailLo (rHi2 (56 + 1))
        ≤ (((cellHiZ2 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 56)
          ≤ (((tailHiFix (table2RLo.getD 56 0).1
              (table2RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (56 + 1) 0).1
            (table2RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 56) : ℚ) : ℝ) - ((tailLo (rHi2 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_57 :
    max 0 ((((table2CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 57 0 = cellLoZ2 57 := rfl
  have hCH : table2CellHi.getD 57 0 = cellHiZ2 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 57) (rAHi := rHi2 57)
    (rBLo := rLo2 (57 + 1)) (rBHi := rHi2 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 57) - tailHi (rLo2 (57 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 57 0).1 (table2RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (57 + 1))
          ≤ (((tailHiFix (table2RLo.getD (57 + 1) 0).1
              (table2RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 57) : ℚ) : ℝ) - ((tailHi (rLo2 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 57) - tailLo (rHi2 (57 + 1))
        ≤ (((cellHiZ2 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 57)
          ≤ (((tailHiFix (table2RLo.getD 57 0).1
              (table2RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (57 + 1) 0).1
            (table2RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 57) : ℚ) : ℝ) - ((tailLo (rHi2 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_58 :
    max 0 ((((table2CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 58 0 = cellLoZ2 58 := rfl
  have hCH : table2CellHi.getD 58 0 = cellHiZ2 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 58) (rAHi := rHi2 58)
    (rBLo := rLo2 (58 + 1)) (rBHi := rHi2 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 58) - tailHi (rLo2 (58 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 58 0).1 (table2RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (58 + 1))
          ≤ (((tailHiFix (table2RLo.getD (58 + 1) 0).1
              (table2RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 58) : ℚ) : ℝ) - ((tailHi (rLo2 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 58) - tailLo (rHi2 (58 + 1))
        ≤ (((cellHiZ2 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 58)
          ≤ (((tailHiFix (table2RLo.getD 58 0).1
              (table2RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (58 + 1) 0).1
            (table2RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 58) : ℚ) : ℝ) - ((tailLo (rHi2 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_59 :
    max 0 ((((table2CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 59 0 = cellLoZ2 59 := rfl
  have hCH : table2CellHi.getD 59 0 = cellHiZ2 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 59) (rAHi := rHi2 59)
    (rBLo := rLo2 (59 + 1)) (rBHi := rHi2 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 59) - tailHi (rLo2 (59 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 59 0).1 (table2RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (59 + 1))
          ≤ (((tailHiFix (table2RLo.getD (59 + 1) 0).1
              (table2RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 59) : ℚ) : ℝ) - ((tailHi (rLo2 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 59) - tailLo (rHi2 (59 + 1))
        ≤ (((cellHiZ2 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 59)
          ≤ (((tailHiFix (table2RLo.getD 59 0).1
              (table2RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (59 + 1) 0).1
            (table2RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 59) : ℚ) : ℝ) - ((tailLo (rHi2 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_60 :
    max 0 ((((table2CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 60 0 = cellLoZ2 60 := rfl
  have hCH : table2CellHi.getD 60 0 = cellHiZ2 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 60) (rAHi := rHi2 60)
    (rBLo := rLo2 (60 + 1)) (rBHi := rHi2 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 60) - tailHi (rLo2 (60 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 60 0).1 (table2RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (60 + 1))
          ≤ (((tailHiFix (table2RLo.getD (60 + 1) 0).1
              (table2RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 60) : ℚ) : ℝ) - ((tailHi (rLo2 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 60) - tailLo (rHi2 (60 + 1))
        ≤ (((cellHiZ2 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 60)
          ≤ (((tailHiFix (table2RLo.getD 60 0).1
              (table2RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (60 + 1) 0).1
            (table2RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 60) : ℚ) : ℝ) - ((tailLo (rHi2 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_61 :
    max 0 ((((table2CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 61 0 = cellLoZ2 61 := rfl
  have hCH : table2CellHi.getD 61 0 = cellHiZ2 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 61) (rAHi := rHi2 61)
    (rBLo := rLo2 (61 + 1)) (rBHi := rHi2 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 61) - tailHi (rLo2 (61 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 61 0).1 (table2RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (61 + 1))
          ≤ (((tailHiFix (table2RLo.getD (61 + 1) 0).1
              (table2RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 61) : ℚ) : ℝ) - ((tailHi (rLo2 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 61) - tailLo (rHi2 (61 + 1))
        ≤ (((cellHiZ2 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 61)
          ≤ (((tailHiFix (table2RLo.getD 61 0).1
              (table2RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (61 + 1) 0).1
            (table2RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 61) : ℚ) : ℝ) - ((tailLo (rHi2 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_62 :
    max 0 ((((table2CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 62 0 = cellLoZ2 62 := rfl
  have hCH : table2CellHi.getD 62 0 = cellHiZ2 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 62) (rAHi := rHi2 62)
    (rBLo := rLo2 (62 + 1)) (rBHi := rHi2 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 62) - tailHi (rLo2 (62 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 62 0).1 (table2RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (62 + 1))
          ≤ (((tailHiFix (table2RLo.getD (62 + 1) 0).1
              (table2RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 62) : ℚ) : ℝ) - ((tailHi (rLo2 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 62) - tailLo (rHi2 (62 + 1))
        ≤ (((cellHiZ2 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 62)
          ≤ (((tailHiFix (table2RLo.getD 62 0).1
              (table2RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (62 + 1) 0).1
            (table2RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 62) : ℚ) : ℝ) - ((tailLo (rHi2 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 2, cell `k`**: the mass of `{z | θ2 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table2CellLo[k]` / `table2CellHi[k]`. -/
theorem d2_cdf_cell2_63 :
    max 0 ((((table2CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta2 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table2CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table2CellLo.getD 63 0 = cellLoZ2 63 := rfl
  have hCH : table2CellHi.getD 63 0 = cellHiZ2 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
        (by norm_num) (by norm_num) d2_theta2_pos]
  have hALo : ((rLo2 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  have hBLo : ((rLo2 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (70/2973 : ℝ)) (by norm_num) d2_theta2_pos
      d2_theta2_le ?_ ?_
    · norm_num [rLo2, table2RLo, List.getD]
    · unfold rLo2
      norm_num [table2RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)
      ≤ ((rHi2 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta2) (w := (53/2251 : ℝ)) (by norm_num) (by norm_num)
      d2_theta2_ge ?_ ?_
    · norm_num [rHi2, table2RHi, List.getD]
    · unfold rHi2
      norm_num [table2RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta2)
    (by norm_num) (by norm_num) d2_theta2_pos
    (rALo := rLo2 63) (rAHi := rHi2 63)
    (rBLo := rLo2 (63 + 1)) (rBHi := rHi2 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo2, table2RLo, List.getD])
    (by norm_num [rLo2, table2RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ2 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi2 63) - tailHi (rLo2 (63 + 1)) := by
      have h1 : (((tailLoFix (table2RHi.getD 63 0).1 (table2RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi2 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo2 (63 + 1))
          ≤ (((tailHiFix (table2RLo.getD (63 + 1) 0).1
              (table2RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ2 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi2 63) : ℚ) : ℝ) - ((tailHi (rLo2 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta2)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta2_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo2 63) - tailLo (rHi2 (63 + 1))
        ≤ (((cellHiZ2 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo2 63)
          ≤ (((tailHiFix (table2RLo.getD 63 0).1
              (table2RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table2RHi.getD (63 + 1) 0).1
            (table2RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi2 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ2]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo2 63) : ℚ) : ℝ) - ((tailLo (rHi2 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ2 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table2_cellHi_sum_eq :
    table2CellHi.sum = 10000000230537962481496239446196761772931 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table2_cellLo_sum_eq :
    table2CellLo.sum = 9999999769462037518503756553803238227068 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table2_cellLo_clamped_sum_eq :
    (table2CellLo.map (fun x => max 0 x)).sum = 9999999769462037518503756553808123405884 := by decide

end SteinGate
