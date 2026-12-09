/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-3 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 3 are bracketed by `D2CDFTable3`.

## Roadmap

- ✔ `d2_theta3_ge`, `d2_theta3_le`, `d2_theta3_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell3_0 … d2_cdf_cell3_63` — the 64 cell bounds.
- ✔ `table3_cellHi_sum_eq`, `table3_cellLo_sum_eq`,
  `table3_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable3

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 3 -/

/-- `152/4207 ≤ d2_theta3`. -/
theorem d2_theta3_ge : (152/4207 : ℝ) ≤ d2_theta3 := by
  have hb := d2_eigenvalues₀_bracket (3 : Fin 12)
  change (d2_bracketLo (3 : Fin 12) : ℝ) ≤ d2_theta3 ∧
    d2_theta3 ≤ (d2_bracketHi (3 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta3 ≤ 31/858`. -/
theorem d2_theta3_le : d2_theta3 ≤ (31/858 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (3 : Fin 12)
  change (d2_bracketLo (3 : Fin 12) : ℝ) ≤ d2_theta3 ∧
    d2_theta3 ≤ (d2_bracketHi (3 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta3 > 0`. -/
theorem d2_theta3_pos : 0 < d2_theta3 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 152/4207) d2_theta3_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo3 k = p/q` for the lower boundary bracket `(p, q) = table3RLo[k]`. -/
def rLo3 (k : ℕ) : ℚ :=
  ((table3RLo.getD k 0).1 : ℚ) / ((table3RLo.getD k 0).2 : ℚ)

/-- `rHi3 k = p/q` for the upper boundary bracket `(p, q) = table3RHi[k]`. -/
def rHi3 (k : ℕ) : ℚ :=
  ((table3RHi.getD k 0).1 : ℚ) / ((table3RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ3 (k : ℕ) : ℤ :=
  (tailLoFix (table3RHi.getD k 0).1 (table3RHi.getD k 0).2).lo
    - (tailHiFix (table3RLo.getD (k+1) 0).1 (table3RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ3 (k : ℕ) : ℤ :=
  (tailHiFix (table3RLo.getD k 0).1 (table3RLo.getD k 0).2).hi
    - (tailLoFix (table3RHi.getD (k+1) 0).1 (table3RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_0 :
    max 0 ((((table3CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 0 0 = cellLoZ3 0 := rfl
  have hCH : table3CellHi.getD 0 0 = cellHiZ3 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 0) (rAHi := rHi3 0)
    (rBLo := rLo3 (0 + 1)) (rBHi := rHi3 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 0) - tailHi (rLo3 (0 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 0 0).1 (table3RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (0 + 1))
          ≤ (((tailHiFix (table3RLo.getD (0 + 1) 0).1
              (table3RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 0) : ℚ) : ℝ) - ((tailHi (rLo3 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 0) - tailLo (rHi3 (0 + 1))
        ≤ (((cellHiZ3 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 0)
          ≤ (((tailHiFix (table3RLo.getD 0 0).1
              (table3RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (0 + 1) 0).1
            (table3RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 0) : ℚ) : ℝ) - ((tailLo (rHi3 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_1 :
    max 0 ((((table3CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 1 0 = cellLoZ3 1 := rfl
  have hCH : table3CellHi.getD 1 0 = cellHiZ3 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 1) (rAHi := rHi3 1)
    (rBLo := rLo3 (1 + 1)) (rBHi := rHi3 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 1) - tailHi (rLo3 (1 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 1 0).1 (table3RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (1 + 1))
          ≤ (((tailHiFix (table3RLo.getD (1 + 1) 0).1
              (table3RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 1) : ℚ) : ℝ) - ((tailHi (rLo3 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 1) - tailLo (rHi3 (1 + 1))
        ≤ (((cellHiZ3 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 1)
          ≤ (((tailHiFix (table3RLo.getD 1 0).1
              (table3RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (1 + 1) 0).1
            (table3RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 1) : ℚ) : ℝ) - ((tailLo (rHi3 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_2 :
    max 0 ((((table3CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 2 0 = cellLoZ3 2 := rfl
  have hCH : table3CellHi.getD 2 0 = cellHiZ3 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 2) (rAHi := rHi3 2)
    (rBLo := rLo3 (2 + 1)) (rBHi := rHi3 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 2) - tailHi (rLo3 (2 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 2 0).1 (table3RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (2 + 1))
          ≤ (((tailHiFix (table3RLo.getD (2 + 1) 0).1
              (table3RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 2) : ℚ) : ℝ) - ((tailHi (rLo3 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 2) - tailLo (rHi3 (2 + 1))
        ≤ (((cellHiZ3 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 2)
          ≤ (((tailHiFix (table3RLo.getD 2 0).1
              (table3RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (2 + 1) 0).1
            (table3RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 2) : ℚ) : ℝ) - ((tailLo (rHi3 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_3 :
    max 0 ((((table3CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 3 0 = cellLoZ3 3 := rfl
  have hCH : table3CellHi.getD 3 0 = cellHiZ3 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 3) (rAHi := rHi3 3)
    (rBLo := rLo3 (3 + 1)) (rBHi := rHi3 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 3) - tailHi (rLo3 (3 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 3 0).1 (table3RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (3 + 1))
          ≤ (((tailHiFix (table3RLo.getD (3 + 1) 0).1
              (table3RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 3) : ℚ) : ℝ) - ((tailHi (rLo3 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 3) - tailLo (rHi3 (3 + 1))
        ≤ (((cellHiZ3 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 3)
          ≤ (((tailHiFix (table3RLo.getD 3 0).1
              (table3RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (3 + 1) 0).1
            (table3RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 3) : ℚ) : ℝ) - ((tailLo (rHi3 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_4 :
    max 0 ((((table3CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 4 0 = cellLoZ3 4 := rfl
  have hCH : table3CellHi.getD 4 0 = cellHiZ3 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 4) (rAHi := rHi3 4)
    (rBLo := rLo3 (4 + 1)) (rBHi := rHi3 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 4) - tailHi (rLo3 (4 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 4 0).1 (table3RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (4 + 1))
          ≤ (((tailHiFix (table3RLo.getD (4 + 1) 0).1
              (table3RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 4) : ℚ) : ℝ) - ((tailHi (rLo3 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 4) - tailLo (rHi3 (4 + 1))
        ≤ (((cellHiZ3 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 4)
          ≤ (((tailHiFix (table3RLo.getD 4 0).1
              (table3RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (4 + 1) 0).1
            (table3RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 4) : ℚ) : ℝ) - ((tailLo (rHi3 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_5 :
    max 0 ((((table3CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 5 0 = cellLoZ3 5 := rfl
  have hCH : table3CellHi.getD 5 0 = cellHiZ3 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 5) (rAHi := rHi3 5)
    (rBLo := rLo3 (5 + 1)) (rBHi := rHi3 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 5) - tailHi (rLo3 (5 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 5 0).1 (table3RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (5 + 1))
          ≤ (((tailHiFix (table3RLo.getD (5 + 1) 0).1
              (table3RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 5) : ℚ) : ℝ) - ((tailHi (rLo3 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 5) - tailLo (rHi3 (5 + 1))
        ≤ (((cellHiZ3 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 5)
          ≤ (((tailHiFix (table3RLo.getD 5 0).1
              (table3RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (5 + 1) 0).1
            (table3RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 5) : ℚ) : ℝ) - ((tailLo (rHi3 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_6 :
    max 0 ((((table3CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 6 0 = cellLoZ3 6 := rfl
  have hCH : table3CellHi.getD 6 0 = cellHiZ3 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 6) (rAHi := rHi3 6)
    (rBLo := rLo3 (6 + 1)) (rBHi := rHi3 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 6) - tailHi (rLo3 (6 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 6 0).1 (table3RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (6 + 1))
          ≤ (((tailHiFix (table3RLo.getD (6 + 1) 0).1
              (table3RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 6) : ℚ) : ℝ) - ((tailHi (rLo3 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 6) - tailLo (rHi3 (6 + 1))
        ≤ (((cellHiZ3 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 6)
          ≤ (((tailHiFix (table3RLo.getD 6 0).1
              (table3RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (6 + 1) 0).1
            (table3RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 6) : ℚ) : ℝ) - ((tailLo (rHi3 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_7 :
    max 0 ((((table3CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 7 0 = cellLoZ3 7 := rfl
  have hCH : table3CellHi.getD 7 0 = cellHiZ3 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 7) (rAHi := rHi3 7)
    (rBLo := rLo3 (7 + 1)) (rBHi := rHi3 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 7) - tailHi (rLo3 (7 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 7 0).1 (table3RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (7 + 1))
          ≤ (((tailHiFix (table3RLo.getD (7 + 1) 0).1
              (table3RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 7) : ℚ) : ℝ) - ((tailHi (rLo3 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 7) - tailLo (rHi3 (7 + 1))
        ≤ (((cellHiZ3 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 7)
          ≤ (((tailHiFix (table3RLo.getD 7 0).1
              (table3RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (7 + 1) 0).1
            (table3RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 7) : ℚ) : ℝ) - ((tailLo (rHi3 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_8 :
    max 0 ((((table3CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 8 0 = cellLoZ3 8 := rfl
  have hCH : table3CellHi.getD 8 0 = cellHiZ3 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 8) (rAHi := rHi3 8)
    (rBLo := rLo3 (8 + 1)) (rBHi := rHi3 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 8) - tailHi (rLo3 (8 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 8 0).1 (table3RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (8 + 1))
          ≤ (((tailHiFix (table3RLo.getD (8 + 1) 0).1
              (table3RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 8) : ℚ) : ℝ) - ((tailHi (rLo3 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 8) - tailLo (rHi3 (8 + 1))
        ≤ (((cellHiZ3 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 8)
          ≤ (((tailHiFix (table3RLo.getD 8 0).1
              (table3RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (8 + 1) 0).1
            (table3RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 8) : ℚ) : ℝ) - ((tailLo (rHi3 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_9 :
    max 0 ((((table3CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 9 0 = cellLoZ3 9 := rfl
  have hCH : table3CellHi.getD 9 0 = cellHiZ3 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 9) (rAHi := rHi3 9)
    (rBLo := rLo3 (9 + 1)) (rBHi := rHi3 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 9) - tailHi (rLo3 (9 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 9 0).1 (table3RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (9 + 1))
          ≤ (((tailHiFix (table3RLo.getD (9 + 1) 0).1
              (table3RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 9) : ℚ) : ℝ) - ((tailHi (rLo3 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 9) - tailLo (rHi3 (9 + 1))
        ≤ (((cellHiZ3 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 9)
          ≤ (((tailHiFix (table3RLo.getD 9 0).1
              (table3RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (9 + 1) 0).1
            (table3RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 9) : ℚ) : ℝ) - ((tailLo (rHi3 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_10 :
    max 0 ((((table3CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 10 0 = cellLoZ3 10 := rfl
  have hCH : table3CellHi.getD 10 0 = cellHiZ3 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 10) (rAHi := rHi3 10)
    (rBLo := rLo3 (10 + 1)) (rBHi := rHi3 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 10) - tailHi (rLo3 (10 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 10 0).1 (table3RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (10 + 1))
          ≤ (((tailHiFix (table3RLo.getD (10 + 1) 0).1
              (table3RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 10) : ℚ) : ℝ) - ((tailHi (rLo3 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 10) - tailLo (rHi3 (10 + 1))
        ≤ (((cellHiZ3 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 10)
          ≤ (((tailHiFix (table3RLo.getD 10 0).1
              (table3RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (10 + 1) 0).1
            (table3RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 10) : ℚ) : ℝ) - ((tailLo (rHi3 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_11 :
    max 0 ((((table3CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 11 0 = cellLoZ3 11 := rfl
  have hCH : table3CellHi.getD 11 0 = cellHiZ3 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 11) (rAHi := rHi3 11)
    (rBLo := rLo3 (11 + 1)) (rBHi := rHi3 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 11) - tailHi (rLo3 (11 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 11 0).1 (table3RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (11 + 1))
          ≤ (((tailHiFix (table3RLo.getD (11 + 1) 0).1
              (table3RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 11) : ℚ) : ℝ) - ((tailHi (rLo3 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 11) - tailLo (rHi3 (11 + 1))
        ≤ (((cellHiZ3 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 11)
          ≤ (((tailHiFix (table3RLo.getD 11 0).1
              (table3RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (11 + 1) 0).1
            (table3RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 11) : ℚ) : ℝ) - ((tailLo (rHi3 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_12 :
    max 0 ((((table3CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 12 0 = cellLoZ3 12 := rfl
  have hCH : table3CellHi.getD 12 0 = cellHiZ3 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 12) (rAHi := rHi3 12)
    (rBLo := rLo3 (12 + 1)) (rBHi := rHi3 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 12) - tailHi (rLo3 (12 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 12 0).1 (table3RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (12 + 1))
          ≤ (((tailHiFix (table3RLo.getD (12 + 1) 0).1
              (table3RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 12) : ℚ) : ℝ) - ((tailHi (rLo3 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 12) - tailLo (rHi3 (12 + 1))
        ≤ (((cellHiZ3 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 12)
          ≤ (((tailHiFix (table3RLo.getD 12 0).1
              (table3RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (12 + 1) 0).1
            (table3RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 12) : ℚ) : ℝ) - ((tailLo (rHi3 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_13 :
    max 0 ((((table3CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 13 0 = cellLoZ3 13 := rfl
  have hCH : table3CellHi.getD 13 0 = cellHiZ3 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 13) (rAHi := rHi3 13)
    (rBLo := rLo3 (13 + 1)) (rBHi := rHi3 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 13) - tailHi (rLo3 (13 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 13 0).1 (table3RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (13 + 1))
          ≤ (((tailHiFix (table3RLo.getD (13 + 1) 0).1
              (table3RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 13) : ℚ) : ℝ) - ((tailHi (rLo3 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 13) - tailLo (rHi3 (13 + 1))
        ≤ (((cellHiZ3 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 13)
          ≤ (((tailHiFix (table3RLo.getD 13 0).1
              (table3RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (13 + 1) 0).1
            (table3RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 13) : ℚ) : ℝ) - ((tailLo (rHi3 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_14 :
    max 0 ((((table3CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 14 0 = cellLoZ3 14 := rfl
  have hCH : table3CellHi.getD 14 0 = cellHiZ3 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 14) (rAHi := rHi3 14)
    (rBLo := rLo3 (14 + 1)) (rBHi := rHi3 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 14) - tailHi (rLo3 (14 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 14 0).1 (table3RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (14 + 1))
          ≤ (((tailHiFix (table3RLo.getD (14 + 1) 0).1
              (table3RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 14) : ℚ) : ℝ) - ((tailHi (rLo3 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 14) - tailLo (rHi3 (14 + 1))
        ≤ (((cellHiZ3 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 14)
          ≤ (((tailHiFix (table3RLo.getD 14 0).1
              (table3RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (14 + 1) 0).1
            (table3RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 14) : ℚ) : ℝ) - ((tailLo (rHi3 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_15 :
    max 0 ((((table3CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 15 0 = cellLoZ3 15 := rfl
  have hCH : table3CellHi.getD 15 0 = cellHiZ3 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 15) (rAHi := rHi3 15)
    (rBLo := rLo3 (15 + 1)) (rBHi := rHi3 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 15) - tailHi (rLo3 (15 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 15 0).1 (table3RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (15 + 1))
          ≤ (((tailHiFix (table3RLo.getD (15 + 1) 0).1
              (table3RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 15) : ℚ) : ℝ) - ((tailHi (rLo3 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 15) - tailLo (rHi3 (15 + 1))
        ≤ (((cellHiZ3 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 15)
          ≤ (((tailHiFix (table3RLo.getD 15 0).1
              (table3RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (15 + 1) 0).1
            (table3RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 15) : ℚ) : ℝ) - ((tailLo (rHi3 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_16 :
    max 0 ((((table3CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 16 0 = cellLoZ3 16 := rfl
  have hCH : table3CellHi.getD 16 0 = cellHiZ3 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 16) (rAHi := rHi3 16)
    (rBLo := rLo3 (16 + 1)) (rBHi := rHi3 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 16) - tailHi (rLo3 (16 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 16 0).1 (table3RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (16 + 1))
          ≤ (((tailHiFix (table3RLo.getD (16 + 1) 0).1
              (table3RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 16) : ℚ) : ℝ) - ((tailHi (rLo3 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 16) - tailLo (rHi3 (16 + 1))
        ≤ (((cellHiZ3 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 16)
          ≤ (((tailHiFix (table3RLo.getD 16 0).1
              (table3RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (16 + 1) 0).1
            (table3RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 16) : ℚ) : ℝ) - ((tailLo (rHi3 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_17 :
    max 0 ((((table3CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 17 0 = cellLoZ3 17 := rfl
  have hCH : table3CellHi.getD 17 0 = cellHiZ3 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 17) (rAHi := rHi3 17)
    (rBLo := rLo3 (17 + 1)) (rBHi := rHi3 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 17) - tailHi (rLo3 (17 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 17 0).1 (table3RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (17 + 1))
          ≤ (((tailHiFix (table3RLo.getD (17 + 1) 0).1
              (table3RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 17) : ℚ) : ℝ) - ((tailHi (rLo3 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 17) - tailLo (rHi3 (17 + 1))
        ≤ (((cellHiZ3 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 17)
          ≤ (((tailHiFix (table3RLo.getD 17 0).1
              (table3RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (17 + 1) 0).1
            (table3RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 17) : ℚ) : ℝ) - ((tailLo (rHi3 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_18 :
    max 0 ((((table3CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 18 0 = cellLoZ3 18 := rfl
  have hCH : table3CellHi.getD 18 0 = cellHiZ3 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 18) (rAHi := rHi3 18)
    (rBLo := rLo3 (18 + 1)) (rBHi := rHi3 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 18) - tailHi (rLo3 (18 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 18 0).1 (table3RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (18 + 1))
          ≤ (((tailHiFix (table3RLo.getD (18 + 1) 0).1
              (table3RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 18) : ℚ) : ℝ) - ((tailHi (rLo3 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 18) - tailLo (rHi3 (18 + 1))
        ≤ (((cellHiZ3 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 18)
          ≤ (((tailHiFix (table3RLo.getD 18 0).1
              (table3RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (18 + 1) 0).1
            (table3RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 18) : ℚ) : ℝ) - ((tailLo (rHi3 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_19 :
    max 0 ((((table3CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 19 0 = cellLoZ3 19 := rfl
  have hCH : table3CellHi.getD 19 0 = cellHiZ3 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 19) (rAHi := rHi3 19)
    (rBLo := rLo3 (19 + 1)) (rBHi := rHi3 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 19) - tailHi (rLo3 (19 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 19 0).1 (table3RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (19 + 1))
          ≤ (((tailHiFix (table3RLo.getD (19 + 1) 0).1
              (table3RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 19) : ℚ) : ℝ) - ((tailHi (rLo3 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 19) - tailLo (rHi3 (19 + 1))
        ≤ (((cellHiZ3 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 19)
          ≤ (((tailHiFix (table3RLo.getD 19 0).1
              (table3RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (19 + 1) 0).1
            (table3RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 19) : ℚ) : ℝ) - ((tailLo (rHi3 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_20 :
    max 0 ((((table3CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 20 0 = cellLoZ3 20 := rfl
  have hCH : table3CellHi.getD 20 0 = cellHiZ3 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 20) (rAHi := rHi3 20)
    (rBLo := rLo3 (20 + 1)) (rBHi := rHi3 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 20) - tailHi (rLo3 (20 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 20 0).1 (table3RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (20 + 1))
          ≤ (((tailHiFix (table3RLo.getD (20 + 1) 0).1
              (table3RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 20) : ℚ) : ℝ) - ((tailHi (rLo3 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 20) - tailLo (rHi3 (20 + 1))
        ≤ (((cellHiZ3 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 20)
          ≤ (((tailHiFix (table3RLo.getD 20 0).1
              (table3RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (20 + 1) 0).1
            (table3RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 20) : ℚ) : ℝ) - ((tailLo (rHi3 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_21 :
    max 0 ((((table3CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 21 0 = cellLoZ3 21 := rfl
  have hCH : table3CellHi.getD 21 0 = cellHiZ3 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 21) (rAHi := rHi3 21)
    (rBLo := rLo3 (21 + 1)) (rBHi := rHi3 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 21) - tailHi (rLo3 (21 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 21 0).1 (table3RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (21 + 1))
          ≤ (((tailHiFix (table3RLo.getD (21 + 1) 0).1
              (table3RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 21) : ℚ) : ℝ) - ((tailHi (rLo3 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 21) - tailLo (rHi3 (21 + 1))
        ≤ (((cellHiZ3 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 21)
          ≤ (((tailHiFix (table3RLo.getD 21 0).1
              (table3RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (21 + 1) 0).1
            (table3RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 21) : ℚ) : ℝ) - ((tailLo (rHi3 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_22 :
    max 0 ((((table3CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 22 0 = cellLoZ3 22 := rfl
  have hCH : table3CellHi.getD 22 0 = cellHiZ3 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 22) (rAHi := rHi3 22)
    (rBLo := rLo3 (22 + 1)) (rBHi := rHi3 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 22) - tailHi (rLo3 (22 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 22 0).1 (table3RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (22 + 1))
          ≤ (((tailHiFix (table3RLo.getD (22 + 1) 0).1
              (table3RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 22) : ℚ) : ℝ) - ((tailHi (rLo3 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 22) - tailLo (rHi3 (22 + 1))
        ≤ (((cellHiZ3 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 22)
          ≤ (((tailHiFix (table3RLo.getD 22 0).1
              (table3RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (22 + 1) 0).1
            (table3RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 22) : ℚ) : ℝ) - ((tailLo (rHi3 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_23 :
    max 0 ((((table3CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 23 0 = cellLoZ3 23 := rfl
  have hCH : table3CellHi.getD 23 0 = cellHiZ3 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 23) (rAHi := rHi3 23)
    (rBLo := rLo3 (23 + 1)) (rBHi := rHi3 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 23) - tailHi (rLo3 (23 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 23 0).1 (table3RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (23 + 1))
          ≤ (((tailHiFix (table3RLo.getD (23 + 1) 0).1
              (table3RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 23) : ℚ) : ℝ) - ((tailHi (rLo3 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 23) - tailLo (rHi3 (23 + 1))
        ≤ (((cellHiZ3 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 23)
          ≤ (((tailHiFix (table3RLo.getD 23 0).1
              (table3RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (23 + 1) 0).1
            (table3RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 23) : ℚ) : ℝ) - ((tailLo (rHi3 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_24 :
    max 0 ((((table3CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 24 0 = cellLoZ3 24 := rfl
  have hCH : table3CellHi.getD 24 0 = cellHiZ3 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 24) (rAHi := rHi3 24)
    (rBLo := rLo3 (24 + 1)) (rBHi := rHi3 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 24) - tailHi (rLo3 (24 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 24 0).1 (table3RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (24 + 1))
          ≤ (((tailHiFix (table3RLo.getD (24 + 1) 0).1
              (table3RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 24) : ℚ) : ℝ) - ((tailHi (rLo3 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 24) - tailLo (rHi3 (24 + 1))
        ≤ (((cellHiZ3 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 24)
          ≤ (((tailHiFix (table3RLo.getD 24 0).1
              (table3RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (24 + 1) 0).1
            (table3RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 24) : ℚ) : ℝ) - ((tailLo (rHi3 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_25 :
    max 0 ((((table3CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 25 0 = cellLoZ3 25 := rfl
  have hCH : table3CellHi.getD 25 0 = cellHiZ3 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 25) (rAHi := rHi3 25)
    (rBLo := rLo3 (25 + 1)) (rBHi := rHi3 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 25) - tailHi (rLo3 (25 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 25 0).1 (table3RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (25 + 1))
          ≤ (((tailHiFix (table3RLo.getD (25 + 1) 0).1
              (table3RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 25) : ℚ) : ℝ) - ((tailHi (rLo3 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 25) - tailLo (rHi3 (25 + 1))
        ≤ (((cellHiZ3 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 25)
          ≤ (((tailHiFix (table3RLo.getD 25 0).1
              (table3RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (25 + 1) 0).1
            (table3RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 25) : ℚ) : ℝ) - ((tailLo (rHi3 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_26 :
    max 0 ((((table3CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 26 0 = cellLoZ3 26 := rfl
  have hCH : table3CellHi.getD 26 0 = cellHiZ3 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 26) (rAHi := rHi3 26)
    (rBLo := rLo3 (26 + 1)) (rBHi := rHi3 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 26) - tailHi (rLo3 (26 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 26 0).1 (table3RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (26 + 1))
          ≤ (((tailHiFix (table3RLo.getD (26 + 1) 0).1
              (table3RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 26) : ℚ) : ℝ) - ((tailHi (rLo3 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 26) - tailLo (rHi3 (26 + 1))
        ≤ (((cellHiZ3 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 26)
          ≤ (((tailHiFix (table3RLo.getD 26 0).1
              (table3RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (26 + 1) 0).1
            (table3RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 26) : ℚ) : ℝ) - ((tailLo (rHi3 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_27 :
    max 0 ((((table3CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 27 0 = cellLoZ3 27 := rfl
  have hCH : table3CellHi.getD 27 0 = cellHiZ3 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 27) (rAHi := rHi3 27)
    (rBLo := rLo3 (27 + 1)) (rBHi := rHi3 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 27) - tailHi (rLo3 (27 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 27 0).1 (table3RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (27 + 1))
          ≤ (((tailHiFix (table3RLo.getD (27 + 1) 0).1
              (table3RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 27) : ℚ) : ℝ) - ((tailHi (rLo3 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 27) - tailLo (rHi3 (27 + 1))
        ≤ (((cellHiZ3 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 27)
          ≤ (((tailHiFix (table3RLo.getD 27 0).1
              (table3RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (27 + 1) 0).1
            (table3RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 27) : ℚ) : ℝ) - ((tailLo (rHi3 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_28 :
    max 0 ((((table3CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 28 0 = cellLoZ3 28 := rfl
  have hCH : table3CellHi.getD 28 0 = cellHiZ3 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 28) (rAHi := rHi3 28)
    (rBLo := rLo3 (28 + 1)) (rBHi := rHi3 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 28) - tailHi (rLo3 (28 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 28 0).1 (table3RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (28 + 1))
          ≤ (((tailHiFix (table3RLo.getD (28 + 1) 0).1
              (table3RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 28) : ℚ) : ℝ) - ((tailHi (rLo3 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 28) - tailLo (rHi3 (28 + 1))
        ≤ (((cellHiZ3 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 28)
          ≤ (((tailHiFix (table3RLo.getD 28 0).1
              (table3RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (28 + 1) 0).1
            (table3RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 28) : ℚ) : ℝ) - ((tailLo (rHi3 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_29 :
    max 0 ((((table3CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 29 0 = cellLoZ3 29 := rfl
  have hCH : table3CellHi.getD 29 0 = cellHiZ3 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 29) (rAHi := rHi3 29)
    (rBLo := rLo3 (29 + 1)) (rBHi := rHi3 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 29) - tailHi (rLo3 (29 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 29 0).1 (table3RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (29 + 1))
          ≤ (((tailHiFix (table3RLo.getD (29 + 1) 0).1
              (table3RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 29) : ℚ) : ℝ) - ((tailHi (rLo3 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 29) - tailLo (rHi3 (29 + 1))
        ≤ (((cellHiZ3 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 29)
          ≤ (((tailHiFix (table3RLo.getD 29 0).1
              (table3RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (29 + 1) 0).1
            (table3RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 29) : ℚ) : ℝ) - ((tailLo (rHi3 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_30 :
    max 0 ((((table3CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 30 0 = cellLoZ3 30 := rfl
  have hCH : table3CellHi.getD 30 0 = cellHiZ3 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 30) (rAHi := rHi3 30)
    (rBLo := rLo3 (30 + 1)) (rBHi := rHi3 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 30) - tailHi (rLo3 (30 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 30 0).1 (table3RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (30 + 1))
          ≤ (((tailHiFix (table3RLo.getD (30 + 1) 0).1
              (table3RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 30) : ℚ) : ℝ) - ((tailHi (rLo3 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 30) - tailLo (rHi3 (30 + 1))
        ≤ (((cellHiZ3 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 30)
          ≤ (((tailHiFix (table3RLo.getD 30 0).1
              (table3RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (30 + 1) 0).1
            (table3RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 30) : ℚ) : ℝ) - ((tailLo (rHi3 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_31 :
    max 0 ((((table3CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 31 0 = cellLoZ3 31 := rfl
  have hCH : table3CellHi.getD 31 0 = cellHiZ3 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 31) (rAHi := rHi3 31)
    (rBLo := rLo3 (31 + 1)) (rBHi := rHi3 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 31) - tailHi (rLo3 (31 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 31 0).1 (table3RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (31 + 1))
          ≤ (((tailHiFix (table3RLo.getD (31 + 1) 0).1
              (table3RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 31) : ℚ) : ℝ) - ((tailHi (rLo3 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 31) - tailLo (rHi3 (31 + 1))
        ≤ (((cellHiZ3 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 31)
          ≤ (((tailHiFix (table3RLo.getD 31 0).1
              (table3RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (31 + 1) 0).1
            (table3RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 31) : ℚ) : ℝ) - ((tailLo (rHi3 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_32 :
    max 0 ((((table3CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 32 0 = cellLoZ3 32 := rfl
  have hCH : table3CellHi.getD 32 0 = cellHiZ3 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 32) (rAHi := rHi3 32)
    (rBLo := rLo3 (32 + 1)) (rBHi := rHi3 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 32) - tailHi (rLo3 (32 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 32 0).1 (table3RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (32 + 1))
          ≤ (((tailHiFix (table3RLo.getD (32 + 1) 0).1
              (table3RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 32) : ℚ) : ℝ) - ((tailHi (rLo3 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 32) - tailLo (rHi3 (32 + 1))
        ≤ (((cellHiZ3 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 32)
          ≤ (((tailHiFix (table3RLo.getD 32 0).1
              (table3RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (32 + 1) 0).1
            (table3RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 32) : ℚ) : ℝ) - ((tailLo (rHi3 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_33 :
    max 0 ((((table3CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 33 0 = cellLoZ3 33 := rfl
  have hCH : table3CellHi.getD 33 0 = cellHiZ3 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 33) (rAHi := rHi3 33)
    (rBLo := rLo3 (33 + 1)) (rBHi := rHi3 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 33) - tailHi (rLo3 (33 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 33 0).1 (table3RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (33 + 1))
          ≤ (((tailHiFix (table3RLo.getD (33 + 1) 0).1
              (table3RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 33) : ℚ) : ℝ) - ((tailHi (rLo3 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 33) - tailLo (rHi3 (33 + 1))
        ≤ (((cellHiZ3 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 33)
          ≤ (((tailHiFix (table3RLo.getD 33 0).1
              (table3RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (33 + 1) 0).1
            (table3RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 33) : ℚ) : ℝ) - ((tailLo (rHi3 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_34 :
    max 0 ((((table3CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 34 0 = cellLoZ3 34 := rfl
  have hCH : table3CellHi.getD 34 0 = cellHiZ3 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 34) (rAHi := rHi3 34)
    (rBLo := rLo3 (34 + 1)) (rBHi := rHi3 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 34) - tailHi (rLo3 (34 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 34 0).1 (table3RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (34 + 1))
          ≤ (((tailHiFix (table3RLo.getD (34 + 1) 0).1
              (table3RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 34) : ℚ) : ℝ) - ((tailHi (rLo3 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 34) - tailLo (rHi3 (34 + 1))
        ≤ (((cellHiZ3 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 34)
          ≤ (((tailHiFix (table3RLo.getD 34 0).1
              (table3RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (34 + 1) 0).1
            (table3RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 34) : ℚ) : ℝ) - ((tailLo (rHi3 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_35 :
    max 0 ((((table3CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 35 0 = cellLoZ3 35 := rfl
  have hCH : table3CellHi.getD 35 0 = cellHiZ3 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 35) (rAHi := rHi3 35)
    (rBLo := rLo3 (35 + 1)) (rBHi := rHi3 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 35) - tailHi (rLo3 (35 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 35 0).1 (table3RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (35 + 1))
          ≤ (((tailHiFix (table3RLo.getD (35 + 1) 0).1
              (table3RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 35) : ℚ) : ℝ) - ((tailHi (rLo3 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 35) - tailLo (rHi3 (35 + 1))
        ≤ (((cellHiZ3 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 35)
          ≤ (((tailHiFix (table3RLo.getD 35 0).1
              (table3RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (35 + 1) 0).1
            (table3RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 35) : ℚ) : ℝ) - ((tailLo (rHi3 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_36 :
    max 0 ((((table3CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 36 0 = cellLoZ3 36 := rfl
  have hCH : table3CellHi.getD 36 0 = cellHiZ3 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 36) (rAHi := rHi3 36)
    (rBLo := rLo3 (36 + 1)) (rBHi := rHi3 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 36) - tailHi (rLo3 (36 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 36 0).1 (table3RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (36 + 1))
          ≤ (((tailHiFix (table3RLo.getD (36 + 1) 0).1
              (table3RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 36) : ℚ) : ℝ) - ((tailHi (rLo3 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 36) - tailLo (rHi3 (36 + 1))
        ≤ (((cellHiZ3 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 36)
          ≤ (((tailHiFix (table3RLo.getD 36 0).1
              (table3RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (36 + 1) 0).1
            (table3RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 36) : ℚ) : ℝ) - ((tailLo (rHi3 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_37 :
    max 0 ((((table3CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 37 0 = cellLoZ3 37 := rfl
  have hCH : table3CellHi.getD 37 0 = cellHiZ3 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 37) (rAHi := rHi3 37)
    (rBLo := rLo3 (37 + 1)) (rBHi := rHi3 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 37) - tailHi (rLo3 (37 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 37 0).1 (table3RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (37 + 1))
          ≤ (((tailHiFix (table3RLo.getD (37 + 1) 0).1
              (table3RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 37) : ℚ) : ℝ) - ((tailHi (rLo3 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 37) - tailLo (rHi3 (37 + 1))
        ≤ (((cellHiZ3 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 37)
          ≤ (((tailHiFix (table3RLo.getD 37 0).1
              (table3RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (37 + 1) 0).1
            (table3RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 37) : ℚ) : ℝ) - ((tailLo (rHi3 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_38 :
    max 0 ((((table3CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 38 0 = cellLoZ3 38 := rfl
  have hCH : table3CellHi.getD 38 0 = cellHiZ3 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 38) (rAHi := rHi3 38)
    (rBLo := rLo3 (38 + 1)) (rBHi := rHi3 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 38) - tailHi (rLo3 (38 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 38 0).1 (table3RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (38 + 1))
          ≤ (((tailHiFix (table3RLo.getD (38 + 1) 0).1
              (table3RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 38) : ℚ) : ℝ) - ((tailHi (rLo3 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 38) - tailLo (rHi3 (38 + 1))
        ≤ (((cellHiZ3 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 38)
          ≤ (((tailHiFix (table3RLo.getD 38 0).1
              (table3RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (38 + 1) 0).1
            (table3RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 38) : ℚ) : ℝ) - ((tailLo (rHi3 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_39 :
    max 0 ((((table3CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 39 0 = cellLoZ3 39 := rfl
  have hCH : table3CellHi.getD 39 0 = cellHiZ3 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 39) (rAHi := rHi3 39)
    (rBLo := rLo3 (39 + 1)) (rBHi := rHi3 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 39) - tailHi (rLo3 (39 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 39 0).1 (table3RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (39 + 1))
          ≤ (((tailHiFix (table3RLo.getD (39 + 1) 0).1
              (table3RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 39) : ℚ) : ℝ) - ((tailHi (rLo3 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 39) - tailLo (rHi3 (39 + 1))
        ≤ (((cellHiZ3 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 39)
          ≤ (((tailHiFix (table3RLo.getD 39 0).1
              (table3RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (39 + 1) 0).1
            (table3RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 39) : ℚ) : ℝ) - ((tailLo (rHi3 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_40 :
    max 0 ((((table3CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 40 0 = cellLoZ3 40 := rfl
  have hCH : table3CellHi.getD 40 0 = cellHiZ3 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 40) (rAHi := rHi3 40)
    (rBLo := rLo3 (40 + 1)) (rBHi := rHi3 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 40) - tailHi (rLo3 (40 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 40 0).1 (table3RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (40 + 1))
          ≤ (((tailHiFix (table3RLo.getD (40 + 1) 0).1
              (table3RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 40) : ℚ) : ℝ) - ((tailHi (rLo3 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 40) - tailLo (rHi3 (40 + 1))
        ≤ (((cellHiZ3 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 40)
          ≤ (((tailHiFix (table3RLo.getD 40 0).1
              (table3RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (40 + 1) 0).1
            (table3RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 40) : ℚ) : ℝ) - ((tailLo (rHi3 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_41 :
    max 0 ((((table3CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 41 0 = cellLoZ3 41 := rfl
  have hCH : table3CellHi.getD 41 0 = cellHiZ3 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 41) (rAHi := rHi3 41)
    (rBLo := rLo3 (41 + 1)) (rBHi := rHi3 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 41) - tailHi (rLo3 (41 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 41 0).1 (table3RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (41 + 1))
          ≤ (((tailHiFix (table3RLo.getD (41 + 1) 0).1
              (table3RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 41) : ℚ) : ℝ) - ((tailHi (rLo3 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 41) - tailLo (rHi3 (41 + 1))
        ≤ (((cellHiZ3 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 41)
          ≤ (((tailHiFix (table3RLo.getD 41 0).1
              (table3RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (41 + 1) 0).1
            (table3RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 41) : ℚ) : ℝ) - ((tailLo (rHi3 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_42 :
    max 0 ((((table3CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 42 0 = cellLoZ3 42 := rfl
  have hCH : table3CellHi.getD 42 0 = cellHiZ3 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 42) (rAHi := rHi3 42)
    (rBLo := rLo3 (42 + 1)) (rBHi := rHi3 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 42) - tailHi (rLo3 (42 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 42 0).1 (table3RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (42 + 1))
          ≤ (((tailHiFix (table3RLo.getD (42 + 1) 0).1
              (table3RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 42) : ℚ) : ℝ) - ((tailHi (rLo3 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 42) - tailLo (rHi3 (42 + 1))
        ≤ (((cellHiZ3 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 42)
          ≤ (((tailHiFix (table3RLo.getD 42 0).1
              (table3RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (42 + 1) 0).1
            (table3RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 42) : ℚ) : ℝ) - ((tailLo (rHi3 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_43 :
    max 0 ((((table3CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 43 0 = cellLoZ3 43 := rfl
  have hCH : table3CellHi.getD 43 0 = cellHiZ3 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 43) (rAHi := rHi3 43)
    (rBLo := rLo3 (43 + 1)) (rBHi := rHi3 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 43) - tailHi (rLo3 (43 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 43 0).1 (table3RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (43 + 1))
          ≤ (((tailHiFix (table3RLo.getD (43 + 1) 0).1
              (table3RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 43) : ℚ) : ℝ) - ((tailHi (rLo3 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 43) - tailLo (rHi3 (43 + 1))
        ≤ (((cellHiZ3 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 43)
          ≤ (((tailHiFix (table3RLo.getD 43 0).1
              (table3RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (43 + 1) 0).1
            (table3RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 43) : ℚ) : ℝ) - ((tailLo (rHi3 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_44 :
    max 0 ((((table3CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 44 0 = cellLoZ3 44 := rfl
  have hCH : table3CellHi.getD 44 0 = cellHiZ3 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 44) (rAHi := rHi3 44)
    (rBLo := rLo3 (44 + 1)) (rBHi := rHi3 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 44) - tailHi (rLo3 (44 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 44 0).1 (table3RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (44 + 1))
          ≤ (((tailHiFix (table3RLo.getD (44 + 1) 0).1
              (table3RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 44) : ℚ) : ℝ) - ((tailHi (rLo3 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 44) - tailLo (rHi3 (44 + 1))
        ≤ (((cellHiZ3 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 44)
          ≤ (((tailHiFix (table3RLo.getD 44 0).1
              (table3RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (44 + 1) 0).1
            (table3RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 44) : ℚ) : ℝ) - ((tailLo (rHi3 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_45 :
    max 0 ((((table3CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 45 0 = cellLoZ3 45 := rfl
  have hCH : table3CellHi.getD 45 0 = cellHiZ3 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 45) (rAHi := rHi3 45)
    (rBLo := rLo3 (45 + 1)) (rBHi := rHi3 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 45) - tailHi (rLo3 (45 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 45 0).1 (table3RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (45 + 1))
          ≤ (((tailHiFix (table3RLo.getD (45 + 1) 0).1
              (table3RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 45) : ℚ) : ℝ) - ((tailHi (rLo3 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 45) - tailLo (rHi3 (45 + 1))
        ≤ (((cellHiZ3 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 45)
          ≤ (((tailHiFix (table3RLo.getD 45 0).1
              (table3RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (45 + 1) 0).1
            (table3RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 45) : ℚ) : ℝ) - ((tailLo (rHi3 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_46 :
    max 0 ((((table3CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 46 0 = cellLoZ3 46 := rfl
  have hCH : table3CellHi.getD 46 0 = cellHiZ3 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 46) (rAHi := rHi3 46)
    (rBLo := rLo3 (46 + 1)) (rBHi := rHi3 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 46) - tailHi (rLo3 (46 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 46 0).1 (table3RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (46 + 1))
          ≤ (((tailHiFix (table3RLo.getD (46 + 1) 0).1
              (table3RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 46) : ℚ) : ℝ) - ((tailHi (rLo3 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 46) - tailLo (rHi3 (46 + 1))
        ≤ (((cellHiZ3 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 46)
          ≤ (((tailHiFix (table3RLo.getD 46 0).1
              (table3RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (46 + 1) 0).1
            (table3RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 46) : ℚ) : ℝ) - ((tailLo (rHi3 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_47 :
    max 0 ((((table3CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 47 0 = cellLoZ3 47 := rfl
  have hCH : table3CellHi.getD 47 0 = cellHiZ3 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 47) (rAHi := rHi3 47)
    (rBLo := rLo3 (47 + 1)) (rBHi := rHi3 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 47) - tailHi (rLo3 (47 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 47 0).1 (table3RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (47 + 1))
          ≤ (((tailHiFix (table3RLo.getD (47 + 1) 0).1
              (table3RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 47) : ℚ) : ℝ) - ((tailHi (rLo3 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 47) - tailLo (rHi3 (47 + 1))
        ≤ (((cellHiZ3 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 47)
          ≤ (((tailHiFix (table3RLo.getD 47 0).1
              (table3RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (47 + 1) 0).1
            (table3RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 47) : ℚ) : ℝ) - ((tailLo (rHi3 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_48 :
    max 0 ((((table3CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 48 0 = cellLoZ3 48 := rfl
  have hCH : table3CellHi.getD 48 0 = cellHiZ3 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 48) (rAHi := rHi3 48)
    (rBLo := rLo3 (48 + 1)) (rBHi := rHi3 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 48) - tailHi (rLo3 (48 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 48 0).1 (table3RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (48 + 1))
          ≤ (((tailHiFix (table3RLo.getD (48 + 1) 0).1
              (table3RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 48) : ℚ) : ℝ) - ((tailHi (rLo3 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 48) - tailLo (rHi3 (48 + 1))
        ≤ (((cellHiZ3 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 48)
          ≤ (((tailHiFix (table3RLo.getD 48 0).1
              (table3RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (48 + 1) 0).1
            (table3RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 48) : ℚ) : ℝ) - ((tailLo (rHi3 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_49 :
    max 0 ((((table3CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 49 0 = cellLoZ3 49 := rfl
  have hCH : table3CellHi.getD 49 0 = cellHiZ3 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 49) (rAHi := rHi3 49)
    (rBLo := rLo3 (49 + 1)) (rBHi := rHi3 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 49) - tailHi (rLo3 (49 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 49 0).1 (table3RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (49 + 1))
          ≤ (((tailHiFix (table3RLo.getD (49 + 1) 0).1
              (table3RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 49) : ℚ) : ℝ) - ((tailHi (rLo3 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 49) - tailLo (rHi3 (49 + 1))
        ≤ (((cellHiZ3 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 49)
          ≤ (((tailHiFix (table3RLo.getD 49 0).1
              (table3RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (49 + 1) 0).1
            (table3RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 49) : ℚ) : ℝ) - ((tailLo (rHi3 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_50 :
    max 0 ((((table3CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 50 0 = cellLoZ3 50 := rfl
  have hCH : table3CellHi.getD 50 0 = cellHiZ3 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 50) (rAHi := rHi3 50)
    (rBLo := rLo3 (50 + 1)) (rBHi := rHi3 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 50) - tailHi (rLo3 (50 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 50 0).1 (table3RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (50 + 1))
          ≤ (((tailHiFix (table3RLo.getD (50 + 1) 0).1
              (table3RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 50) : ℚ) : ℝ) - ((tailHi (rLo3 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 50) - tailLo (rHi3 (50 + 1))
        ≤ (((cellHiZ3 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 50)
          ≤ (((tailHiFix (table3RLo.getD 50 0).1
              (table3RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (50 + 1) 0).1
            (table3RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 50) : ℚ) : ℝ) - ((tailLo (rHi3 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_51 :
    max 0 ((((table3CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 51 0 = cellLoZ3 51 := rfl
  have hCH : table3CellHi.getD 51 0 = cellHiZ3 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 51) (rAHi := rHi3 51)
    (rBLo := rLo3 (51 + 1)) (rBHi := rHi3 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 51) - tailHi (rLo3 (51 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 51 0).1 (table3RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (51 + 1))
          ≤ (((tailHiFix (table3RLo.getD (51 + 1) 0).1
              (table3RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 51) : ℚ) : ℝ) - ((tailHi (rLo3 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 51) - tailLo (rHi3 (51 + 1))
        ≤ (((cellHiZ3 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 51)
          ≤ (((tailHiFix (table3RLo.getD 51 0).1
              (table3RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (51 + 1) 0).1
            (table3RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 51) : ℚ) : ℝ) - ((tailLo (rHi3 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_52 :
    max 0 ((((table3CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 52 0 = cellLoZ3 52 := rfl
  have hCH : table3CellHi.getD 52 0 = cellHiZ3 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 52) (rAHi := rHi3 52)
    (rBLo := rLo3 (52 + 1)) (rBHi := rHi3 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 52) - tailHi (rLo3 (52 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 52 0).1 (table3RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (52 + 1))
          ≤ (((tailHiFix (table3RLo.getD (52 + 1) 0).1
              (table3RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 52) : ℚ) : ℝ) - ((tailHi (rLo3 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 52) - tailLo (rHi3 (52 + 1))
        ≤ (((cellHiZ3 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 52)
          ≤ (((tailHiFix (table3RLo.getD 52 0).1
              (table3RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (52 + 1) 0).1
            (table3RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 52) : ℚ) : ℝ) - ((tailLo (rHi3 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_53 :
    max 0 ((((table3CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 53 0 = cellLoZ3 53 := rfl
  have hCH : table3CellHi.getD 53 0 = cellHiZ3 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 53) (rAHi := rHi3 53)
    (rBLo := rLo3 (53 + 1)) (rBHi := rHi3 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 53) - tailHi (rLo3 (53 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 53 0).1 (table3RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (53 + 1))
          ≤ (((tailHiFix (table3RLo.getD (53 + 1) 0).1
              (table3RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 53) : ℚ) : ℝ) - ((tailHi (rLo3 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 53) - tailLo (rHi3 (53 + 1))
        ≤ (((cellHiZ3 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 53)
          ≤ (((tailHiFix (table3RLo.getD 53 0).1
              (table3RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (53 + 1) 0).1
            (table3RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 53) : ℚ) : ℝ) - ((tailLo (rHi3 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_54 :
    max 0 ((((table3CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 54 0 = cellLoZ3 54 := rfl
  have hCH : table3CellHi.getD 54 0 = cellHiZ3 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 54) (rAHi := rHi3 54)
    (rBLo := rLo3 (54 + 1)) (rBHi := rHi3 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 54) - tailHi (rLo3 (54 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 54 0).1 (table3RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (54 + 1))
          ≤ (((tailHiFix (table3RLo.getD (54 + 1) 0).1
              (table3RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 54) : ℚ) : ℝ) - ((tailHi (rLo3 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 54) - tailLo (rHi3 (54 + 1))
        ≤ (((cellHiZ3 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 54)
          ≤ (((tailHiFix (table3RLo.getD 54 0).1
              (table3RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (54 + 1) 0).1
            (table3RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 54) : ℚ) : ℝ) - ((tailLo (rHi3 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_55 :
    max 0 ((((table3CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 55 0 = cellLoZ3 55 := rfl
  have hCH : table3CellHi.getD 55 0 = cellHiZ3 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 55) (rAHi := rHi3 55)
    (rBLo := rLo3 (55 + 1)) (rBHi := rHi3 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 55) - tailHi (rLo3 (55 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 55 0).1 (table3RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (55 + 1))
          ≤ (((tailHiFix (table3RLo.getD (55 + 1) 0).1
              (table3RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 55) : ℚ) : ℝ) - ((tailHi (rLo3 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 55) - tailLo (rHi3 (55 + 1))
        ≤ (((cellHiZ3 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 55)
          ≤ (((tailHiFix (table3RLo.getD 55 0).1
              (table3RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (55 + 1) 0).1
            (table3RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 55) : ℚ) : ℝ) - ((tailLo (rHi3 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_56 :
    max 0 ((((table3CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 56 0 = cellLoZ3 56 := rfl
  have hCH : table3CellHi.getD 56 0 = cellHiZ3 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 56) (rAHi := rHi3 56)
    (rBLo := rLo3 (56 + 1)) (rBHi := rHi3 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 56) - tailHi (rLo3 (56 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 56 0).1 (table3RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (56 + 1))
          ≤ (((tailHiFix (table3RLo.getD (56 + 1) 0).1
              (table3RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 56) : ℚ) : ℝ) - ((tailHi (rLo3 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 56) - tailLo (rHi3 (56 + 1))
        ≤ (((cellHiZ3 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 56)
          ≤ (((tailHiFix (table3RLo.getD 56 0).1
              (table3RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (56 + 1) 0).1
            (table3RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 56) : ℚ) : ℝ) - ((tailLo (rHi3 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_57 :
    max 0 ((((table3CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 57 0 = cellLoZ3 57 := rfl
  have hCH : table3CellHi.getD 57 0 = cellHiZ3 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 57) (rAHi := rHi3 57)
    (rBLo := rLo3 (57 + 1)) (rBHi := rHi3 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 57) - tailHi (rLo3 (57 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 57 0).1 (table3RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (57 + 1))
          ≤ (((tailHiFix (table3RLo.getD (57 + 1) 0).1
              (table3RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 57) : ℚ) : ℝ) - ((tailHi (rLo3 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 57) - tailLo (rHi3 (57 + 1))
        ≤ (((cellHiZ3 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 57)
          ≤ (((tailHiFix (table3RLo.getD 57 0).1
              (table3RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (57 + 1) 0).1
            (table3RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 57) : ℚ) : ℝ) - ((tailLo (rHi3 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_58 :
    max 0 ((((table3CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 58 0 = cellLoZ3 58 := rfl
  have hCH : table3CellHi.getD 58 0 = cellHiZ3 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 58) (rAHi := rHi3 58)
    (rBLo := rLo3 (58 + 1)) (rBHi := rHi3 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 58) - tailHi (rLo3 (58 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 58 0).1 (table3RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (58 + 1))
          ≤ (((tailHiFix (table3RLo.getD (58 + 1) 0).1
              (table3RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 58) : ℚ) : ℝ) - ((tailHi (rLo3 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 58) - tailLo (rHi3 (58 + 1))
        ≤ (((cellHiZ3 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 58)
          ≤ (((tailHiFix (table3RLo.getD 58 0).1
              (table3RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (58 + 1) 0).1
            (table3RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 58) : ℚ) : ℝ) - ((tailLo (rHi3 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_59 :
    max 0 ((((table3CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 59 0 = cellLoZ3 59 := rfl
  have hCH : table3CellHi.getD 59 0 = cellHiZ3 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 59) (rAHi := rHi3 59)
    (rBLo := rLo3 (59 + 1)) (rBHi := rHi3 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 59) - tailHi (rLo3 (59 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 59 0).1 (table3RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (59 + 1))
          ≤ (((tailHiFix (table3RLo.getD (59 + 1) 0).1
              (table3RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 59) : ℚ) : ℝ) - ((tailHi (rLo3 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 59) - tailLo (rHi3 (59 + 1))
        ≤ (((cellHiZ3 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 59)
          ≤ (((tailHiFix (table3RLo.getD 59 0).1
              (table3RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (59 + 1) 0).1
            (table3RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 59) : ℚ) : ℝ) - ((tailLo (rHi3 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_60 :
    max 0 ((((table3CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 60 0 = cellLoZ3 60 := rfl
  have hCH : table3CellHi.getD 60 0 = cellHiZ3 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 60) (rAHi := rHi3 60)
    (rBLo := rLo3 (60 + 1)) (rBHi := rHi3 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 60) - tailHi (rLo3 (60 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 60 0).1 (table3RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (60 + 1))
          ≤ (((tailHiFix (table3RLo.getD (60 + 1) 0).1
              (table3RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 60) : ℚ) : ℝ) - ((tailHi (rLo3 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 60) - tailLo (rHi3 (60 + 1))
        ≤ (((cellHiZ3 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 60)
          ≤ (((tailHiFix (table3RLo.getD 60 0).1
              (table3RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (60 + 1) 0).1
            (table3RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 60) : ℚ) : ℝ) - ((tailLo (rHi3 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_61 :
    max 0 ((((table3CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 61 0 = cellLoZ3 61 := rfl
  have hCH : table3CellHi.getD 61 0 = cellHiZ3 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 61) (rAHi := rHi3 61)
    (rBLo := rLo3 (61 + 1)) (rBHi := rHi3 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 61) - tailHi (rLo3 (61 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 61 0).1 (table3RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (61 + 1))
          ≤ (((tailHiFix (table3RLo.getD (61 + 1) 0).1
              (table3RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 61) : ℚ) : ℝ) - ((tailHi (rLo3 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 61) - tailLo (rHi3 (61 + 1))
        ≤ (((cellHiZ3 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 61)
          ≤ (((tailHiFix (table3RLo.getD 61 0).1
              (table3RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (61 + 1) 0).1
            (table3RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 61) : ℚ) : ℝ) - ((tailLo (rHi3 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_62 :
    max 0 ((((table3CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 62 0 = cellLoZ3 62 := rfl
  have hCH : table3CellHi.getD 62 0 = cellHiZ3 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 62) (rAHi := rHi3 62)
    (rBLo := rLo3 (62 + 1)) (rBHi := rHi3 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 62) - tailHi (rLo3 (62 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 62 0).1 (table3RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (62 + 1))
          ≤ (((tailHiFix (table3RLo.getD (62 + 1) 0).1
              (table3RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 62) : ℚ) : ℝ) - ((tailHi (rLo3 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 62) - tailLo (rHi3 (62 + 1))
        ≤ (((cellHiZ3 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 62)
          ≤ (((tailHiFix (table3RLo.getD 62 0).1
              (table3RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (62 + 1) 0).1
            (table3RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 62) : ℚ) : ℝ) - ((tailLo (rHi3 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 3, cell `k`**: the mass of `{z | θ3 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table3CellLo[k]` / `table3CellHi[k]`. -/
theorem d2_cdf_cell3_63 :
    max 0 ((((table3CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta3 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table3CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table3CellLo.getD 63 0 = cellLoZ3 63 := rfl
  have hCH : table3CellHi.getD 63 0 = cellHiZ3 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
        (by norm_num) (by norm_num) d2_theta3_pos]
  have hALo : ((rLo3 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  have hBLo : ((rLo3 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (31/858 : ℝ)) (by norm_num) d2_theta3_pos
      d2_theta3_le ?_ ?_
    · norm_num [rLo3, table3RLo, List.getD]
    · unfold rLo3
      norm_num [table3RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)
      ≤ ((rHi3 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta3) (w := (152/4207 : ℝ)) (by norm_num) (by norm_num)
      d2_theta3_ge ?_ ?_
    · norm_num [rHi3, table3RHi, List.getD]
    · unfold rHi3
      norm_num [table3RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta3)
    (by norm_num) (by norm_num) d2_theta3_pos
    (rALo := rLo3 63) (rAHi := rHi3 63)
    (rBLo := rLo3 (63 + 1)) (rBHi := rHi3 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo3, table3RLo, List.getD])
    (by norm_num [rLo3, table3RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ3 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi3 63) - tailHi (rLo3 (63 + 1)) := by
      have h1 : (((tailLoFix (table3RHi.getD 63 0).1 (table3RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi3 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo3 (63 + 1))
          ≤ (((tailHiFix (table3RLo.getD (63 + 1) 0).1
              (table3RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ3 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi3 63) : ℚ) : ℝ) - ((tailHi (rLo3 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta3)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta3_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo3 63) - tailLo (rHi3 (63 + 1))
        ≤ (((cellHiZ3 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo3 63)
          ≤ (((tailHiFix (table3RLo.getD 63 0).1
              (table3RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table3RHi.getD (63 + 1) 0).1
            (table3RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi3 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ3]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo3 63) : ℚ) : ℝ) - ((tailLo (rHi3 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ3 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table3_cellHi_sum_eq :
    table3CellHi.sum = 10000032014482556989321847669128477347921 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table3_cellLo_sum_eq :
    table3CellLo.sum = 9999967985517443010678148330871522652078 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table3_cellLo_clamped_sum_eq :
    (table3CellLo.map (fun x => max 0 x)).sum = 9999967985517443010680255226194731264524 := by decide

end SteinGate
