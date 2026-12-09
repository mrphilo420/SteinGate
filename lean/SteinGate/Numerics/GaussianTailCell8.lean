/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-8 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 8 are bracketed by `D2CDFTable8`.

## Roadmap

- ✔ `d2_theta8_ge`, `d2_theta8_le`, `d2_theta8_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell8_0 … d2_cdf_cell8_63` — the 64 cell bounds.
- ✔ `table8_cellHi_sum_eq`, `table8_cellLo_sum_eq`,
  `table8_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable8

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 8 -/

/-- `977/3594 ≤ d2_theta8`. -/
theorem d2_theta8_ge : (977/3594 : ℝ) ≤ d2_theta8 := by
  have hb := d2_eigenvalues₀_bracket (8 : Fin 12)
  change (d2_bracketLo (8 : Fin 12) : ℝ) ≤ d2_theta8 ∧
    d2_theta8 ≤ (d2_bracketHi (8 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta8 ≤ 28/103`. -/
theorem d2_theta8_le : d2_theta8 ≤ (28/103 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (8 : Fin 12)
  change (d2_bracketLo (8 : Fin 12) : ℝ) ≤ d2_theta8 ∧
    d2_theta8 ≤ (d2_bracketHi (8 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta8 > 0`. -/
theorem d2_theta8_pos : 0 < d2_theta8 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 977/3594) d2_theta8_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo8 k = p/q` for the lower boundary bracket `(p, q) = table8RLo[k]`. -/
def rLo8 (k : ℕ) : ℚ :=
  ((table8RLo.getD k 0).1 : ℚ) / ((table8RLo.getD k 0).2 : ℚ)

/-- `rHi8 k = p/q` for the upper boundary bracket `(p, q) = table8RHi[k]`. -/
def rHi8 (k : ℕ) : ℚ :=
  ((table8RHi.getD k 0).1 : ℚ) / ((table8RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ8 (k : ℕ) : ℤ :=
  (tailLoFix (table8RHi.getD k 0).1 (table8RHi.getD k 0).2).lo
    - (tailHiFix (table8RLo.getD (k+1) 0).1 (table8RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ8 (k : ℕ) : ℤ :=
  (tailHiFix (table8RLo.getD k 0).1 (table8RLo.getD k 0).2).hi
    - (tailLoFix (table8RHi.getD (k+1) 0).1 (table8RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_0 :
    max 0 ((((table8CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 0 0 = cellLoZ8 0 := rfl
  have hCH : table8CellHi.getD 0 0 = cellHiZ8 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 0) (rAHi := rHi8 0)
    (rBLo := rLo8 (0 + 1)) (rBHi := rHi8 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 0) - tailHi (rLo8 (0 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 0 0).1 (table8RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (0 + 1))
          ≤ (((tailHiFix (table8RLo.getD (0 + 1) 0).1
              (table8RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 0) : ℚ) : ℝ) - ((tailHi (rLo8 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 0) - tailLo (rHi8 (0 + 1))
        ≤ (((cellHiZ8 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 0)
          ≤ (((tailHiFix (table8RLo.getD 0 0).1
              (table8RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (0 + 1) 0).1
            (table8RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 0) : ℚ) : ℝ) - ((tailLo (rHi8 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_1 :
    max 0 ((((table8CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 1 0 = cellLoZ8 1 := rfl
  have hCH : table8CellHi.getD 1 0 = cellHiZ8 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 1) (rAHi := rHi8 1)
    (rBLo := rLo8 (1 + 1)) (rBHi := rHi8 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 1) - tailHi (rLo8 (1 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 1 0).1 (table8RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (1 + 1))
          ≤ (((tailHiFix (table8RLo.getD (1 + 1) 0).1
              (table8RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 1) : ℚ) : ℝ) - ((tailHi (rLo8 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 1) - tailLo (rHi8 (1 + 1))
        ≤ (((cellHiZ8 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 1)
          ≤ (((tailHiFix (table8RLo.getD 1 0).1
              (table8RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (1 + 1) 0).1
            (table8RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 1) : ℚ) : ℝ) - ((tailLo (rHi8 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_2 :
    max 0 ((((table8CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 2 0 = cellLoZ8 2 := rfl
  have hCH : table8CellHi.getD 2 0 = cellHiZ8 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 2) (rAHi := rHi8 2)
    (rBLo := rLo8 (2 + 1)) (rBHi := rHi8 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 2) - tailHi (rLo8 (2 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 2 0).1 (table8RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (2 + 1))
          ≤ (((tailHiFix (table8RLo.getD (2 + 1) 0).1
              (table8RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 2) : ℚ) : ℝ) - ((tailHi (rLo8 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 2) - tailLo (rHi8 (2 + 1))
        ≤ (((cellHiZ8 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 2)
          ≤ (((tailHiFix (table8RLo.getD 2 0).1
              (table8RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (2 + 1) 0).1
            (table8RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 2) : ℚ) : ℝ) - ((tailLo (rHi8 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_3 :
    max 0 ((((table8CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 3 0 = cellLoZ8 3 := rfl
  have hCH : table8CellHi.getD 3 0 = cellHiZ8 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 3) (rAHi := rHi8 3)
    (rBLo := rLo8 (3 + 1)) (rBHi := rHi8 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 3) - tailHi (rLo8 (3 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 3 0).1 (table8RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (3 + 1))
          ≤ (((tailHiFix (table8RLo.getD (3 + 1) 0).1
              (table8RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 3) : ℚ) : ℝ) - ((tailHi (rLo8 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 3) - tailLo (rHi8 (3 + 1))
        ≤ (((cellHiZ8 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 3)
          ≤ (((tailHiFix (table8RLo.getD 3 0).1
              (table8RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (3 + 1) 0).1
            (table8RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 3) : ℚ) : ℝ) - ((tailLo (rHi8 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_4 :
    max 0 ((((table8CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 4 0 = cellLoZ8 4 := rfl
  have hCH : table8CellHi.getD 4 0 = cellHiZ8 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 4) (rAHi := rHi8 4)
    (rBLo := rLo8 (4 + 1)) (rBHi := rHi8 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 4) - tailHi (rLo8 (4 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 4 0).1 (table8RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (4 + 1))
          ≤ (((tailHiFix (table8RLo.getD (4 + 1) 0).1
              (table8RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 4) : ℚ) : ℝ) - ((tailHi (rLo8 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 4) - tailLo (rHi8 (4 + 1))
        ≤ (((cellHiZ8 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 4)
          ≤ (((tailHiFix (table8RLo.getD 4 0).1
              (table8RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (4 + 1) 0).1
            (table8RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 4) : ℚ) : ℝ) - ((tailLo (rHi8 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_5 :
    max 0 ((((table8CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 5 0 = cellLoZ8 5 := rfl
  have hCH : table8CellHi.getD 5 0 = cellHiZ8 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 5) (rAHi := rHi8 5)
    (rBLo := rLo8 (5 + 1)) (rBHi := rHi8 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 5) - tailHi (rLo8 (5 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 5 0).1 (table8RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (5 + 1))
          ≤ (((tailHiFix (table8RLo.getD (5 + 1) 0).1
              (table8RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 5) : ℚ) : ℝ) - ((tailHi (rLo8 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 5) - tailLo (rHi8 (5 + 1))
        ≤ (((cellHiZ8 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 5)
          ≤ (((tailHiFix (table8RLo.getD 5 0).1
              (table8RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (5 + 1) 0).1
            (table8RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 5) : ℚ) : ℝ) - ((tailLo (rHi8 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_6 :
    max 0 ((((table8CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 6 0 = cellLoZ8 6 := rfl
  have hCH : table8CellHi.getD 6 0 = cellHiZ8 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 6) (rAHi := rHi8 6)
    (rBLo := rLo8 (6 + 1)) (rBHi := rHi8 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 6) - tailHi (rLo8 (6 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 6 0).1 (table8RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (6 + 1))
          ≤ (((tailHiFix (table8RLo.getD (6 + 1) 0).1
              (table8RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 6) : ℚ) : ℝ) - ((tailHi (rLo8 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 6) - tailLo (rHi8 (6 + 1))
        ≤ (((cellHiZ8 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 6)
          ≤ (((tailHiFix (table8RLo.getD 6 0).1
              (table8RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (6 + 1) 0).1
            (table8RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 6) : ℚ) : ℝ) - ((tailLo (rHi8 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_7 :
    max 0 ((((table8CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 7 0 = cellLoZ8 7 := rfl
  have hCH : table8CellHi.getD 7 0 = cellHiZ8 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 7) (rAHi := rHi8 7)
    (rBLo := rLo8 (7 + 1)) (rBHi := rHi8 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 7) - tailHi (rLo8 (7 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 7 0).1 (table8RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (7 + 1))
          ≤ (((tailHiFix (table8RLo.getD (7 + 1) 0).1
              (table8RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 7) : ℚ) : ℝ) - ((tailHi (rLo8 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 7) - tailLo (rHi8 (7 + 1))
        ≤ (((cellHiZ8 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 7)
          ≤ (((tailHiFix (table8RLo.getD 7 0).1
              (table8RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (7 + 1) 0).1
            (table8RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 7) : ℚ) : ℝ) - ((tailLo (rHi8 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_8 :
    max 0 ((((table8CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 8 0 = cellLoZ8 8 := rfl
  have hCH : table8CellHi.getD 8 0 = cellHiZ8 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 8) (rAHi := rHi8 8)
    (rBLo := rLo8 (8 + 1)) (rBHi := rHi8 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 8) - tailHi (rLo8 (8 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 8 0).1 (table8RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (8 + 1))
          ≤ (((tailHiFix (table8RLo.getD (8 + 1) 0).1
              (table8RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 8) : ℚ) : ℝ) - ((tailHi (rLo8 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 8) - tailLo (rHi8 (8 + 1))
        ≤ (((cellHiZ8 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 8)
          ≤ (((tailHiFix (table8RLo.getD 8 0).1
              (table8RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (8 + 1) 0).1
            (table8RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 8) : ℚ) : ℝ) - ((tailLo (rHi8 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_9 :
    max 0 ((((table8CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 9 0 = cellLoZ8 9 := rfl
  have hCH : table8CellHi.getD 9 0 = cellHiZ8 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 9) (rAHi := rHi8 9)
    (rBLo := rLo8 (9 + 1)) (rBHi := rHi8 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 9) - tailHi (rLo8 (9 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 9 0).1 (table8RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (9 + 1))
          ≤ (((tailHiFix (table8RLo.getD (9 + 1) 0).1
              (table8RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 9) : ℚ) : ℝ) - ((tailHi (rLo8 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 9) - tailLo (rHi8 (9 + 1))
        ≤ (((cellHiZ8 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 9)
          ≤ (((tailHiFix (table8RLo.getD 9 0).1
              (table8RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (9 + 1) 0).1
            (table8RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 9) : ℚ) : ℝ) - ((tailLo (rHi8 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_10 :
    max 0 ((((table8CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 10 0 = cellLoZ8 10 := rfl
  have hCH : table8CellHi.getD 10 0 = cellHiZ8 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 10) (rAHi := rHi8 10)
    (rBLo := rLo8 (10 + 1)) (rBHi := rHi8 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 10) - tailHi (rLo8 (10 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 10 0).1 (table8RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (10 + 1))
          ≤ (((tailHiFix (table8RLo.getD (10 + 1) 0).1
              (table8RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 10) : ℚ) : ℝ) - ((tailHi (rLo8 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 10) - tailLo (rHi8 (10 + 1))
        ≤ (((cellHiZ8 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 10)
          ≤ (((tailHiFix (table8RLo.getD 10 0).1
              (table8RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (10 + 1) 0).1
            (table8RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 10) : ℚ) : ℝ) - ((tailLo (rHi8 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_11 :
    max 0 ((((table8CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 11 0 = cellLoZ8 11 := rfl
  have hCH : table8CellHi.getD 11 0 = cellHiZ8 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 11) (rAHi := rHi8 11)
    (rBLo := rLo8 (11 + 1)) (rBHi := rHi8 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 11) - tailHi (rLo8 (11 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 11 0).1 (table8RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (11 + 1))
          ≤ (((tailHiFix (table8RLo.getD (11 + 1) 0).1
              (table8RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 11) : ℚ) : ℝ) - ((tailHi (rLo8 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 11) - tailLo (rHi8 (11 + 1))
        ≤ (((cellHiZ8 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 11)
          ≤ (((tailHiFix (table8RLo.getD 11 0).1
              (table8RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (11 + 1) 0).1
            (table8RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 11) : ℚ) : ℝ) - ((tailLo (rHi8 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_12 :
    max 0 ((((table8CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 12 0 = cellLoZ8 12 := rfl
  have hCH : table8CellHi.getD 12 0 = cellHiZ8 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 12) (rAHi := rHi8 12)
    (rBLo := rLo8 (12 + 1)) (rBHi := rHi8 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 12) - tailHi (rLo8 (12 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 12 0).1 (table8RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (12 + 1))
          ≤ (((tailHiFix (table8RLo.getD (12 + 1) 0).1
              (table8RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 12) : ℚ) : ℝ) - ((tailHi (rLo8 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 12) - tailLo (rHi8 (12 + 1))
        ≤ (((cellHiZ8 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 12)
          ≤ (((tailHiFix (table8RLo.getD 12 0).1
              (table8RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (12 + 1) 0).1
            (table8RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 12) : ℚ) : ℝ) - ((tailLo (rHi8 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_13 :
    max 0 ((((table8CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 13 0 = cellLoZ8 13 := rfl
  have hCH : table8CellHi.getD 13 0 = cellHiZ8 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 13) (rAHi := rHi8 13)
    (rBLo := rLo8 (13 + 1)) (rBHi := rHi8 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 13) - tailHi (rLo8 (13 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 13 0).1 (table8RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (13 + 1))
          ≤ (((tailHiFix (table8RLo.getD (13 + 1) 0).1
              (table8RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 13) : ℚ) : ℝ) - ((tailHi (rLo8 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 13) - tailLo (rHi8 (13 + 1))
        ≤ (((cellHiZ8 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 13)
          ≤ (((tailHiFix (table8RLo.getD 13 0).1
              (table8RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (13 + 1) 0).1
            (table8RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 13) : ℚ) : ℝ) - ((tailLo (rHi8 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_14 :
    max 0 ((((table8CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 14 0 = cellLoZ8 14 := rfl
  have hCH : table8CellHi.getD 14 0 = cellHiZ8 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 14) (rAHi := rHi8 14)
    (rBLo := rLo8 (14 + 1)) (rBHi := rHi8 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 14) - tailHi (rLo8 (14 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 14 0).1 (table8RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (14 + 1))
          ≤ (((tailHiFix (table8RLo.getD (14 + 1) 0).1
              (table8RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 14) : ℚ) : ℝ) - ((tailHi (rLo8 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 14) - tailLo (rHi8 (14 + 1))
        ≤ (((cellHiZ8 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 14)
          ≤ (((tailHiFix (table8RLo.getD 14 0).1
              (table8RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (14 + 1) 0).1
            (table8RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 14) : ℚ) : ℝ) - ((tailLo (rHi8 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_15 :
    max 0 ((((table8CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 15 0 = cellLoZ8 15 := rfl
  have hCH : table8CellHi.getD 15 0 = cellHiZ8 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 15) (rAHi := rHi8 15)
    (rBLo := rLo8 (15 + 1)) (rBHi := rHi8 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 15) - tailHi (rLo8 (15 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 15 0).1 (table8RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (15 + 1))
          ≤ (((tailHiFix (table8RLo.getD (15 + 1) 0).1
              (table8RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 15) : ℚ) : ℝ) - ((tailHi (rLo8 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 15) - tailLo (rHi8 (15 + 1))
        ≤ (((cellHiZ8 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 15)
          ≤ (((tailHiFix (table8RLo.getD 15 0).1
              (table8RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (15 + 1) 0).1
            (table8RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 15) : ℚ) : ℝ) - ((tailLo (rHi8 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_16 :
    max 0 ((((table8CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 16 0 = cellLoZ8 16 := rfl
  have hCH : table8CellHi.getD 16 0 = cellHiZ8 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 16) (rAHi := rHi8 16)
    (rBLo := rLo8 (16 + 1)) (rBHi := rHi8 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 16) - tailHi (rLo8 (16 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 16 0).1 (table8RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (16 + 1))
          ≤ (((tailHiFix (table8RLo.getD (16 + 1) 0).1
              (table8RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 16) : ℚ) : ℝ) - ((tailHi (rLo8 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 16) - tailLo (rHi8 (16 + 1))
        ≤ (((cellHiZ8 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 16)
          ≤ (((tailHiFix (table8RLo.getD 16 0).1
              (table8RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (16 + 1) 0).1
            (table8RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 16) : ℚ) : ℝ) - ((tailLo (rHi8 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_17 :
    max 0 ((((table8CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 17 0 = cellLoZ8 17 := rfl
  have hCH : table8CellHi.getD 17 0 = cellHiZ8 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 17) (rAHi := rHi8 17)
    (rBLo := rLo8 (17 + 1)) (rBHi := rHi8 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 17) - tailHi (rLo8 (17 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 17 0).1 (table8RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (17 + 1))
          ≤ (((tailHiFix (table8RLo.getD (17 + 1) 0).1
              (table8RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 17) : ℚ) : ℝ) - ((tailHi (rLo8 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 17) - tailLo (rHi8 (17 + 1))
        ≤ (((cellHiZ8 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 17)
          ≤ (((tailHiFix (table8RLo.getD 17 0).1
              (table8RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (17 + 1) 0).1
            (table8RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 17) : ℚ) : ℝ) - ((tailLo (rHi8 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_18 :
    max 0 ((((table8CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 18 0 = cellLoZ8 18 := rfl
  have hCH : table8CellHi.getD 18 0 = cellHiZ8 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 18) (rAHi := rHi8 18)
    (rBLo := rLo8 (18 + 1)) (rBHi := rHi8 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 18) - tailHi (rLo8 (18 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 18 0).1 (table8RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (18 + 1))
          ≤ (((tailHiFix (table8RLo.getD (18 + 1) 0).1
              (table8RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 18) : ℚ) : ℝ) - ((tailHi (rLo8 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 18) - tailLo (rHi8 (18 + 1))
        ≤ (((cellHiZ8 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 18)
          ≤ (((tailHiFix (table8RLo.getD 18 0).1
              (table8RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (18 + 1) 0).1
            (table8RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 18) : ℚ) : ℝ) - ((tailLo (rHi8 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_19 :
    max 0 ((((table8CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 19 0 = cellLoZ8 19 := rfl
  have hCH : table8CellHi.getD 19 0 = cellHiZ8 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 19) (rAHi := rHi8 19)
    (rBLo := rLo8 (19 + 1)) (rBHi := rHi8 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 19) - tailHi (rLo8 (19 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 19 0).1 (table8RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (19 + 1))
          ≤ (((tailHiFix (table8RLo.getD (19 + 1) 0).1
              (table8RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 19) : ℚ) : ℝ) - ((tailHi (rLo8 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 19) - tailLo (rHi8 (19 + 1))
        ≤ (((cellHiZ8 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 19)
          ≤ (((tailHiFix (table8RLo.getD 19 0).1
              (table8RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (19 + 1) 0).1
            (table8RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 19) : ℚ) : ℝ) - ((tailLo (rHi8 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_20 :
    max 0 ((((table8CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 20 0 = cellLoZ8 20 := rfl
  have hCH : table8CellHi.getD 20 0 = cellHiZ8 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 20) (rAHi := rHi8 20)
    (rBLo := rLo8 (20 + 1)) (rBHi := rHi8 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 20) - tailHi (rLo8 (20 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 20 0).1 (table8RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (20 + 1))
          ≤ (((tailHiFix (table8RLo.getD (20 + 1) 0).1
              (table8RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 20) : ℚ) : ℝ) - ((tailHi (rLo8 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 20) - tailLo (rHi8 (20 + 1))
        ≤ (((cellHiZ8 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 20)
          ≤ (((tailHiFix (table8RLo.getD 20 0).1
              (table8RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (20 + 1) 0).1
            (table8RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 20) : ℚ) : ℝ) - ((tailLo (rHi8 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_21 :
    max 0 ((((table8CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 21 0 = cellLoZ8 21 := rfl
  have hCH : table8CellHi.getD 21 0 = cellHiZ8 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 21) (rAHi := rHi8 21)
    (rBLo := rLo8 (21 + 1)) (rBHi := rHi8 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 21) - tailHi (rLo8 (21 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 21 0).1 (table8RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (21 + 1))
          ≤ (((tailHiFix (table8RLo.getD (21 + 1) 0).1
              (table8RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 21) : ℚ) : ℝ) - ((tailHi (rLo8 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 21) - tailLo (rHi8 (21 + 1))
        ≤ (((cellHiZ8 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 21)
          ≤ (((tailHiFix (table8RLo.getD 21 0).1
              (table8RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (21 + 1) 0).1
            (table8RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 21) : ℚ) : ℝ) - ((tailLo (rHi8 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_22 :
    max 0 ((((table8CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 22 0 = cellLoZ8 22 := rfl
  have hCH : table8CellHi.getD 22 0 = cellHiZ8 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 22) (rAHi := rHi8 22)
    (rBLo := rLo8 (22 + 1)) (rBHi := rHi8 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 22) - tailHi (rLo8 (22 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 22 0).1 (table8RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (22 + 1))
          ≤ (((tailHiFix (table8RLo.getD (22 + 1) 0).1
              (table8RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 22) : ℚ) : ℝ) - ((tailHi (rLo8 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 22) - tailLo (rHi8 (22 + 1))
        ≤ (((cellHiZ8 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 22)
          ≤ (((tailHiFix (table8RLo.getD 22 0).1
              (table8RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (22 + 1) 0).1
            (table8RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 22) : ℚ) : ℝ) - ((tailLo (rHi8 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_23 :
    max 0 ((((table8CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 23 0 = cellLoZ8 23 := rfl
  have hCH : table8CellHi.getD 23 0 = cellHiZ8 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 23) (rAHi := rHi8 23)
    (rBLo := rLo8 (23 + 1)) (rBHi := rHi8 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 23) - tailHi (rLo8 (23 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 23 0).1 (table8RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (23 + 1))
          ≤ (((tailHiFix (table8RLo.getD (23 + 1) 0).1
              (table8RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 23) : ℚ) : ℝ) - ((tailHi (rLo8 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 23) - tailLo (rHi8 (23 + 1))
        ≤ (((cellHiZ8 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 23)
          ≤ (((tailHiFix (table8RLo.getD 23 0).1
              (table8RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (23 + 1) 0).1
            (table8RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 23) : ℚ) : ℝ) - ((tailLo (rHi8 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_24 :
    max 0 ((((table8CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 24 0 = cellLoZ8 24 := rfl
  have hCH : table8CellHi.getD 24 0 = cellHiZ8 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 24) (rAHi := rHi8 24)
    (rBLo := rLo8 (24 + 1)) (rBHi := rHi8 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 24) - tailHi (rLo8 (24 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 24 0).1 (table8RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (24 + 1))
          ≤ (((tailHiFix (table8RLo.getD (24 + 1) 0).1
              (table8RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 24) : ℚ) : ℝ) - ((tailHi (rLo8 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 24) - tailLo (rHi8 (24 + 1))
        ≤ (((cellHiZ8 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 24)
          ≤ (((tailHiFix (table8RLo.getD 24 0).1
              (table8RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (24 + 1) 0).1
            (table8RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 24) : ℚ) : ℝ) - ((tailLo (rHi8 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_25 :
    max 0 ((((table8CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 25 0 = cellLoZ8 25 := rfl
  have hCH : table8CellHi.getD 25 0 = cellHiZ8 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 25) (rAHi := rHi8 25)
    (rBLo := rLo8 (25 + 1)) (rBHi := rHi8 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 25) - tailHi (rLo8 (25 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 25 0).1 (table8RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (25 + 1))
          ≤ (((tailHiFix (table8RLo.getD (25 + 1) 0).1
              (table8RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 25) : ℚ) : ℝ) - ((tailHi (rLo8 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 25) - tailLo (rHi8 (25 + 1))
        ≤ (((cellHiZ8 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 25)
          ≤ (((tailHiFix (table8RLo.getD 25 0).1
              (table8RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (25 + 1) 0).1
            (table8RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 25) : ℚ) : ℝ) - ((tailLo (rHi8 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_26 :
    max 0 ((((table8CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 26 0 = cellLoZ8 26 := rfl
  have hCH : table8CellHi.getD 26 0 = cellHiZ8 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 26) (rAHi := rHi8 26)
    (rBLo := rLo8 (26 + 1)) (rBHi := rHi8 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 26) - tailHi (rLo8 (26 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 26 0).1 (table8RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (26 + 1))
          ≤ (((tailHiFix (table8RLo.getD (26 + 1) 0).1
              (table8RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 26) : ℚ) : ℝ) - ((tailHi (rLo8 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 26) - tailLo (rHi8 (26 + 1))
        ≤ (((cellHiZ8 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 26)
          ≤ (((tailHiFix (table8RLo.getD 26 0).1
              (table8RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (26 + 1) 0).1
            (table8RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 26) : ℚ) : ℝ) - ((tailLo (rHi8 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_27 :
    max 0 ((((table8CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 27 0 = cellLoZ8 27 := rfl
  have hCH : table8CellHi.getD 27 0 = cellHiZ8 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 27) (rAHi := rHi8 27)
    (rBLo := rLo8 (27 + 1)) (rBHi := rHi8 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 27) - tailHi (rLo8 (27 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 27 0).1 (table8RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (27 + 1))
          ≤ (((tailHiFix (table8RLo.getD (27 + 1) 0).1
              (table8RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 27) : ℚ) : ℝ) - ((tailHi (rLo8 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 27) - tailLo (rHi8 (27 + 1))
        ≤ (((cellHiZ8 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 27)
          ≤ (((tailHiFix (table8RLo.getD 27 0).1
              (table8RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (27 + 1) 0).1
            (table8RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 27) : ℚ) : ℝ) - ((tailLo (rHi8 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_28 :
    max 0 ((((table8CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 28 0 = cellLoZ8 28 := rfl
  have hCH : table8CellHi.getD 28 0 = cellHiZ8 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 28) (rAHi := rHi8 28)
    (rBLo := rLo8 (28 + 1)) (rBHi := rHi8 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 28) - tailHi (rLo8 (28 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 28 0).1 (table8RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (28 + 1))
          ≤ (((tailHiFix (table8RLo.getD (28 + 1) 0).1
              (table8RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 28) : ℚ) : ℝ) - ((tailHi (rLo8 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 28) - tailLo (rHi8 (28 + 1))
        ≤ (((cellHiZ8 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 28)
          ≤ (((tailHiFix (table8RLo.getD 28 0).1
              (table8RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (28 + 1) 0).1
            (table8RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 28) : ℚ) : ℝ) - ((tailLo (rHi8 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_29 :
    max 0 ((((table8CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 29 0 = cellLoZ8 29 := rfl
  have hCH : table8CellHi.getD 29 0 = cellHiZ8 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 29) (rAHi := rHi8 29)
    (rBLo := rLo8 (29 + 1)) (rBHi := rHi8 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 29) - tailHi (rLo8 (29 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 29 0).1 (table8RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (29 + 1))
          ≤ (((tailHiFix (table8RLo.getD (29 + 1) 0).1
              (table8RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 29) : ℚ) : ℝ) - ((tailHi (rLo8 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 29) - tailLo (rHi8 (29 + 1))
        ≤ (((cellHiZ8 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 29)
          ≤ (((tailHiFix (table8RLo.getD 29 0).1
              (table8RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (29 + 1) 0).1
            (table8RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 29) : ℚ) : ℝ) - ((tailLo (rHi8 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_30 :
    max 0 ((((table8CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 30 0 = cellLoZ8 30 := rfl
  have hCH : table8CellHi.getD 30 0 = cellHiZ8 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 30) (rAHi := rHi8 30)
    (rBLo := rLo8 (30 + 1)) (rBHi := rHi8 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 30) - tailHi (rLo8 (30 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 30 0).1 (table8RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (30 + 1))
          ≤ (((tailHiFix (table8RLo.getD (30 + 1) 0).1
              (table8RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 30) : ℚ) : ℝ) - ((tailHi (rLo8 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 30) - tailLo (rHi8 (30 + 1))
        ≤ (((cellHiZ8 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 30)
          ≤ (((tailHiFix (table8RLo.getD 30 0).1
              (table8RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (30 + 1) 0).1
            (table8RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 30) : ℚ) : ℝ) - ((tailLo (rHi8 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_31 :
    max 0 ((((table8CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 31 0 = cellLoZ8 31 := rfl
  have hCH : table8CellHi.getD 31 0 = cellHiZ8 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 31) (rAHi := rHi8 31)
    (rBLo := rLo8 (31 + 1)) (rBHi := rHi8 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 31) - tailHi (rLo8 (31 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 31 0).1 (table8RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (31 + 1))
          ≤ (((tailHiFix (table8RLo.getD (31 + 1) 0).1
              (table8RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 31) : ℚ) : ℝ) - ((tailHi (rLo8 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 31) - tailLo (rHi8 (31 + 1))
        ≤ (((cellHiZ8 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 31)
          ≤ (((tailHiFix (table8RLo.getD 31 0).1
              (table8RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (31 + 1) 0).1
            (table8RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 31) : ℚ) : ℝ) - ((tailLo (rHi8 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_32 :
    max 0 ((((table8CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 32 0 = cellLoZ8 32 := rfl
  have hCH : table8CellHi.getD 32 0 = cellHiZ8 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 32) (rAHi := rHi8 32)
    (rBLo := rLo8 (32 + 1)) (rBHi := rHi8 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 32) - tailHi (rLo8 (32 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 32 0).1 (table8RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (32 + 1))
          ≤ (((tailHiFix (table8RLo.getD (32 + 1) 0).1
              (table8RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 32) : ℚ) : ℝ) - ((tailHi (rLo8 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 32) - tailLo (rHi8 (32 + 1))
        ≤ (((cellHiZ8 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 32)
          ≤ (((tailHiFix (table8RLo.getD 32 0).1
              (table8RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (32 + 1) 0).1
            (table8RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 32) : ℚ) : ℝ) - ((tailLo (rHi8 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_33 :
    max 0 ((((table8CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 33 0 = cellLoZ8 33 := rfl
  have hCH : table8CellHi.getD 33 0 = cellHiZ8 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 33) (rAHi := rHi8 33)
    (rBLo := rLo8 (33 + 1)) (rBHi := rHi8 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 33) - tailHi (rLo8 (33 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 33 0).1 (table8RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (33 + 1))
          ≤ (((tailHiFix (table8RLo.getD (33 + 1) 0).1
              (table8RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 33) : ℚ) : ℝ) - ((tailHi (rLo8 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 33) - tailLo (rHi8 (33 + 1))
        ≤ (((cellHiZ8 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 33)
          ≤ (((tailHiFix (table8RLo.getD 33 0).1
              (table8RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (33 + 1) 0).1
            (table8RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 33) : ℚ) : ℝ) - ((tailLo (rHi8 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_34 :
    max 0 ((((table8CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 34 0 = cellLoZ8 34 := rfl
  have hCH : table8CellHi.getD 34 0 = cellHiZ8 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 34) (rAHi := rHi8 34)
    (rBLo := rLo8 (34 + 1)) (rBHi := rHi8 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 34) - tailHi (rLo8 (34 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 34 0).1 (table8RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (34 + 1))
          ≤ (((tailHiFix (table8RLo.getD (34 + 1) 0).1
              (table8RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 34) : ℚ) : ℝ) - ((tailHi (rLo8 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 34) - tailLo (rHi8 (34 + 1))
        ≤ (((cellHiZ8 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 34)
          ≤ (((tailHiFix (table8RLo.getD 34 0).1
              (table8RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (34 + 1) 0).1
            (table8RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 34) : ℚ) : ℝ) - ((tailLo (rHi8 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_35 :
    max 0 ((((table8CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 35 0 = cellLoZ8 35 := rfl
  have hCH : table8CellHi.getD 35 0 = cellHiZ8 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 35) (rAHi := rHi8 35)
    (rBLo := rLo8 (35 + 1)) (rBHi := rHi8 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 35) - tailHi (rLo8 (35 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 35 0).1 (table8RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (35 + 1))
          ≤ (((tailHiFix (table8RLo.getD (35 + 1) 0).1
              (table8RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 35) : ℚ) : ℝ) - ((tailHi (rLo8 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 35) - tailLo (rHi8 (35 + 1))
        ≤ (((cellHiZ8 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 35)
          ≤ (((tailHiFix (table8RLo.getD 35 0).1
              (table8RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (35 + 1) 0).1
            (table8RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 35) : ℚ) : ℝ) - ((tailLo (rHi8 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_36 :
    max 0 ((((table8CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 36 0 = cellLoZ8 36 := rfl
  have hCH : table8CellHi.getD 36 0 = cellHiZ8 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 36) (rAHi := rHi8 36)
    (rBLo := rLo8 (36 + 1)) (rBHi := rHi8 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 36) - tailHi (rLo8 (36 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 36 0).1 (table8RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (36 + 1))
          ≤ (((tailHiFix (table8RLo.getD (36 + 1) 0).1
              (table8RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 36) : ℚ) : ℝ) - ((tailHi (rLo8 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 36) - tailLo (rHi8 (36 + 1))
        ≤ (((cellHiZ8 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 36)
          ≤ (((tailHiFix (table8RLo.getD 36 0).1
              (table8RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (36 + 1) 0).1
            (table8RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 36) : ℚ) : ℝ) - ((tailLo (rHi8 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_37 :
    max 0 ((((table8CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 37 0 = cellLoZ8 37 := rfl
  have hCH : table8CellHi.getD 37 0 = cellHiZ8 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 37) (rAHi := rHi8 37)
    (rBLo := rLo8 (37 + 1)) (rBHi := rHi8 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 37) - tailHi (rLo8 (37 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 37 0).1 (table8RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (37 + 1))
          ≤ (((tailHiFix (table8RLo.getD (37 + 1) 0).1
              (table8RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 37) : ℚ) : ℝ) - ((tailHi (rLo8 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 37) - tailLo (rHi8 (37 + 1))
        ≤ (((cellHiZ8 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 37)
          ≤ (((tailHiFix (table8RLo.getD 37 0).1
              (table8RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (37 + 1) 0).1
            (table8RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 37) : ℚ) : ℝ) - ((tailLo (rHi8 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_38 :
    max 0 ((((table8CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 38 0 = cellLoZ8 38 := rfl
  have hCH : table8CellHi.getD 38 0 = cellHiZ8 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 38) (rAHi := rHi8 38)
    (rBLo := rLo8 (38 + 1)) (rBHi := rHi8 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 38) - tailHi (rLo8 (38 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 38 0).1 (table8RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (38 + 1))
          ≤ (((tailHiFix (table8RLo.getD (38 + 1) 0).1
              (table8RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 38) : ℚ) : ℝ) - ((tailHi (rLo8 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 38) - tailLo (rHi8 (38 + 1))
        ≤ (((cellHiZ8 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 38)
          ≤ (((tailHiFix (table8RLo.getD 38 0).1
              (table8RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (38 + 1) 0).1
            (table8RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 38) : ℚ) : ℝ) - ((tailLo (rHi8 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_39 :
    max 0 ((((table8CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 39 0 = cellLoZ8 39 := rfl
  have hCH : table8CellHi.getD 39 0 = cellHiZ8 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 39) (rAHi := rHi8 39)
    (rBLo := rLo8 (39 + 1)) (rBHi := rHi8 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 39) - tailHi (rLo8 (39 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 39 0).1 (table8RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (39 + 1))
          ≤ (((tailHiFix (table8RLo.getD (39 + 1) 0).1
              (table8RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 39) : ℚ) : ℝ) - ((tailHi (rLo8 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 39) - tailLo (rHi8 (39 + 1))
        ≤ (((cellHiZ8 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 39)
          ≤ (((tailHiFix (table8RLo.getD 39 0).1
              (table8RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (39 + 1) 0).1
            (table8RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 39) : ℚ) : ℝ) - ((tailLo (rHi8 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_40 :
    max 0 ((((table8CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 40 0 = cellLoZ8 40 := rfl
  have hCH : table8CellHi.getD 40 0 = cellHiZ8 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 40) (rAHi := rHi8 40)
    (rBLo := rLo8 (40 + 1)) (rBHi := rHi8 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 40) - tailHi (rLo8 (40 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 40 0).1 (table8RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (40 + 1))
          ≤ (((tailHiFix (table8RLo.getD (40 + 1) 0).1
              (table8RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 40) : ℚ) : ℝ) - ((tailHi (rLo8 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 40) - tailLo (rHi8 (40 + 1))
        ≤ (((cellHiZ8 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 40)
          ≤ (((tailHiFix (table8RLo.getD 40 0).1
              (table8RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (40 + 1) 0).1
            (table8RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 40) : ℚ) : ℝ) - ((tailLo (rHi8 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_41 :
    max 0 ((((table8CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 41 0 = cellLoZ8 41 := rfl
  have hCH : table8CellHi.getD 41 0 = cellHiZ8 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 41) (rAHi := rHi8 41)
    (rBLo := rLo8 (41 + 1)) (rBHi := rHi8 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 41) - tailHi (rLo8 (41 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 41 0).1 (table8RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (41 + 1))
          ≤ (((tailHiFix (table8RLo.getD (41 + 1) 0).1
              (table8RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 41) : ℚ) : ℝ) - ((tailHi (rLo8 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 41) - tailLo (rHi8 (41 + 1))
        ≤ (((cellHiZ8 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 41)
          ≤ (((tailHiFix (table8RLo.getD 41 0).1
              (table8RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (41 + 1) 0).1
            (table8RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 41) : ℚ) : ℝ) - ((tailLo (rHi8 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_42 :
    max 0 ((((table8CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 42 0 = cellLoZ8 42 := rfl
  have hCH : table8CellHi.getD 42 0 = cellHiZ8 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 42) (rAHi := rHi8 42)
    (rBLo := rLo8 (42 + 1)) (rBHi := rHi8 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 42) - tailHi (rLo8 (42 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 42 0).1 (table8RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (42 + 1))
          ≤ (((tailHiFix (table8RLo.getD (42 + 1) 0).1
              (table8RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 42) : ℚ) : ℝ) - ((tailHi (rLo8 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 42) - tailLo (rHi8 (42 + 1))
        ≤ (((cellHiZ8 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 42)
          ≤ (((tailHiFix (table8RLo.getD 42 0).1
              (table8RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (42 + 1) 0).1
            (table8RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 42) : ℚ) : ℝ) - ((tailLo (rHi8 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_43 :
    max 0 ((((table8CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 43 0 = cellLoZ8 43 := rfl
  have hCH : table8CellHi.getD 43 0 = cellHiZ8 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 43) (rAHi := rHi8 43)
    (rBLo := rLo8 (43 + 1)) (rBHi := rHi8 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 43) - tailHi (rLo8 (43 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 43 0).1 (table8RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (43 + 1))
          ≤ (((tailHiFix (table8RLo.getD (43 + 1) 0).1
              (table8RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 43) : ℚ) : ℝ) - ((tailHi (rLo8 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 43) - tailLo (rHi8 (43 + 1))
        ≤ (((cellHiZ8 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 43)
          ≤ (((tailHiFix (table8RLo.getD 43 0).1
              (table8RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (43 + 1) 0).1
            (table8RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 43) : ℚ) : ℝ) - ((tailLo (rHi8 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_44 :
    max 0 ((((table8CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 44 0 = cellLoZ8 44 := rfl
  have hCH : table8CellHi.getD 44 0 = cellHiZ8 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 44) (rAHi := rHi8 44)
    (rBLo := rLo8 (44 + 1)) (rBHi := rHi8 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 44) - tailHi (rLo8 (44 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 44 0).1 (table8RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (44 + 1))
          ≤ (((tailHiFix (table8RLo.getD (44 + 1) 0).1
              (table8RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 44) : ℚ) : ℝ) - ((tailHi (rLo8 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 44) - tailLo (rHi8 (44 + 1))
        ≤ (((cellHiZ8 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 44)
          ≤ (((tailHiFix (table8RLo.getD 44 0).1
              (table8RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (44 + 1) 0).1
            (table8RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 44) : ℚ) : ℝ) - ((tailLo (rHi8 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_45 :
    max 0 ((((table8CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 45 0 = cellLoZ8 45 := rfl
  have hCH : table8CellHi.getD 45 0 = cellHiZ8 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 45) (rAHi := rHi8 45)
    (rBLo := rLo8 (45 + 1)) (rBHi := rHi8 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 45) - tailHi (rLo8 (45 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 45 0).1 (table8RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (45 + 1))
          ≤ (((tailHiFix (table8RLo.getD (45 + 1) 0).1
              (table8RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 45) : ℚ) : ℝ) - ((tailHi (rLo8 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 45) - tailLo (rHi8 (45 + 1))
        ≤ (((cellHiZ8 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 45)
          ≤ (((tailHiFix (table8RLo.getD 45 0).1
              (table8RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (45 + 1) 0).1
            (table8RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 45) : ℚ) : ℝ) - ((tailLo (rHi8 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_46 :
    max 0 ((((table8CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 46 0 = cellLoZ8 46 := rfl
  have hCH : table8CellHi.getD 46 0 = cellHiZ8 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 46) (rAHi := rHi8 46)
    (rBLo := rLo8 (46 + 1)) (rBHi := rHi8 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 46) - tailHi (rLo8 (46 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 46 0).1 (table8RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (46 + 1))
          ≤ (((tailHiFix (table8RLo.getD (46 + 1) 0).1
              (table8RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 46) : ℚ) : ℝ) - ((tailHi (rLo8 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 46) - tailLo (rHi8 (46 + 1))
        ≤ (((cellHiZ8 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 46)
          ≤ (((tailHiFix (table8RLo.getD 46 0).1
              (table8RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (46 + 1) 0).1
            (table8RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 46) : ℚ) : ℝ) - ((tailLo (rHi8 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_47 :
    max 0 ((((table8CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 47 0 = cellLoZ8 47 := rfl
  have hCH : table8CellHi.getD 47 0 = cellHiZ8 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 47) (rAHi := rHi8 47)
    (rBLo := rLo8 (47 + 1)) (rBHi := rHi8 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 47) - tailHi (rLo8 (47 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 47 0).1 (table8RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (47 + 1))
          ≤ (((tailHiFix (table8RLo.getD (47 + 1) 0).1
              (table8RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 47) : ℚ) : ℝ) - ((tailHi (rLo8 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 47) - tailLo (rHi8 (47 + 1))
        ≤ (((cellHiZ8 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 47)
          ≤ (((tailHiFix (table8RLo.getD 47 0).1
              (table8RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (47 + 1) 0).1
            (table8RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 47) : ℚ) : ℝ) - ((tailLo (rHi8 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_48 :
    max 0 ((((table8CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 48 0 = cellLoZ8 48 := rfl
  have hCH : table8CellHi.getD 48 0 = cellHiZ8 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 48) (rAHi := rHi8 48)
    (rBLo := rLo8 (48 + 1)) (rBHi := rHi8 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 48) - tailHi (rLo8 (48 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 48 0).1 (table8RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (48 + 1))
          ≤ (((tailHiFix (table8RLo.getD (48 + 1) 0).1
              (table8RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 48) : ℚ) : ℝ) - ((tailHi (rLo8 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 48) - tailLo (rHi8 (48 + 1))
        ≤ (((cellHiZ8 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 48)
          ≤ (((tailHiFix (table8RLo.getD 48 0).1
              (table8RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (48 + 1) 0).1
            (table8RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 48) : ℚ) : ℝ) - ((tailLo (rHi8 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_49 :
    max 0 ((((table8CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 49 0 = cellLoZ8 49 := rfl
  have hCH : table8CellHi.getD 49 0 = cellHiZ8 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 49) (rAHi := rHi8 49)
    (rBLo := rLo8 (49 + 1)) (rBHi := rHi8 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 49) - tailHi (rLo8 (49 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 49 0).1 (table8RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (49 + 1))
          ≤ (((tailHiFix (table8RLo.getD (49 + 1) 0).1
              (table8RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 49) : ℚ) : ℝ) - ((tailHi (rLo8 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 49) - tailLo (rHi8 (49 + 1))
        ≤ (((cellHiZ8 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 49)
          ≤ (((tailHiFix (table8RLo.getD 49 0).1
              (table8RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (49 + 1) 0).1
            (table8RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 49) : ℚ) : ℝ) - ((tailLo (rHi8 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_50 :
    max 0 ((((table8CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 50 0 = cellLoZ8 50 := rfl
  have hCH : table8CellHi.getD 50 0 = cellHiZ8 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 50) (rAHi := rHi8 50)
    (rBLo := rLo8 (50 + 1)) (rBHi := rHi8 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 50) - tailHi (rLo8 (50 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 50 0).1 (table8RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (50 + 1))
          ≤ (((tailHiFix (table8RLo.getD (50 + 1) 0).1
              (table8RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 50) : ℚ) : ℝ) - ((tailHi (rLo8 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 50) - tailLo (rHi8 (50 + 1))
        ≤ (((cellHiZ8 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 50)
          ≤ (((tailHiFix (table8RLo.getD 50 0).1
              (table8RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (50 + 1) 0).1
            (table8RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 50) : ℚ) : ℝ) - ((tailLo (rHi8 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_51 :
    max 0 ((((table8CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 51 0 = cellLoZ8 51 := rfl
  have hCH : table8CellHi.getD 51 0 = cellHiZ8 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 51) (rAHi := rHi8 51)
    (rBLo := rLo8 (51 + 1)) (rBHi := rHi8 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 51) - tailHi (rLo8 (51 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 51 0).1 (table8RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (51 + 1))
          ≤ (((tailHiFix (table8RLo.getD (51 + 1) 0).1
              (table8RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 51) : ℚ) : ℝ) - ((tailHi (rLo8 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 51) - tailLo (rHi8 (51 + 1))
        ≤ (((cellHiZ8 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 51)
          ≤ (((tailHiFix (table8RLo.getD 51 0).1
              (table8RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (51 + 1) 0).1
            (table8RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 51) : ℚ) : ℝ) - ((tailLo (rHi8 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_52 :
    max 0 ((((table8CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 52 0 = cellLoZ8 52 := rfl
  have hCH : table8CellHi.getD 52 0 = cellHiZ8 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 52) (rAHi := rHi8 52)
    (rBLo := rLo8 (52 + 1)) (rBHi := rHi8 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 52) - tailHi (rLo8 (52 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 52 0).1 (table8RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (52 + 1))
          ≤ (((tailHiFix (table8RLo.getD (52 + 1) 0).1
              (table8RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 52) : ℚ) : ℝ) - ((tailHi (rLo8 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 52) - tailLo (rHi8 (52 + 1))
        ≤ (((cellHiZ8 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 52)
          ≤ (((tailHiFix (table8RLo.getD 52 0).1
              (table8RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (52 + 1) 0).1
            (table8RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 52) : ℚ) : ℝ) - ((tailLo (rHi8 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_53 :
    max 0 ((((table8CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 53 0 = cellLoZ8 53 := rfl
  have hCH : table8CellHi.getD 53 0 = cellHiZ8 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 53) (rAHi := rHi8 53)
    (rBLo := rLo8 (53 + 1)) (rBHi := rHi8 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 53) - tailHi (rLo8 (53 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 53 0).1 (table8RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (53 + 1))
          ≤ (((tailHiFix (table8RLo.getD (53 + 1) 0).1
              (table8RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 53) : ℚ) : ℝ) - ((tailHi (rLo8 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 53) - tailLo (rHi8 (53 + 1))
        ≤ (((cellHiZ8 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 53)
          ≤ (((tailHiFix (table8RLo.getD 53 0).1
              (table8RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (53 + 1) 0).1
            (table8RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 53) : ℚ) : ℝ) - ((tailLo (rHi8 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_54 :
    max 0 ((((table8CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 54 0 = cellLoZ8 54 := rfl
  have hCH : table8CellHi.getD 54 0 = cellHiZ8 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 54) (rAHi := rHi8 54)
    (rBLo := rLo8 (54 + 1)) (rBHi := rHi8 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 54) - tailHi (rLo8 (54 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 54 0).1 (table8RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (54 + 1))
          ≤ (((tailHiFix (table8RLo.getD (54 + 1) 0).1
              (table8RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 54) : ℚ) : ℝ) - ((tailHi (rLo8 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 54) - tailLo (rHi8 (54 + 1))
        ≤ (((cellHiZ8 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 54)
          ≤ (((tailHiFix (table8RLo.getD 54 0).1
              (table8RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (54 + 1) 0).1
            (table8RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 54) : ℚ) : ℝ) - ((tailLo (rHi8 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_55 :
    max 0 ((((table8CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 55 0 = cellLoZ8 55 := rfl
  have hCH : table8CellHi.getD 55 0 = cellHiZ8 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 55) (rAHi := rHi8 55)
    (rBLo := rLo8 (55 + 1)) (rBHi := rHi8 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 55) - tailHi (rLo8 (55 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 55 0).1 (table8RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (55 + 1))
          ≤ (((tailHiFix (table8RLo.getD (55 + 1) 0).1
              (table8RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 55) : ℚ) : ℝ) - ((tailHi (rLo8 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 55) - tailLo (rHi8 (55 + 1))
        ≤ (((cellHiZ8 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 55)
          ≤ (((tailHiFix (table8RLo.getD 55 0).1
              (table8RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (55 + 1) 0).1
            (table8RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 55) : ℚ) : ℝ) - ((tailLo (rHi8 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_56 :
    max 0 ((((table8CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 56 0 = cellLoZ8 56 := rfl
  have hCH : table8CellHi.getD 56 0 = cellHiZ8 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 56) (rAHi := rHi8 56)
    (rBLo := rLo8 (56 + 1)) (rBHi := rHi8 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 56) - tailHi (rLo8 (56 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 56 0).1 (table8RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (56 + 1))
          ≤ (((tailHiFix (table8RLo.getD (56 + 1) 0).1
              (table8RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 56) : ℚ) : ℝ) - ((tailHi (rLo8 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 56) - tailLo (rHi8 (56 + 1))
        ≤ (((cellHiZ8 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 56)
          ≤ (((tailHiFix (table8RLo.getD 56 0).1
              (table8RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (56 + 1) 0).1
            (table8RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 56) : ℚ) : ℝ) - ((tailLo (rHi8 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_57 :
    max 0 ((((table8CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 57 0 = cellLoZ8 57 := rfl
  have hCH : table8CellHi.getD 57 0 = cellHiZ8 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 57) (rAHi := rHi8 57)
    (rBLo := rLo8 (57 + 1)) (rBHi := rHi8 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 57) - tailHi (rLo8 (57 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 57 0).1 (table8RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (57 + 1))
          ≤ (((tailHiFix (table8RLo.getD (57 + 1) 0).1
              (table8RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 57) : ℚ) : ℝ) - ((tailHi (rLo8 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 57) - tailLo (rHi8 (57 + 1))
        ≤ (((cellHiZ8 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 57)
          ≤ (((tailHiFix (table8RLo.getD 57 0).1
              (table8RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (57 + 1) 0).1
            (table8RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 57) : ℚ) : ℝ) - ((tailLo (rHi8 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_58 :
    max 0 ((((table8CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 58 0 = cellLoZ8 58 := rfl
  have hCH : table8CellHi.getD 58 0 = cellHiZ8 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 58) (rAHi := rHi8 58)
    (rBLo := rLo8 (58 + 1)) (rBHi := rHi8 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 58) - tailHi (rLo8 (58 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 58 0).1 (table8RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (58 + 1))
          ≤ (((tailHiFix (table8RLo.getD (58 + 1) 0).1
              (table8RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 58) : ℚ) : ℝ) - ((tailHi (rLo8 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 58) - tailLo (rHi8 (58 + 1))
        ≤ (((cellHiZ8 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 58)
          ≤ (((tailHiFix (table8RLo.getD 58 0).1
              (table8RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (58 + 1) 0).1
            (table8RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 58) : ℚ) : ℝ) - ((tailLo (rHi8 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_59 :
    max 0 ((((table8CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 59 0 = cellLoZ8 59 := rfl
  have hCH : table8CellHi.getD 59 0 = cellHiZ8 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 59) (rAHi := rHi8 59)
    (rBLo := rLo8 (59 + 1)) (rBHi := rHi8 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 59) - tailHi (rLo8 (59 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 59 0).1 (table8RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (59 + 1))
          ≤ (((tailHiFix (table8RLo.getD (59 + 1) 0).1
              (table8RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 59) : ℚ) : ℝ) - ((tailHi (rLo8 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 59) - tailLo (rHi8 (59 + 1))
        ≤ (((cellHiZ8 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 59)
          ≤ (((tailHiFix (table8RLo.getD 59 0).1
              (table8RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (59 + 1) 0).1
            (table8RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 59) : ℚ) : ℝ) - ((tailLo (rHi8 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_60 :
    max 0 ((((table8CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 60 0 = cellLoZ8 60 := rfl
  have hCH : table8CellHi.getD 60 0 = cellHiZ8 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 60) (rAHi := rHi8 60)
    (rBLo := rLo8 (60 + 1)) (rBHi := rHi8 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 60) - tailHi (rLo8 (60 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 60 0).1 (table8RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (60 + 1))
          ≤ (((tailHiFix (table8RLo.getD (60 + 1) 0).1
              (table8RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 60) : ℚ) : ℝ) - ((tailHi (rLo8 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 60) - tailLo (rHi8 (60 + 1))
        ≤ (((cellHiZ8 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 60)
          ≤ (((tailHiFix (table8RLo.getD 60 0).1
              (table8RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (60 + 1) 0).1
            (table8RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 60) : ℚ) : ℝ) - ((tailLo (rHi8 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_61 :
    max 0 ((((table8CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 61 0 = cellLoZ8 61 := rfl
  have hCH : table8CellHi.getD 61 0 = cellHiZ8 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 61) (rAHi := rHi8 61)
    (rBLo := rLo8 (61 + 1)) (rBHi := rHi8 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 61) - tailHi (rLo8 (61 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 61 0).1 (table8RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (61 + 1))
          ≤ (((tailHiFix (table8RLo.getD (61 + 1) 0).1
              (table8RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 61) : ℚ) : ℝ) - ((tailHi (rLo8 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 61) - tailLo (rHi8 (61 + 1))
        ≤ (((cellHiZ8 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 61)
          ≤ (((tailHiFix (table8RLo.getD 61 0).1
              (table8RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (61 + 1) 0).1
            (table8RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 61) : ℚ) : ℝ) - ((tailLo (rHi8 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_62 :
    max 0 ((((table8CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 62 0 = cellLoZ8 62 := rfl
  have hCH : table8CellHi.getD 62 0 = cellHiZ8 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 62) (rAHi := rHi8 62)
    (rBLo := rLo8 (62 + 1)) (rBHi := rHi8 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 62) - tailHi (rLo8 (62 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 62 0).1 (table8RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (62 + 1))
          ≤ (((tailHiFix (table8RLo.getD (62 + 1) 0).1
              (table8RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 62) : ℚ) : ℝ) - ((tailHi (rLo8 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 62) - tailLo (rHi8 (62 + 1))
        ≤ (((cellHiZ8 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 62)
          ≤ (((tailHiFix (table8RLo.getD 62 0).1
              (table8RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (62 + 1) 0).1
            (table8RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 62) : ℚ) : ℝ) - ((tailLo (rHi8 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 8, cell `k`**: the mass of `{z | θ8 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table8CellLo[k]` / `table8CellHi[k]`. -/
theorem d2_cdf_cell8_63 :
    max 0 ((((table8CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta8 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table8CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table8CellLo.getD 63 0 = cellLoZ8 63 := rfl
  have hCH : table8CellHi.getD 63 0 = cellHiZ8 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
        (by norm_num) (by norm_num) d2_theta8_pos]
  have hALo : ((rLo8 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  have hBLo : ((rLo8 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (28/103 : ℝ)) (by norm_num) d2_theta8_pos
      d2_theta8_le ?_ ?_
    · norm_num [rLo8, table8RLo, List.getD]
    · unfold rLo8
      norm_num [table8RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)
      ≤ ((rHi8 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta8) (w := (977/3594 : ℝ)) (by norm_num) (by norm_num)
      d2_theta8_ge ?_ ?_
    · norm_num [rHi8, table8RHi, List.getD]
    · unfold rHi8
      norm_num [table8RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta8)
    (by norm_num) (by norm_num) d2_theta8_pos
    (rALo := rLo8 63) (rAHi := rHi8 63)
    (rBLo := rLo8 (63 + 1)) (rBHi := rHi8 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo8, table8RLo, List.getD])
    (by norm_num [rLo8, table8RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ8 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi8 63) - tailHi (rLo8 (63 + 1)) := by
      have h1 : (((tailLoFix (table8RHi.getD 63 0).1 (table8RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi8 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo8 (63 + 1))
          ≤ (((tailHiFix (table8RLo.getD (63 + 1) 0).1
              (table8RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ8 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi8 63) : ℚ) : ℝ) - ((tailHi (rLo8 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta8)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta8_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo8 63) - tailLo (rHi8 (63 + 1))
        ≤ (((cellHiZ8 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo8 63)
          ≤ (((tailHiFix (table8RLo.getD 63 0).1
              (table8RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table8RHi.getD (63 + 1) 0).1
            (table8RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi8 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ8]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo8 63) : ℚ) : ℝ) - ((tailLo (rHi8 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ8 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table8_cellHi_sum_eq :
    table8CellHi.sum = 10000552396648862866070208318820090359575 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table8_cellLo_sum_eq :
    table8CellLo.sum = 9999447603351137133929787681179899172625 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table8_cellLo_clamped_sum_eq :
    (table8CellLo.map (fun x => max 0 x)).sum = 9999447615519859598243807646780500870390 := by decide

end SteinGate
