/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-7 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 7 are bracketed by `D2CDFTable7`.

## Roadmap

- ✔ `d2_theta7_ge`, `d2_theta7_le`, `d2_theta7_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell7_0 … d2_cdf_cell7_63` — the 64 cell bounds.
- ✔ `table7_cellHi_sum_eq`, `table7_cellLo_sum_eq`,
  `table7_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable7

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 7 -/

/-- `227/1122 ≤ d2_theta7`. -/
theorem d2_theta7_ge : (227/1122 : ℝ) ≤ d2_theta7 := by
  have hb := d2_eigenvalues₀_bracket (7 : Fin 12)
  change (d2_bracketLo (7 : Fin 12) : ℝ) ≤ d2_theta7 ∧
    d2_theta7 ≤ (d2_bracketHi (7 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta7 ≤ 192/949`. -/
theorem d2_theta7_le : d2_theta7 ≤ (192/949 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (7 : Fin 12)
  change (d2_bracketLo (7 : Fin 12) : ℝ) ≤ d2_theta7 ∧
    d2_theta7 ≤ (d2_bracketHi (7 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta7 > 0`. -/
theorem d2_theta7_pos : 0 < d2_theta7 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 227/1122) d2_theta7_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo7 k = p/q` for the lower boundary bracket `(p, q) = table7RLo[k]`. -/
def rLo7 (k : ℕ) : ℚ :=
  ((table7RLo.getD k 0).1 : ℚ) / ((table7RLo.getD k 0).2 : ℚ)

/-- `rHi7 k = p/q` for the upper boundary bracket `(p, q) = table7RHi[k]`. -/
def rHi7 (k : ℕ) : ℚ :=
  ((table7RHi.getD k 0).1 : ℚ) / ((table7RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ7 (k : ℕ) : ℤ :=
  (tailLoFix (table7RHi.getD k 0).1 (table7RHi.getD k 0).2).lo
    - (tailHiFix (table7RLo.getD (k+1) 0).1 (table7RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ7 (k : ℕ) : ℤ :=
  (tailHiFix (table7RLo.getD k 0).1 (table7RLo.getD k 0).2).hi
    - (tailLoFix (table7RHi.getD (k+1) 0).1 (table7RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_0 :
    max 0 ((((table7CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 0 0 = cellLoZ7 0 := rfl
  have hCH : table7CellHi.getD 0 0 = cellHiZ7 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 0) (rAHi := rHi7 0)
    (rBLo := rLo7 (0 + 1)) (rBHi := rHi7 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 0) - tailHi (rLo7 (0 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 0 0).1 (table7RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (0 + 1))
          ≤ (((tailHiFix (table7RLo.getD (0 + 1) 0).1
              (table7RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 0) : ℚ) : ℝ) - ((tailHi (rLo7 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 0) - tailLo (rHi7 (0 + 1))
        ≤ (((cellHiZ7 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 0)
          ≤ (((tailHiFix (table7RLo.getD 0 0).1
              (table7RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (0 + 1) 0).1
            (table7RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 0) : ℚ) : ℝ) - ((tailLo (rHi7 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_1 :
    max 0 ((((table7CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 1 0 = cellLoZ7 1 := rfl
  have hCH : table7CellHi.getD 1 0 = cellHiZ7 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 1) (rAHi := rHi7 1)
    (rBLo := rLo7 (1 + 1)) (rBHi := rHi7 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 1) - tailHi (rLo7 (1 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 1 0).1 (table7RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (1 + 1))
          ≤ (((tailHiFix (table7RLo.getD (1 + 1) 0).1
              (table7RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 1) : ℚ) : ℝ) - ((tailHi (rLo7 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 1) - tailLo (rHi7 (1 + 1))
        ≤ (((cellHiZ7 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 1)
          ≤ (((tailHiFix (table7RLo.getD 1 0).1
              (table7RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (1 + 1) 0).1
            (table7RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 1) : ℚ) : ℝ) - ((tailLo (rHi7 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_2 :
    max 0 ((((table7CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 2 0 = cellLoZ7 2 := rfl
  have hCH : table7CellHi.getD 2 0 = cellHiZ7 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 2) (rAHi := rHi7 2)
    (rBLo := rLo7 (2 + 1)) (rBHi := rHi7 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 2) - tailHi (rLo7 (2 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 2 0).1 (table7RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (2 + 1))
          ≤ (((tailHiFix (table7RLo.getD (2 + 1) 0).1
              (table7RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 2) : ℚ) : ℝ) - ((tailHi (rLo7 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 2) - tailLo (rHi7 (2 + 1))
        ≤ (((cellHiZ7 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 2)
          ≤ (((tailHiFix (table7RLo.getD 2 0).1
              (table7RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (2 + 1) 0).1
            (table7RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 2) : ℚ) : ℝ) - ((tailLo (rHi7 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_3 :
    max 0 ((((table7CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 3 0 = cellLoZ7 3 := rfl
  have hCH : table7CellHi.getD 3 0 = cellHiZ7 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 3) (rAHi := rHi7 3)
    (rBLo := rLo7 (3 + 1)) (rBHi := rHi7 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 3) - tailHi (rLo7 (3 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 3 0).1 (table7RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (3 + 1))
          ≤ (((tailHiFix (table7RLo.getD (3 + 1) 0).1
              (table7RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 3) : ℚ) : ℝ) - ((tailHi (rLo7 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 3) - tailLo (rHi7 (3 + 1))
        ≤ (((cellHiZ7 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 3)
          ≤ (((tailHiFix (table7RLo.getD 3 0).1
              (table7RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (3 + 1) 0).1
            (table7RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 3) : ℚ) : ℝ) - ((tailLo (rHi7 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_4 :
    max 0 ((((table7CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 4 0 = cellLoZ7 4 := rfl
  have hCH : table7CellHi.getD 4 0 = cellHiZ7 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 4) (rAHi := rHi7 4)
    (rBLo := rLo7 (4 + 1)) (rBHi := rHi7 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 4) - tailHi (rLo7 (4 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 4 0).1 (table7RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (4 + 1))
          ≤ (((tailHiFix (table7RLo.getD (4 + 1) 0).1
              (table7RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 4) : ℚ) : ℝ) - ((tailHi (rLo7 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 4) - tailLo (rHi7 (4 + 1))
        ≤ (((cellHiZ7 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 4)
          ≤ (((tailHiFix (table7RLo.getD 4 0).1
              (table7RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (4 + 1) 0).1
            (table7RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 4) : ℚ) : ℝ) - ((tailLo (rHi7 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_5 :
    max 0 ((((table7CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 5 0 = cellLoZ7 5 := rfl
  have hCH : table7CellHi.getD 5 0 = cellHiZ7 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 5) (rAHi := rHi7 5)
    (rBLo := rLo7 (5 + 1)) (rBHi := rHi7 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 5) - tailHi (rLo7 (5 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 5 0).1 (table7RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (5 + 1))
          ≤ (((tailHiFix (table7RLo.getD (5 + 1) 0).1
              (table7RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 5) : ℚ) : ℝ) - ((tailHi (rLo7 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 5) - tailLo (rHi7 (5 + 1))
        ≤ (((cellHiZ7 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 5)
          ≤ (((tailHiFix (table7RLo.getD 5 0).1
              (table7RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (5 + 1) 0).1
            (table7RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 5) : ℚ) : ℝ) - ((tailLo (rHi7 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_6 :
    max 0 ((((table7CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 6 0 = cellLoZ7 6 := rfl
  have hCH : table7CellHi.getD 6 0 = cellHiZ7 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 6) (rAHi := rHi7 6)
    (rBLo := rLo7 (6 + 1)) (rBHi := rHi7 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 6) - tailHi (rLo7 (6 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 6 0).1 (table7RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (6 + 1))
          ≤ (((tailHiFix (table7RLo.getD (6 + 1) 0).1
              (table7RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 6) : ℚ) : ℝ) - ((tailHi (rLo7 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 6) - tailLo (rHi7 (6 + 1))
        ≤ (((cellHiZ7 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 6)
          ≤ (((tailHiFix (table7RLo.getD 6 0).1
              (table7RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (6 + 1) 0).1
            (table7RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 6) : ℚ) : ℝ) - ((tailLo (rHi7 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_7 :
    max 0 ((((table7CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 7 0 = cellLoZ7 7 := rfl
  have hCH : table7CellHi.getD 7 0 = cellHiZ7 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 7) (rAHi := rHi7 7)
    (rBLo := rLo7 (7 + 1)) (rBHi := rHi7 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 7) - tailHi (rLo7 (7 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 7 0).1 (table7RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (7 + 1))
          ≤ (((tailHiFix (table7RLo.getD (7 + 1) 0).1
              (table7RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 7) : ℚ) : ℝ) - ((tailHi (rLo7 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 7) - tailLo (rHi7 (7 + 1))
        ≤ (((cellHiZ7 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 7)
          ≤ (((tailHiFix (table7RLo.getD 7 0).1
              (table7RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (7 + 1) 0).1
            (table7RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 7) : ℚ) : ℝ) - ((tailLo (rHi7 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_8 :
    max 0 ((((table7CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 8 0 = cellLoZ7 8 := rfl
  have hCH : table7CellHi.getD 8 0 = cellHiZ7 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 8) (rAHi := rHi7 8)
    (rBLo := rLo7 (8 + 1)) (rBHi := rHi7 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 8) - tailHi (rLo7 (8 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 8 0).1 (table7RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (8 + 1))
          ≤ (((tailHiFix (table7RLo.getD (8 + 1) 0).1
              (table7RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 8) : ℚ) : ℝ) - ((tailHi (rLo7 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 8) - tailLo (rHi7 (8 + 1))
        ≤ (((cellHiZ7 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 8)
          ≤ (((tailHiFix (table7RLo.getD 8 0).1
              (table7RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (8 + 1) 0).1
            (table7RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 8) : ℚ) : ℝ) - ((tailLo (rHi7 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_9 :
    max 0 ((((table7CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 9 0 = cellLoZ7 9 := rfl
  have hCH : table7CellHi.getD 9 0 = cellHiZ7 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 9) (rAHi := rHi7 9)
    (rBLo := rLo7 (9 + 1)) (rBHi := rHi7 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 9) - tailHi (rLo7 (9 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 9 0).1 (table7RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (9 + 1))
          ≤ (((tailHiFix (table7RLo.getD (9 + 1) 0).1
              (table7RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 9) : ℚ) : ℝ) - ((tailHi (rLo7 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 9) - tailLo (rHi7 (9 + 1))
        ≤ (((cellHiZ7 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 9)
          ≤ (((tailHiFix (table7RLo.getD 9 0).1
              (table7RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (9 + 1) 0).1
            (table7RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 9) : ℚ) : ℝ) - ((tailLo (rHi7 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_10 :
    max 0 ((((table7CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 10 0 = cellLoZ7 10 := rfl
  have hCH : table7CellHi.getD 10 0 = cellHiZ7 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 10) (rAHi := rHi7 10)
    (rBLo := rLo7 (10 + 1)) (rBHi := rHi7 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 10) - tailHi (rLo7 (10 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 10 0).1 (table7RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (10 + 1))
          ≤ (((tailHiFix (table7RLo.getD (10 + 1) 0).1
              (table7RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 10) : ℚ) : ℝ) - ((tailHi (rLo7 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 10) - tailLo (rHi7 (10 + 1))
        ≤ (((cellHiZ7 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 10)
          ≤ (((tailHiFix (table7RLo.getD 10 0).1
              (table7RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (10 + 1) 0).1
            (table7RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 10) : ℚ) : ℝ) - ((tailLo (rHi7 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_11 :
    max 0 ((((table7CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 11 0 = cellLoZ7 11 := rfl
  have hCH : table7CellHi.getD 11 0 = cellHiZ7 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 11) (rAHi := rHi7 11)
    (rBLo := rLo7 (11 + 1)) (rBHi := rHi7 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 11) - tailHi (rLo7 (11 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 11 0).1 (table7RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (11 + 1))
          ≤ (((tailHiFix (table7RLo.getD (11 + 1) 0).1
              (table7RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 11) : ℚ) : ℝ) - ((tailHi (rLo7 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 11) - tailLo (rHi7 (11 + 1))
        ≤ (((cellHiZ7 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 11)
          ≤ (((tailHiFix (table7RLo.getD 11 0).1
              (table7RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (11 + 1) 0).1
            (table7RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 11) : ℚ) : ℝ) - ((tailLo (rHi7 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_12 :
    max 0 ((((table7CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 12 0 = cellLoZ7 12 := rfl
  have hCH : table7CellHi.getD 12 0 = cellHiZ7 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 12) (rAHi := rHi7 12)
    (rBLo := rLo7 (12 + 1)) (rBHi := rHi7 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 12) - tailHi (rLo7 (12 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 12 0).1 (table7RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (12 + 1))
          ≤ (((tailHiFix (table7RLo.getD (12 + 1) 0).1
              (table7RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 12) : ℚ) : ℝ) - ((tailHi (rLo7 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 12) - tailLo (rHi7 (12 + 1))
        ≤ (((cellHiZ7 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 12)
          ≤ (((tailHiFix (table7RLo.getD 12 0).1
              (table7RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (12 + 1) 0).1
            (table7RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 12) : ℚ) : ℝ) - ((tailLo (rHi7 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_13 :
    max 0 ((((table7CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 13 0 = cellLoZ7 13 := rfl
  have hCH : table7CellHi.getD 13 0 = cellHiZ7 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 13) (rAHi := rHi7 13)
    (rBLo := rLo7 (13 + 1)) (rBHi := rHi7 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 13) - tailHi (rLo7 (13 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 13 0).1 (table7RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (13 + 1))
          ≤ (((tailHiFix (table7RLo.getD (13 + 1) 0).1
              (table7RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 13) : ℚ) : ℝ) - ((tailHi (rLo7 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 13) - tailLo (rHi7 (13 + 1))
        ≤ (((cellHiZ7 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 13)
          ≤ (((tailHiFix (table7RLo.getD 13 0).1
              (table7RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (13 + 1) 0).1
            (table7RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 13) : ℚ) : ℝ) - ((tailLo (rHi7 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_14 :
    max 0 ((((table7CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 14 0 = cellLoZ7 14 := rfl
  have hCH : table7CellHi.getD 14 0 = cellHiZ7 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 14) (rAHi := rHi7 14)
    (rBLo := rLo7 (14 + 1)) (rBHi := rHi7 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 14) - tailHi (rLo7 (14 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 14 0).1 (table7RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (14 + 1))
          ≤ (((tailHiFix (table7RLo.getD (14 + 1) 0).1
              (table7RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 14) : ℚ) : ℝ) - ((tailHi (rLo7 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 14) - tailLo (rHi7 (14 + 1))
        ≤ (((cellHiZ7 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 14)
          ≤ (((tailHiFix (table7RLo.getD 14 0).1
              (table7RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (14 + 1) 0).1
            (table7RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 14) : ℚ) : ℝ) - ((tailLo (rHi7 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_15 :
    max 0 ((((table7CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 15 0 = cellLoZ7 15 := rfl
  have hCH : table7CellHi.getD 15 0 = cellHiZ7 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 15) (rAHi := rHi7 15)
    (rBLo := rLo7 (15 + 1)) (rBHi := rHi7 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 15) - tailHi (rLo7 (15 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 15 0).1 (table7RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (15 + 1))
          ≤ (((tailHiFix (table7RLo.getD (15 + 1) 0).1
              (table7RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 15) : ℚ) : ℝ) - ((tailHi (rLo7 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 15) - tailLo (rHi7 (15 + 1))
        ≤ (((cellHiZ7 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 15)
          ≤ (((tailHiFix (table7RLo.getD 15 0).1
              (table7RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (15 + 1) 0).1
            (table7RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 15) : ℚ) : ℝ) - ((tailLo (rHi7 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_16 :
    max 0 ((((table7CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 16 0 = cellLoZ7 16 := rfl
  have hCH : table7CellHi.getD 16 0 = cellHiZ7 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 16) (rAHi := rHi7 16)
    (rBLo := rLo7 (16 + 1)) (rBHi := rHi7 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 16) - tailHi (rLo7 (16 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 16 0).1 (table7RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (16 + 1))
          ≤ (((tailHiFix (table7RLo.getD (16 + 1) 0).1
              (table7RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 16) : ℚ) : ℝ) - ((tailHi (rLo7 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 16) - tailLo (rHi7 (16 + 1))
        ≤ (((cellHiZ7 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 16)
          ≤ (((tailHiFix (table7RLo.getD 16 0).1
              (table7RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (16 + 1) 0).1
            (table7RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 16) : ℚ) : ℝ) - ((tailLo (rHi7 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_17 :
    max 0 ((((table7CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 17 0 = cellLoZ7 17 := rfl
  have hCH : table7CellHi.getD 17 0 = cellHiZ7 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 17) (rAHi := rHi7 17)
    (rBLo := rLo7 (17 + 1)) (rBHi := rHi7 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 17) - tailHi (rLo7 (17 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 17 0).1 (table7RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (17 + 1))
          ≤ (((tailHiFix (table7RLo.getD (17 + 1) 0).1
              (table7RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 17) : ℚ) : ℝ) - ((tailHi (rLo7 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 17) - tailLo (rHi7 (17 + 1))
        ≤ (((cellHiZ7 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 17)
          ≤ (((tailHiFix (table7RLo.getD 17 0).1
              (table7RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (17 + 1) 0).1
            (table7RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 17) : ℚ) : ℝ) - ((tailLo (rHi7 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_18 :
    max 0 ((((table7CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 18 0 = cellLoZ7 18 := rfl
  have hCH : table7CellHi.getD 18 0 = cellHiZ7 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 18) (rAHi := rHi7 18)
    (rBLo := rLo7 (18 + 1)) (rBHi := rHi7 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 18) - tailHi (rLo7 (18 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 18 0).1 (table7RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (18 + 1))
          ≤ (((tailHiFix (table7RLo.getD (18 + 1) 0).1
              (table7RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 18) : ℚ) : ℝ) - ((tailHi (rLo7 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 18) - tailLo (rHi7 (18 + 1))
        ≤ (((cellHiZ7 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 18)
          ≤ (((tailHiFix (table7RLo.getD 18 0).1
              (table7RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (18 + 1) 0).1
            (table7RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 18) : ℚ) : ℝ) - ((tailLo (rHi7 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_19 :
    max 0 ((((table7CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 19 0 = cellLoZ7 19 := rfl
  have hCH : table7CellHi.getD 19 0 = cellHiZ7 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 19) (rAHi := rHi7 19)
    (rBLo := rLo7 (19 + 1)) (rBHi := rHi7 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 19) - tailHi (rLo7 (19 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 19 0).1 (table7RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (19 + 1))
          ≤ (((tailHiFix (table7RLo.getD (19 + 1) 0).1
              (table7RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 19) : ℚ) : ℝ) - ((tailHi (rLo7 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 19) - tailLo (rHi7 (19 + 1))
        ≤ (((cellHiZ7 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 19)
          ≤ (((tailHiFix (table7RLo.getD 19 0).1
              (table7RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (19 + 1) 0).1
            (table7RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 19) : ℚ) : ℝ) - ((tailLo (rHi7 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_20 :
    max 0 ((((table7CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 20 0 = cellLoZ7 20 := rfl
  have hCH : table7CellHi.getD 20 0 = cellHiZ7 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 20) (rAHi := rHi7 20)
    (rBLo := rLo7 (20 + 1)) (rBHi := rHi7 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 20) - tailHi (rLo7 (20 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 20 0).1 (table7RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (20 + 1))
          ≤ (((tailHiFix (table7RLo.getD (20 + 1) 0).1
              (table7RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 20) : ℚ) : ℝ) - ((tailHi (rLo7 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 20) - tailLo (rHi7 (20 + 1))
        ≤ (((cellHiZ7 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 20)
          ≤ (((tailHiFix (table7RLo.getD 20 0).1
              (table7RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (20 + 1) 0).1
            (table7RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 20) : ℚ) : ℝ) - ((tailLo (rHi7 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_21 :
    max 0 ((((table7CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 21 0 = cellLoZ7 21 := rfl
  have hCH : table7CellHi.getD 21 0 = cellHiZ7 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 21) (rAHi := rHi7 21)
    (rBLo := rLo7 (21 + 1)) (rBHi := rHi7 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 21) - tailHi (rLo7 (21 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 21 0).1 (table7RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (21 + 1))
          ≤ (((tailHiFix (table7RLo.getD (21 + 1) 0).1
              (table7RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 21) : ℚ) : ℝ) - ((tailHi (rLo7 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 21) - tailLo (rHi7 (21 + 1))
        ≤ (((cellHiZ7 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 21)
          ≤ (((tailHiFix (table7RLo.getD 21 0).1
              (table7RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (21 + 1) 0).1
            (table7RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 21) : ℚ) : ℝ) - ((tailLo (rHi7 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_22 :
    max 0 ((((table7CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 22 0 = cellLoZ7 22 := rfl
  have hCH : table7CellHi.getD 22 0 = cellHiZ7 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 22) (rAHi := rHi7 22)
    (rBLo := rLo7 (22 + 1)) (rBHi := rHi7 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 22) - tailHi (rLo7 (22 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 22 0).1 (table7RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (22 + 1))
          ≤ (((tailHiFix (table7RLo.getD (22 + 1) 0).1
              (table7RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 22) : ℚ) : ℝ) - ((tailHi (rLo7 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 22) - tailLo (rHi7 (22 + 1))
        ≤ (((cellHiZ7 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 22)
          ≤ (((tailHiFix (table7RLo.getD 22 0).1
              (table7RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (22 + 1) 0).1
            (table7RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 22) : ℚ) : ℝ) - ((tailLo (rHi7 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_23 :
    max 0 ((((table7CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 23 0 = cellLoZ7 23 := rfl
  have hCH : table7CellHi.getD 23 0 = cellHiZ7 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 23) (rAHi := rHi7 23)
    (rBLo := rLo7 (23 + 1)) (rBHi := rHi7 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 23) - tailHi (rLo7 (23 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 23 0).1 (table7RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (23 + 1))
          ≤ (((tailHiFix (table7RLo.getD (23 + 1) 0).1
              (table7RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 23) : ℚ) : ℝ) - ((tailHi (rLo7 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 23) - tailLo (rHi7 (23 + 1))
        ≤ (((cellHiZ7 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 23)
          ≤ (((tailHiFix (table7RLo.getD 23 0).1
              (table7RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (23 + 1) 0).1
            (table7RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 23) : ℚ) : ℝ) - ((tailLo (rHi7 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_24 :
    max 0 ((((table7CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 24 0 = cellLoZ7 24 := rfl
  have hCH : table7CellHi.getD 24 0 = cellHiZ7 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 24) (rAHi := rHi7 24)
    (rBLo := rLo7 (24 + 1)) (rBHi := rHi7 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 24) - tailHi (rLo7 (24 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 24 0).1 (table7RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (24 + 1))
          ≤ (((tailHiFix (table7RLo.getD (24 + 1) 0).1
              (table7RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 24) : ℚ) : ℝ) - ((tailHi (rLo7 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 24) - tailLo (rHi7 (24 + 1))
        ≤ (((cellHiZ7 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 24)
          ≤ (((tailHiFix (table7RLo.getD 24 0).1
              (table7RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (24 + 1) 0).1
            (table7RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 24) : ℚ) : ℝ) - ((tailLo (rHi7 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_25 :
    max 0 ((((table7CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 25 0 = cellLoZ7 25 := rfl
  have hCH : table7CellHi.getD 25 0 = cellHiZ7 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 25) (rAHi := rHi7 25)
    (rBLo := rLo7 (25 + 1)) (rBHi := rHi7 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 25) - tailHi (rLo7 (25 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 25 0).1 (table7RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (25 + 1))
          ≤ (((tailHiFix (table7RLo.getD (25 + 1) 0).1
              (table7RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 25) : ℚ) : ℝ) - ((tailHi (rLo7 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 25) - tailLo (rHi7 (25 + 1))
        ≤ (((cellHiZ7 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 25)
          ≤ (((tailHiFix (table7RLo.getD 25 0).1
              (table7RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (25 + 1) 0).1
            (table7RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 25) : ℚ) : ℝ) - ((tailLo (rHi7 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_26 :
    max 0 ((((table7CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 26 0 = cellLoZ7 26 := rfl
  have hCH : table7CellHi.getD 26 0 = cellHiZ7 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 26) (rAHi := rHi7 26)
    (rBLo := rLo7 (26 + 1)) (rBHi := rHi7 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 26) - tailHi (rLo7 (26 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 26 0).1 (table7RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (26 + 1))
          ≤ (((tailHiFix (table7RLo.getD (26 + 1) 0).1
              (table7RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 26) : ℚ) : ℝ) - ((tailHi (rLo7 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 26) - tailLo (rHi7 (26 + 1))
        ≤ (((cellHiZ7 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 26)
          ≤ (((tailHiFix (table7RLo.getD 26 0).1
              (table7RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (26 + 1) 0).1
            (table7RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 26) : ℚ) : ℝ) - ((tailLo (rHi7 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_27 :
    max 0 ((((table7CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 27 0 = cellLoZ7 27 := rfl
  have hCH : table7CellHi.getD 27 0 = cellHiZ7 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 27) (rAHi := rHi7 27)
    (rBLo := rLo7 (27 + 1)) (rBHi := rHi7 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 27) - tailHi (rLo7 (27 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 27 0).1 (table7RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (27 + 1))
          ≤ (((tailHiFix (table7RLo.getD (27 + 1) 0).1
              (table7RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 27) : ℚ) : ℝ) - ((tailHi (rLo7 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 27) - tailLo (rHi7 (27 + 1))
        ≤ (((cellHiZ7 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 27)
          ≤ (((tailHiFix (table7RLo.getD 27 0).1
              (table7RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (27 + 1) 0).1
            (table7RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 27) : ℚ) : ℝ) - ((tailLo (rHi7 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_28 :
    max 0 ((((table7CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 28 0 = cellLoZ7 28 := rfl
  have hCH : table7CellHi.getD 28 0 = cellHiZ7 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 28) (rAHi := rHi7 28)
    (rBLo := rLo7 (28 + 1)) (rBHi := rHi7 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 28) - tailHi (rLo7 (28 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 28 0).1 (table7RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (28 + 1))
          ≤ (((tailHiFix (table7RLo.getD (28 + 1) 0).1
              (table7RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 28) : ℚ) : ℝ) - ((tailHi (rLo7 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 28) - tailLo (rHi7 (28 + 1))
        ≤ (((cellHiZ7 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 28)
          ≤ (((tailHiFix (table7RLo.getD 28 0).1
              (table7RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (28 + 1) 0).1
            (table7RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 28) : ℚ) : ℝ) - ((tailLo (rHi7 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_29 :
    max 0 ((((table7CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 29 0 = cellLoZ7 29 := rfl
  have hCH : table7CellHi.getD 29 0 = cellHiZ7 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 29) (rAHi := rHi7 29)
    (rBLo := rLo7 (29 + 1)) (rBHi := rHi7 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 29) - tailHi (rLo7 (29 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 29 0).1 (table7RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (29 + 1))
          ≤ (((tailHiFix (table7RLo.getD (29 + 1) 0).1
              (table7RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 29) : ℚ) : ℝ) - ((tailHi (rLo7 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 29) - tailLo (rHi7 (29 + 1))
        ≤ (((cellHiZ7 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 29)
          ≤ (((tailHiFix (table7RLo.getD 29 0).1
              (table7RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (29 + 1) 0).1
            (table7RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 29) : ℚ) : ℝ) - ((tailLo (rHi7 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_30 :
    max 0 ((((table7CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 30 0 = cellLoZ7 30 := rfl
  have hCH : table7CellHi.getD 30 0 = cellHiZ7 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 30) (rAHi := rHi7 30)
    (rBLo := rLo7 (30 + 1)) (rBHi := rHi7 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 30) - tailHi (rLo7 (30 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 30 0).1 (table7RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (30 + 1))
          ≤ (((tailHiFix (table7RLo.getD (30 + 1) 0).1
              (table7RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 30) : ℚ) : ℝ) - ((tailHi (rLo7 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 30) - tailLo (rHi7 (30 + 1))
        ≤ (((cellHiZ7 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 30)
          ≤ (((tailHiFix (table7RLo.getD 30 0).1
              (table7RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (30 + 1) 0).1
            (table7RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 30) : ℚ) : ℝ) - ((tailLo (rHi7 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_31 :
    max 0 ((((table7CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 31 0 = cellLoZ7 31 := rfl
  have hCH : table7CellHi.getD 31 0 = cellHiZ7 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 31) (rAHi := rHi7 31)
    (rBLo := rLo7 (31 + 1)) (rBHi := rHi7 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 31) - tailHi (rLo7 (31 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 31 0).1 (table7RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (31 + 1))
          ≤ (((tailHiFix (table7RLo.getD (31 + 1) 0).1
              (table7RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 31) : ℚ) : ℝ) - ((tailHi (rLo7 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 31) - tailLo (rHi7 (31 + 1))
        ≤ (((cellHiZ7 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 31)
          ≤ (((tailHiFix (table7RLo.getD 31 0).1
              (table7RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (31 + 1) 0).1
            (table7RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 31) : ℚ) : ℝ) - ((tailLo (rHi7 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_32 :
    max 0 ((((table7CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 32 0 = cellLoZ7 32 := rfl
  have hCH : table7CellHi.getD 32 0 = cellHiZ7 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 32) (rAHi := rHi7 32)
    (rBLo := rLo7 (32 + 1)) (rBHi := rHi7 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 32) - tailHi (rLo7 (32 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 32 0).1 (table7RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (32 + 1))
          ≤ (((tailHiFix (table7RLo.getD (32 + 1) 0).1
              (table7RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 32) : ℚ) : ℝ) - ((tailHi (rLo7 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 32) - tailLo (rHi7 (32 + 1))
        ≤ (((cellHiZ7 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 32)
          ≤ (((tailHiFix (table7RLo.getD 32 0).1
              (table7RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (32 + 1) 0).1
            (table7RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 32) : ℚ) : ℝ) - ((tailLo (rHi7 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_33 :
    max 0 ((((table7CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 33 0 = cellLoZ7 33 := rfl
  have hCH : table7CellHi.getD 33 0 = cellHiZ7 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 33) (rAHi := rHi7 33)
    (rBLo := rLo7 (33 + 1)) (rBHi := rHi7 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 33) - tailHi (rLo7 (33 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 33 0).1 (table7RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (33 + 1))
          ≤ (((tailHiFix (table7RLo.getD (33 + 1) 0).1
              (table7RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 33) : ℚ) : ℝ) - ((tailHi (rLo7 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 33) - tailLo (rHi7 (33 + 1))
        ≤ (((cellHiZ7 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 33)
          ≤ (((tailHiFix (table7RLo.getD 33 0).1
              (table7RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (33 + 1) 0).1
            (table7RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 33) : ℚ) : ℝ) - ((tailLo (rHi7 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_34 :
    max 0 ((((table7CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 34 0 = cellLoZ7 34 := rfl
  have hCH : table7CellHi.getD 34 0 = cellHiZ7 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 34) (rAHi := rHi7 34)
    (rBLo := rLo7 (34 + 1)) (rBHi := rHi7 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 34) - tailHi (rLo7 (34 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 34 0).1 (table7RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (34 + 1))
          ≤ (((tailHiFix (table7RLo.getD (34 + 1) 0).1
              (table7RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 34) : ℚ) : ℝ) - ((tailHi (rLo7 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 34) - tailLo (rHi7 (34 + 1))
        ≤ (((cellHiZ7 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 34)
          ≤ (((tailHiFix (table7RLo.getD 34 0).1
              (table7RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (34 + 1) 0).1
            (table7RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 34) : ℚ) : ℝ) - ((tailLo (rHi7 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_35 :
    max 0 ((((table7CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 35 0 = cellLoZ7 35 := rfl
  have hCH : table7CellHi.getD 35 0 = cellHiZ7 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 35) (rAHi := rHi7 35)
    (rBLo := rLo7 (35 + 1)) (rBHi := rHi7 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 35) - tailHi (rLo7 (35 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 35 0).1 (table7RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (35 + 1))
          ≤ (((tailHiFix (table7RLo.getD (35 + 1) 0).1
              (table7RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 35) : ℚ) : ℝ) - ((tailHi (rLo7 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 35) - tailLo (rHi7 (35 + 1))
        ≤ (((cellHiZ7 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 35)
          ≤ (((tailHiFix (table7RLo.getD 35 0).1
              (table7RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (35 + 1) 0).1
            (table7RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 35) : ℚ) : ℝ) - ((tailLo (rHi7 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_36 :
    max 0 ((((table7CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 36 0 = cellLoZ7 36 := rfl
  have hCH : table7CellHi.getD 36 0 = cellHiZ7 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 36) (rAHi := rHi7 36)
    (rBLo := rLo7 (36 + 1)) (rBHi := rHi7 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 36) - tailHi (rLo7 (36 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 36 0).1 (table7RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (36 + 1))
          ≤ (((tailHiFix (table7RLo.getD (36 + 1) 0).1
              (table7RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 36) : ℚ) : ℝ) - ((tailHi (rLo7 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 36) - tailLo (rHi7 (36 + 1))
        ≤ (((cellHiZ7 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 36)
          ≤ (((tailHiFix (table7RLo.getD 36 0).1
              (table7RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (36 + 1) 0).1
            (table7RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 36) : ℚ) : ℝ) - ((tailLo (rHi7 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_37 :
    max 0 ((((table7CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 37 0 = cellLoZ7 37 := rfl
  have hCH : table7CellHi.getD 37 0 = cellHiZ7 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 37) (rAHi := rHi7 37)
    (rBLo := rLo7 (37 + 1)) (rBHi := rHi7 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 37) - tailHi (rLo7 (37 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 37 0).1 (table7RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (37 + 1))
          ≤ (((tailHiFix (table7RLo.getD (37 + 1) 0).1
              (table7RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 37) : ℚ) : ℝ) - ((tailHi (rLo7 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 37) - tailLo (rHi7 (37 + 1))
        ≤ (((cellHiZ7 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 37)
          ≤ (((tailHiFix (table7RLo.getD 37 0).1
              (table7RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (37 + 1) 0).1
            (table7RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 37) : ℚ) : ℝ) - ((tailLo (rHi7 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_38 :
    max 0 ((((table7CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 38 0 = cellLoZ7 38 := rfl
  have hCH : table7CellHi.getD 38 0 = cellHiZ7 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 38) (rAHi := rHi7 38)
    (rBLo := rLo7 (38 + 1)) (rBHi := rHi7 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 38) - tailHi (rLo7 (38 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 38 0).1 (table7RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (38 + 1))
          ≤ (((tailHiFix (table7RLo.getD (38 + 1) 0).1
              (table7RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 38) : ℚ) : ℝ) - ((tailHi (rLo7 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 38) - tailLo (rHi7 (38 + 1))
        ≤ (((cellHiZ7 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 38)
          ≤ (((tailHiFix (table7RLo.getD 38 0).1
              (table7RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (38 + 1) 0).1
            (table7RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 38) : ℚ) : ℝ) - ((tailLo (rHi7 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_39 :
    max 0 ((((table7CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 39 0 = cellLoZ7 39 := rfl
  have hCH : table7CellHi.getD 39 0 = cellHiZ7 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 39) (rAHi := rHi7 39)
    (rBLo := rLo7 (39 + 1)) (rBHi := rHi7 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 39) - tailHi (rLo7 (39 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 39 0).1 (table7RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (39 + 1))
          ≤ (((tailHiFix (table7RLo.getD (39 + 1) 0).1
              (table7RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 39) : ℚ) : ℝ) - ((tailHi (rLo7 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 39) - tailLo (rHi7 (39 + 1))
        ≤ (((cellHiZ7 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 39)
          ≤ (((tailHiFix (table7RLo.getD 39 0).1
              (table7RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (39 + 1) 0).1
            (table7RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 39) : ℚ) : ℝ) - ((tailLo (rHi7 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_40 :
    max 0 ((((table7CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 40 0 = cellLoZ7 40 := rfl
  have hCH : table7CellHi.getD 40 0 = cellHiZ7 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 40) (rAHi := rHi7 40)
    (rBLo := rLo7 (40 + 1)) (rBHi := rHi7 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 40) - tailHi (rLo7 (40 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 40 0).1 (table7RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (40 + 1))
          ≤ (((tailHiFix (table7RLo.getD (40 + 1) 0).1
              (table7RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 40) : ℚ) : ℝ) - ((tailHi (rLo7 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 40) - tailLo (rHi7 (40 + 1))
        ≤ (((cellHiZ7 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 40)
          ≤ (((tailHiFix (table7RLo.getD 40 0).1
              (table7RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (40 + 1) 0).1
            (table7RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 40) : ℚ) : ℝ) - ((tailLo (rHi7 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_41 :
    max 0 ((((table7CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 41 0 = cellLoZ7 41 := rfl
  have hCH : table7CellHi.getD 41 0 = cellHiZ7 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 41) (rAHi := rHi7 41)
    (rBLo := rLo7 (41 + 1)) (rBHi := rHi7 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 41) - tailHi (rLo7 (41 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 41 0).1 (table7RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (41 + 1))
          ≤ (((tailHiFix (table7RLo.getD (41 + 1) 0).1
              (table7RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 41) : ℚ) : ℝ) - ((tailHi (rLo7 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 41) - tailLo (rHi7 (41 + 1))
        ≤ (((cellHiZ7 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 41)
          ≤ (((tailHiFix (table7RLo.getD 41 0).1
              (table7RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (41 + 1) 0).1
            (table7RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 41) : ℚ) : ℝ) - ((tailLo (rHi7 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_42 :
    max 0 ((((table7CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 42 0 = cellLoZ7 42 := rfl
  have hCH : table7CellHi.getD 42 0 = cellHiZ7 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 42) (rAHi := rHi7 42)
    (rBLo := rLo7 (42 + 1)) (rBHi := rHi7 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 42) - tailHi (rLo7 (42 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 42 0).1 (table7RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (42 + 1))
          ≤ (((tailHiFix (table7RLo.getD (42 + 1) 0).1
              (table7RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 42) : ℚ) : ℝ) - ((tailHi (rLo7 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 42) - tailLo (rHi7 (42 + 1))
        ≤ (((cellHiZ7 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 42)
          ≤ (((tailHiFix (table7RLo.getD 42 0).1
              (table7RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (42 + 1) 0).1
            (table7RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 42) : ℚ) : ℝ) - ((tailLo (rHi7 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_43 :
    max 0 ((((table7CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 43 0 = cellLoZ7 43 := rfl
  have hCH : table7CellHi.getD 43 0 = cellHiZ7 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 43) (rAHi := rHi7 43)
    (rBLo := rLo7 (43 + 1)) (rBHi := rHi7 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 43) - tailHi (rLo7 (43 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 43 0).1 (table7RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (43 + 1))
          ≤ (((tailHiFix (table7RLo.getD (43 + 1) 0).1
              (table7RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 43) : ℚ) : ℝ) - ((tailHi (rLo7 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 43) - tailLo (rHi7 (43 + 1))
        ≤ (((cellHiZ7 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 43)
          ≤ (((tailHiFix (table7RLo.getD 43 0).1
              (table7RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (43 + 1) 0).1
            (table7RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 43) : ℚ) : ℝ) - ((tailLo (rHi7 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_44 :
    max 0 ((((table7CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 44 0 = cellLoZ7 44 := rfl
  have hCH : table7CellHi.getD 44 0 = cellHiZ7 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 44) (rAHi := rHi7 44)
    (rBLo := rLo7 (44 + 1)) (rBHi := rHi7 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 44) - tailHi (rLo7 (44 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 44 0).1 (table7RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (44 + 1))
          ≤ (((tailHiFix (table7RLo.getD (44 + 1) 0).1
              (table7RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 44) : ℚ) : ℝ) - ((tailHi (rLo7 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 44) - tailLo (rHi7 (44 + 1))
        ≤ (((cellHiZ7 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 44)
          ≤ (((tailHiFix (table7RLo.getD 44 0).1
              (table7RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (44 + 1) 0).1
            (table7RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 44) : ℚ) : ℝ) - ((tailLo (rHi7 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_45 :
    max 0 ((((table7CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 45 0 = cellLoZ7 45 := rfl
  have hCH : table7CellHi.getD 45 0 = cellHiZ7 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 45) (rAHi := rHi7 45)
    (rBLo := rLo7 (45 + 1)) (rBHi := rHi7 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 45) - tailHi (rLo7 (45 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 45 0).1 (table7RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (45 + 1))
          ≤ (((tailHiFix (table7RLo.getD (45 + 1) 0).1
              (table7RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 45) : ℚ) : ℝ) - ((tailHi (rLo7 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 45) - tailLo (rHi7 (45 + 1))
        ≤ (((cellHiZ7 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 45)
          ≤ (((tailHiFix (table7RLo.getD 45 0).1
              (table7RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (45 + 1) 0).1
            (table7RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 45) : ℚ) : ℝ) - ((tailLo (rHi7 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_46 :
    max 0 ((((table7CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 46 0 = cellLoZ7 46 := rfl
  have hCH : table7CellHi.getD 46 0 = cellHiZ7 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 46) (rAHi := rHi7 46)
    (rBLo := rLo7 (46 + 1)) (rBHi := rHi7 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 46) - tailHi (rLo7 (46 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 46 0).1 (table7RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (46 + 1))
          ≤ (((tailHiFix (table7RLo.getD (46 + 1) 0).1
              (table7RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 46) : ℚ) : ℝ) - ((tailHi (rLo7 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 46) - tailLo (rHi7 (46 + 1))
        ≤ (((cellHiZ7 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 46)
          ≤ (((tailHiFix (table7RLo.getD 46 0).1
              (table7RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (46 + 1) 0).1
            (table7RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 46) : ℚ) : ℝ) - ((tailLo (rHi7 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_47 :
    max 0 ((((table7CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 47 0 = cellLoZ7 47 := rfl
  have hCH : table7CellHi.getD 47 0 = cellHiZ7 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 47) (rAHi := rHi7 47)
    (rBLo := rLo7 (47 + 1)) (rBHi := rHi7 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 47) - tailHi (rLo7 (47 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 47 0).1 (table7RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (47 + 1))
          ≤ (((tailHiFix (table7RLo.getD (47 + 1) 0).1
              (table7RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 47) : ℚ) : ℝ) - ((tailHi (rLo7 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 47) - tailLo (rHi7 (47 + 1))
        ≤ (((cellHiZ7 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 47)
          ≤ (((tailHiFix (table7RLo.getD 47 0).1
              (table7RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (47 + 1) 0).1
            (table7RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 47) : ℚ) : ℝ) - ((tailLo (rHi7 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_48 :
    max 0 ((((table7CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 48 0 = cellLoZ7 48 := rfl
  have hCH : table7CellHi.getD 48 0 = cellHiZ7 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 48) (rAHi := rHi7 48)
    (rBLo := rLo7 (48 + 1)) (rBHi := rHi7 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 48) - tailHi (rLo7 (48 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 48 0).1 (table7RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (48 + 1))
          ≤ (((tailHiFix (table7RLo.getD (48 + 1) 0).1
              (table7RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 48) : ℚ) : ℝ) - ((tailHi (rLo7 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 48) - tailLo (rHi7 (48 + 1))
        ≤ (((cellHiZ7 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 48)
          ≤ (((tailHiFix (table7RLo.getD 48 0).1
              (table7RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (48 + 1) 0).1
            (table7RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 48) : ℚ) : ℝ) - ((tailLo (rHi7 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_49 :
    max 0 ((((table7CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 49 0 = cellLoZ7 49 := rfl
  have hCH : table7CellHi.getD 49 0 = cellHiZ7 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 49) (rAHi := rHi7 49)
    (rBLo := rLo7 (49 + 1)) (rBHi := rHi7 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 49) - tailHi (rLo7 (49 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 49 0).1 (table7RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (49 + 1))
          ≤ (((tailHiFix (table7RLo.getD (49 + 1) 0).1
              (table7RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 49) : ℚ) : ℝ) - ((tailHi (rLo7 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 49) - tailLo (rHi7 (49 + 1))
        ≤ (((cellHiZ7 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 49)
          ≤ (((tailHiFix (table7RLo.getD 49 0).1
              (table7RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (49 + 1) 0).1
            (table7RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 49) : ℚ) : ℝ) - ((tailLo (rHi7 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_50 :
    max 0 ((((table7CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 50 0 = cellLoZ7 50 := rfl
  have hCH : table7CellHi.getD 50 0 = cellHiZ7 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 50) (rAHi := rHi7 50)
    (rBLo := rLo7 (50 + 1)) (rBHi := rHi7 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 50) - tailHi (rLo7 (50 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 50 0).1 (table7RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (50 + 1))
          ≤ (((tailHiFix (table7RLo.getD (50 + 1) 0).1
              (table7RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 50) : ℚ) : ℝ) - ((tailHi (rLo7 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 50) - tailLo (rHi7 (50 + 1))
        ≤ (((cellHiZ7 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 50)
          ≤ (((tailHiFix (table7RLo.getD 50 0).1
              (table7RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (50 + 1) 0).1
            (table7RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 50) : ℚ) : ℝ) - ((tailLo (rHi7 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_51 :
    max 0 ((((table7CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 51 0 = cellLoZ7 51 := rfl
  have hCH : table7CellHi.getD 51 0 = cellHiZ7 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 51) (rAHi := rHi7 51)
    (rBLo := rLo7 (51 + 1)) (rBHi := rHi7 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 51) - tailHi (rLo7 (51 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 51 0).1 (table7RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (51 + 1))
          ≤ (((tailHiFix (table7RLo.getD (51 + 1) 0).1
              (table7RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 51) : ℚ) : ℝ) - ((tailHi (rLo7 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 51) - tailLo (rHi7 (51 + 1))
        ≤ (((cellHiZ7 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 51)
          ≤ (((tailHiFix (table7RLo.getD 51 0).1
              (table7RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (51 + 1) 0).1
            (table7RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 51) : ℚ) : ℝ) - ((tailLo (rHi7 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_52 :
    max 0 ((((table7CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 52 0 = cellLoZ7 52 := rfl
  have hCH : table7CellHi.getD 52 0 = cellHiZ7 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 52) (rAHi := rHi7 52)
    (rBLo := rLo7 (52 + 1)) (rBHi := rHi7 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 52) - tailHi (rLo7 (52 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 52 0).1 (table7RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (52 + 1))
          ≤ (((tailHiFix (table7RLo.getD (52 + 1) 0).1
              (table7RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 52) : ℚ) : ℝ) - ((tailHi (rLo7 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 52) - tailLo (rHi7 (52 + 1))
        ≤ (((cellHiZ7 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 52)
          ≤ (((tailHiFix (table7RLo.getD 52 0).1
              (table7RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (52 + 1) 0).1
            (table7RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 52) : ℚ) : ℝ) - ((tailLo (rHi7 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_53 :
    max 0 ((((table7CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 53 0 = cellLoZ7 53 := rfl
  have hCH : table7CellHi.getD 53 0 = cellHiZ7 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 53) (rAHi := rHi7 53)
    (rBLo := rLo7 (53 + 1)) (rBHi := rHi7 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 53) - tailHi (rLo7 (53 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 53 0).1 (table7RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (53 + 1))
          ≤ (((tailHiFix (table7RLo.getD (53 + 1) 0).1
              (table7RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 53) : ℚ) : ℝ) - ((tailHi (rLo7 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 53) - tailLo (rHi7 (53 + 1))
        ≤ (((cellHiZ7 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 53)
          ≤ (((tailHiFix (table7RLo.getD 53 0).1
              (table7RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (53 + 1) 0).1
            (table7RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 53) : ℚ) : ℝ) - ((tailLo (rHi7 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_54 :
    max 0 ((((table7CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 54 0 = cellLoZ7 54 := rfl
  have hCH : table7CellHi.getD 54 0 = cellHiZ7 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 54) (rAHi := rHi7 54)
    (rBLo := rLo7 (54 + 1)) (rBHi := rHi7 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 54) - tailHi (rLo7 (54 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 54 0).1 (table7RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (54 + 1))
          ≤ (((tailHiFix (table7RLo.getD (54 + 1) 0).1
              (table7RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 54) : ℚ) : ℝ) - ((tailHi (rLo7 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 54) - tailLo (rHi7 (54 + 1))
        ≤ (((cellHiZ7 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 54)
          ≤ (((tailHiFix (table7RLo.getD 54 0).1
              (table7RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (54 + 1) 0).1
            (table7RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 54) : ℚ) : ℝ) - ((tailLo (rHi7 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_55 :
    max 0 ((((table7CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 55 0 = cellLoZ7 55 := rfl
  have hCH : table7CellHi.getD 55 0 = cellHiZ7 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 55) (rAHi := rHi7 55)
    (rBLo := rLo7 (55 + 1)) (rBHi := rHi7 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 55) - tailHi (rLo7 (55 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 55 0).1 (table7RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (55 + 1))
          ≤ (((tailHiFix (table7RLo.getD (55 + 1) 0).1
              (table7RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 55) : ℚ) : ℝ) - ((tailHi (rLo7 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 55) - tailLo (rHi7 (55 + 1))
        ≤ (((cellHiZ7 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 55)
          ≤ (((tailHiFix (table7RLo.getD 55 0).1
              (table7RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (55 + 1) 0).1
            (table7RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 55) : ℚ) : ℝ) - ((tailLo (rHi7 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_56 :
    max 0 ((((table7CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 56 0 = cellLoZ7 56 := rfl
  have hCH : table7CellHi.getD 56 0 = cellHiZ7 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 56) (rAHi := rHi7 56)
    (rBLo := rLo7 (56 + 1)) (rBHi := rHi7 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 56) - tailHi (rLo7 (56 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 56 0).1 (table7RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (56 + 1))
          ≤ (((tailHiFix (table7RLo.getD (56 + 1) 0).1
              (table7RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 56) : ℚ) : ℝ) - ((tailHi (rLo7 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 56) - tailLo (rHi7 (56 + 1))
        ≤ (((cellHiZ7 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 56)
          ≤ (((tailHiFix (table7RLo.getD 56 0).1
              (table7RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (56 + 1) 0).1
            (table7RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 56) : ℚ) : ℝ) - ((tailLo (rHi7 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_57 :
    max 0 ((((table7CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 57 0 = cellLoZ7 57 := rfl
  have hCH : table7CellHi.getD 57 0 = cellHiZ7 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 57) (rAHi := rHi7 57)
    (rBLo := rLo7 (57 + 1)) (rBHi := rHi7 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 57) - tailHi (rLo7 (57 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 57 0).1 (table7RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (57 + 1))
          ≤ (((tailHiFix (table7RLo.getD (57 + 1) 0).1
              (table7RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 57) : ℚ) : ℝ) - ((tailHi (rLo7 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 57) - tailLo (rHi7 (57 + 1))
        ≤ (((cellHiZ7 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 57)
          ≤ (((tailHiFix (table7RLo.getD 57 0).1
              (table7RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (57 + 1) 0).1
            (table7RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 57) : ℚ) : ℝ) - ((tailLo (rHi7 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_58 :
    max 0 ((((table7CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 58 0 = cellLoZ7 58 := rfl
  have hCH : table7CellHi.getD 58 0 = cellHiZ7 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 58) (rAHi := rHi7 58)
    (rBLo := rLo7 (58 + 1)) (rBHi := rHi7 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 58) - tailHi (rLo7 (58 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 58 0).1 (table7RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (58 + 1))
          ≤ (((tailHiFix (table7RLo.getD (58 + 1) 0).1
              (table7RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 58) : ℚ) : ℝ) - ((tailHi (rLo7 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 58) - tailLo (rHi7 (58 + 1))
        ≤ (((cellHiZ7 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 58)
          ≤ (((tailHiFix (table7RLo.getD 58 0).1
              (table7RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (58 + 1) 0).1
            (table7RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 58) : ℚ) : ℝ) - ((tailLo (rHi7 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_59 :
    max 0 ((((table7CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 59 0 = cellLoZ7 59 := rfl
  have hCH : table7CellHi.getD 59 0 = cellHiZ7 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 59) (rAHi := rHi7 59)
    (rBLo := rLo7 (59 + 1)) (rBHi := rHi7 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 59) - tailHi (rLo7 (59 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 59 0).1 (table7RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (59 + 1))
          ≤ (((tailHiFix (table7RLo.getD (59 + 1) 0).1
              (table7RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 59) : ℚ) : ℝ) - ((tailHi (rLo7 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 59) - tailLo (rHi7 (59 + 1))
        ≤ (((cellHiZ7 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 59)
          ≤ (((tailHiFix (table7RLo.getD 59 0).1
              (table7RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (59 + 1) 0).1
            (table7RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 59) : ℚ) : ℝ) - ((tailLo (rHi7 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_60 :
    max 0 ((((table7CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 60 0 = cellLoZ7 60 := rfl
  have hCH : table7CellHi.getD 60 0 = cellHiZ7 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 60) (rAHi := rHi7 60)
    (rBLo := rLo7 (60 + 1)) (rBHi := rHi7 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 60) - tailHi (rLo7 (60 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 60 0).1 (table7RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (60 + 1))
          ≤ (((tailHiFix (table7RLo.getD (60 + 1) 0).1
              (table7RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 60) : ℚ) : ℝ) - ((tailHi (rLo7 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 60) - tailLo (rHi7 (60 + 1))
        ≤ (((cellHiZ7 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 60)
          ≤ (((tailHiFix (table7RLo.getD 60 0).1
              (table7RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (60 + 1) 0).1
            (table7RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 60) : ℚ) : ℝ) - ((tailLo (rHi7 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_61 :
    max 0 ((((table7CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 61 0 = cellLoZ7 61 := rfl
  have hCH : table7CellHi.getD 61 0 = cellHiZ7 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 61) (rAHi := rHi7 61)
    (rBLo := rLo7 (61 + 1)) (rBHi := rHi7 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 61) - tailHi (rLo7 (61 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 61 0).1 (table7RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (61 + 1))
          ≤ (((tailHiFix (table7RLo.getD (61 + 1) 0).1
              (table7RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 61) : ℚ) : ℝ) - ((tailHi (rLo7 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 61) - tailLo (rHi7 (61 + 1))
        ≤ (((cellHiZ7 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 61)
          ≤ (((tailHiFix (table7RLo.getD 61 0).1
              (table7RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (61 + 1) 0).1
            (table7RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 61) : ℚ) : ℝ) - ((tailLo (rHi7 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_62 :
    max 0 ((((table7CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 62 0 = cellLoZ7 62 := rfl
  have hCH : table7CellHi.getD 62 0 = cellHiZ7 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 62) (rAHi := rHi7 62)
    (rBLo := rLo7 (62 + 1)) (rBHi := rHi7 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 62) - tailHi (rLo7 (62 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 62 0).1 (table7RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (62 + 1))
          ≤ (((tailHiFix (table7RLo.getD (62 + 1) 0).1
              (table7RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 62) : ℚ) : ℝ) - ((tailHi (rLo7 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 62) - tailLo (rHi7 (62 + 1))
        ≤ (((cellHiZ7 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 62)
          ≤ (((tailHiFix (table7RLo.getD 62 0).1
              (table7RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (62 + 1) 0).1
            (table7RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 62) : ℚ) : ℝ) - ((tailLo (rHi7 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 7, cell `k`**: the mass of `{z | θ7 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table7CellLo[k]` / `table7CellHi[k]`. -/
theorem d2_cdf_cell7_63 :
    max 0 ((((table7CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta7 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table7CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table7CellLo.getD 63 0 = cellLoZ7 63 := rfl
  have hCH : table7CellHi.getD 63 0 = cellHiZ7 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
        (by norm_num) (by norm_num) d2_theta7_pos]
  have hALo : ((rLo7 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  have hBLo : ((rLo7 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (192/949 : ℝ)) (by norm_num) d2_theta7_pos
      d2_theta7_le ?_ ?_
    · norm_num [rLo7, table7RLo, List.getD]
    · unfold rLo7
      norm_num [table7RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)
      ≤ ((rHi7 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta7) (w := (227/1122 : ℝ)) (by norm_num) (by norm_num)
      d2_theta7_ge ?_ ?_
    · norm_num [rHi7, table7RHi, List.getD]
    · unfold rHi7
      norm_num [table7RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta7)
    (by norm_num) (by norm_num) d2_theta7_pos
    (rALo := rLo7 63) (rAHi := rHi7 63)
    (rBLo := rLo7 (63 + 1)) (rBHi := rHi7 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo7, table7RLo, List.getD])
    (by norm_num [rLo7, table7RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ7 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi7 63) - tailHi (rLo7 (63 + 1)) := by
      have h1 : (((tailLoFix (table7RHi.getD 63 0).1 (table7RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi7 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo7 (63 + 1))
          ≤ (((tailHiFix (table7RLo.getD (63 + 1) 0).1
              (table7RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ7 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi7 63) : ℚ) : ℝ) - ((tailHi (rLo7 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta7)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta7_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo7 63) - tailLo (rHi7 (63 + 1))
        ≤ (((cellHiZ7 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo7 63)
          ≤ (((tailHiFix (table7RLo.getD 63 0).1
              (table7RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table7RHi.getD (63 + 1) 0).1
            (table7RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi7 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ7]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo7 63) : ℚ) : ℝ) - ((tailLo (rHi7 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ7 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table7_cellHi_sum_eq :
    table7CellHi.sum = 10000309353248169203828848387314914545554 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table7_cellLo_sum_eq :
    table7CellLo.sum = 9999690646751830796171147612685085454445 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table7_cellLo_clamped_sum_eq :
    (table7CellLo.map (fun x => max 0 x)).sum = 9999690647395945560436438788091789404987 := by decide

end SteinGate
