/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-10 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 10 are bracketed by `D2CDFTable10`.

## Roadmap

- ✔ `d2_theta10_ge`, `d2_theta10_le`, `d2_theta10_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell10_0 … d2_cdf_cell10_63` — the 64 cell bounds.
- ✔ `table10_cellHi_sum_eq`, `table10_cellLo_sum_eq`,
  `table10_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable10

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 10 -/

/-- `1824/1693 ≤ d2_theta10`. -/
theorem d2_theta10_ge : (1824/1693 : ℝ) ≤ d2_theta10 := by
  have hb := d2_eigenvalues₀_bracket (10 : Fin 12)
  change (d2_bracketLo (10 : Fin 12) : ℝ) ≤ d2_theta10 ∧
    d2_theta10 ≤ (d2_bracketHi (10 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta10 ≤ 181/168`. -/
theorem d2_theta10_le : d2_theta10 ≤ (181/168 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (10 : Fin 12)
  change (d2_bracketLo (10 : Fin 12) : ℝ) ≤ d2_theta10 ∧
    d2_theta10 ≤ (d2_bracketHi (10 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta10 > 0`. -/
theorem d2_theta10_pos : 0 < d2_theta10 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1824/1693) d2_theta10_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo10 k = p/q` for the lower boundary bracket `(p, q) = table10RLo[k]`. -/
def rLo10 (k : ℕ) : ℚ :=
  ((table10RLo.getD k 0).1 : ℚ) / ((table10RLo.getD k 0).2 : ℚ)

/-- `rHi10 k = p/q` for the upper boundary bracket `(p, q) = table10RHi[k]`. -/
def rHi10 (k : ℕ) : ℚ :=
  ((table10RHi.getD k 0).1 : ℚ) / ((table10RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ10 (k : ℕ) : ℤ :=
  (tailLoFix (table10RHi.getD k 0).1 (table10RHi.getD k 0).2).lo
    - (tailHiFix (table10RLo.getD (k+1) 0).1 (table10RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ10 (k : ℕ) : ℤ :=
  (tailHiFix (table10RLo.getD k 0).1 (table10RLo.getD k 0).2).hi
    - (tailLoFix (table10RHi.getD (k+1) 0).1 (table10RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_0 :
    max 0 ((((table10CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 0 0 = cellLoZ10 0 := rfl
  have hCH : table10CellHi.getD 0 0 = cellHiZ10 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 0) (rAHi := rHi10 0)
    (rBLo := rLo10 (0 + 1)) (rBHi := rHi10 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 0) - tailHi (rLo10 (0 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 0 0).1 (table10RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (0 + 1))
          ≤ (((tailHiFix (table10RLo.getD (0 + 1) 0).1
              (table10RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 0) : ℚ) : ℝ) - ((tailHi (rLo10 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 0) - tailLo (rHi10 (0 + 1))
        ≤ (((cellHiZ10 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 0)
          ≤ (((tailHiFix (table10RLo.getD 0 0).1
              (table10RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (0 + 1) 0).1
            (table10RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 0) : ℚ) : ℝ) - ((tailLo (rHi10 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_1 :
    max 0 ((((table10CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 1 0 = cellLoZ10 1 := rfl
  have hCH : table10CellHi.getD 1 0 = cellHiZ10 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 1) (rAHi := rHi10 1)
    (rBLo := rLo10 (1 + 1)) (rBHi := rHi10 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 1) - tailHi (rLo10 (1 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 1 0).1 (table10RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (1 + 1))
          ≤ (((tailHiFix (table10RLo.getD (1 + 1) 0).1
              (table10RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 1) : ℚ) : ℝ) - ((tailHi (rLo10 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 1) - tailLo (rHi10 (1 + 1))
        ≤ (((cellHiZ10 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 1)
          ≤ (((tailHiFix (table10RLo.getD 1 0).1
              (table10RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (1 + 1) 0).1
            (table10RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 1) : ℚ) : ℝ) - ((tailLo (rHi10 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_2 :
    max 0 ((((table10CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 2 0 = cellLoZ10 2 := rfl
  have hCH : table10CellHi.getD 2 0 = cellHiZ10 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 2) (rAHi := rHi10 2)
    (rBLo := rLo10 (2 + 1)) (rBHi := rHi10 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 2) - tailHi (rLo10 (2 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 2 0).1 (table10RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (2 + 1))
          ≤ (((tailHiFix (table10RLo.getD (2 + 1) 0).1
              (table10RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 2) : ℚ) : ℝ) - ((tailHi (rLo10 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 2) - tailLo (rHi10 (2 + 1))
        ≤ (((cellHiZ10 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 2)
          ≤ (((tailHiFix (table10RLo.getD 2 0).1
              (table10RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (2 + 1) 0).1
            (table10RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 2) : ℚ) : ℝ) - ((tailLo (rHi10 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_3 :
    max 0 ((((table10CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 3 0 = cellLoZ10 3 := rfl
  have hCH : table10CellHi.getD 3 0 = cellHiZ10 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 3) (rAHi := rHi10 3)
    (rBLo := rLo10 (3 + 1)) (rBHi := rHi10 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 3) - tailHi (rLo10 (3 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 3 0).1 (table10RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (3 + 1))
          ≤ (((tailHiFix (table10RLo.getD (3 + 1) 0).1
              (table10RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 3) : ℚ) : ℝ) - ((tailHi (rLo10 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 3) - tailLo (rHi10 (3 + 1))
        ≤ (((cellHiZ10 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 3)
          ≤ (((tailHiFix (table10RLo.getD 3 0).1
              (table10RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (3 + 1) 0).1
            (table10RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 3) : ℚ) : ℝ) - ((tailLo (rHi10 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_4 :
    max 0 ((((table10CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 4 0 = cellLoZ10 4 := rfl
  have hCH : table10CellHi.getD 4 0 = cellHiZ10 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 4) (rAHi := rHi10 4)
    (rBLo := rLo10 (4 + 1)) (rBHi := rHi10 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 4) - tailHi (rLo10 (4 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 4 0).1 (table10RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (4 + 1))
          ≤ (((tailHiFix (table10RLo.getD (4 + 1) 0).1
              (table10RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 4) : ℚ) : ℝ) - ((tailHi (rLo10 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 4) - tailLo (rHi10 (4 + 1))
        ≤ (((cellHiZ10 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 4)
          ≤ (((tailHiFix (table10RLo.getD 4 0).1
              (table10RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (4 + 1) 0).1
            (table10RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 4) : ℚ) : ℝ) - ((tailLo (rHi10 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_5 :
    max 0 ((((table10CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 5 0 = cellLoZ10 5 := rfl
  have hCH : table10CellHi.getD 5 0 = cellHiZ10 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 5) (rAHi := rHi10 5)
    (rBLo := rLo10 (5 + 1)) (rBHi := rHi10 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 5) - tailHi (rLo10 (5 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 5 0).1 (table10RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (5 + 1))
          ≤ (((tailHiFix (table10RLo.getD (5 + 1) 0).1
              (table10RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 5) : ℚ) : ℝ) - ((tailHi (rLo10 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 5) - tailLo (rHi10 (5 + 1))
        ≤ (((cellHiZ10 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 5)
          ≤ (((tailHiFix (table10RLo.getD 5 0).1
              (table10RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (5 + 1) 0).1
            (table10RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 5) : ℚ) : ℝ) - ((tailLo (rHi10 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_6 :
    max 0 ((((table10CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 6 0 = cellLoZ10 6 := rfl
  have hCH : table10CellHi.getD 6 0 = cellHiZ10 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 6) (rAHi := rHi10 6)
    (rBLo := rLo10 (6 + 1)) (rBHi := rHi10 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 6) - tailHi (rLo10 (6 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 6 0).1 (table10RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (6 + 1))
          ≤ (((tailHiFix (table10RLo.getD (6 + 1) 0).1
              (table10RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 6) : ℚ) : ℝ) - ((tailHi (rLo10 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 6) - tailLo (rHi10 (6 + 1))
        ≤ (((cellHiZ10 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 6)
          ≤ (((tailHiFix (table10RLo.getD 6 0).1
              (table10RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (6 + 1) 0).1
            (table10RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 6) : ℚ) : ℝ) - ((tailLo (rHi10 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_7 :
    max 0 ((((table10CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 7 0 = cellLoZ10 7 := rfl
  have hCH : table10CellHi.getD 7 0 = cellHiZ10 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 7) (rAHi := rHi10 7)
    (rBLo := rLo10 (7 + 1)) (rBHi := rHi10 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 7) - tailHi (rLo10 (7 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 7 0).1 (table10RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (7 + 1))
          ≤ (((tailHiFix (table10RLo.getD (7 + 1) 0).1
              (table10RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 7) : ℚ) : ℝ) - ((tailHi (rLo10 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 7) - tailLo (rHi10 (7 + 1))
        ≤ (((cellHiZ10 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 7)
          ≤ (((tailHiFix (table10RLo.getD 7 0).1
              (table10RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (7 + 1) 0).1
            (table10RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 7) : ℚ) : ℝ) - ((tailLo (rHi10 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_8 :
    max 0 ((((table10CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 8 0 = cellLoZ10 8 := rfl
  have hCH : table10CellHi.getD 8 0 = cellHiZ10 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 8) (rAHi := rHi10 8)
    (rBLo := rLo10 (8 + 1)) (rBHi := rHi10 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 8) - tailHi (rLo10 (8 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 8 0).1 (table10RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (8 + 1))
          ≤ (((tailHiFix (table10RLo.getD (8 + 1) 0).1
              (table10RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 8) : ℚ) : ℝ) - ((tailHi (rLo10 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 8) - tailLo (rHi10 (8 + 1))
        ≤ (((cellHiZ10 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 8)
          ≤ (((tailHiFix (table10RLo.getD 8 0).1
              (table10RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (8 + 1) 0).1
            (table10RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 8) : ℚ) : ℝ) - ((tailLo (rHi10 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_9 :
    max 0 ((((table10CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 9 0 = cellLoZ10 9 := rfl
  have hCH : table10CellHi.getD 9 0 = cellHiZ10 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 9) (rAHi := rHi10 9)
    (rBLo := rLo10 (9 + 1)) (rBHi := rHi10 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 9) - tailHi (rLo10 (9 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 9 0).1 (table10RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (9 + 1))
          ≤ (((tailHiFix (table10RLo.getD (9 + 1) 0).1
              (table10RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 9) : ℚ) : ℝ) - ((tailHi (rLo10 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 9) - tailLo (rHi10 (9 + 1))
        ≤ (((cellHiZ10 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 9)
          ≤ (((tailHiFix (table10RLo.getD 9 0).1
              (table10RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (9 + 1) 0).1
            (table10RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 9) : ℚ) : ℝ) - ((tailLo (rHi10 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_10 :
    max 0 ((((table10CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 10 0 = cellLoZ10 10 := rfl
  have hCH : table10CellHi.getD 10 0 = cellHiZ10 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 10) (rAHi := rHi10 10)
    (rBLo := rLo10 (10 + 1)) (rBHi := rHi10 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 10) - tailHi (rLo10 (10 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 10 0).1 (table10RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (10 + 1))
          ≤ (((tailHiFix (table10RLo.getD (10 + 1) 0).1
              (table10RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 10) : ℚ) : ℝ) - ((tailHi (rLo10 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 10) - tailLo (rHi10 (10 + 1))
        ≤ (((cellHiZ10 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 10)
          ≤ (((tailHiFix (table10RLo.getD 10 0).1
              (table10RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (10 + 1) 0).1
            (table10RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 10) : ℚ) : ℝ) - ((tailLo (rHi10 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_11 :
    max 0 ((((table10CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 11 0 = cellLoZ10 11 := rfl
  have hCH : table10CellHi.getD 11 0 = cellHiZ10 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 11) (rAHi := rHi10 11)
    (rBLo := rLo10 (11 + 1)) (rBHi := rHi10 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 11) - tailHi (rLo10 (11 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 11 0).1 (table10RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (11 + 1))
          ≤ (((tailHiFix (table10RLo.getD (11 + 1) 0).1
              (table10RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 11) : ℚ) : ℝ) - ((tailHi (rLo10 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 11) - tailLo (rHi10 (11 + 1))
        ≤ (((cellHiZ10 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 11)
          ≤ (((tailHiFix (table10RLo.getD 11 0).1
              (table10RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (11 + 1) 0).1
            (table10RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 11) : ℚ) : ℝ) - ((tailLo (rHi10 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_12 :
    max 0 ((((table10CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 12 0 = cellLoZ10 12 := rfl
  have hCH : table10CellHi.getD 12 0 = cellHiZ10 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 12) (rAHi := rHi10 12)
    (rBLo := rLo10 (12 + 1)) (rBHi := rHi10 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 12) - tailHi (rLo10 (12 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 12 0).1 (table10RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (12 + 1))
          ≤ (((tailHiFix (table10RLo.getD (12 + 1) 0).1
              (table10RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 12) : ℚ) : ℝ) - ((tailHi (rLo10 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 12) - tailLo (rHi10 (12 + 1))
        ≤ (((cellHiZ10 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 12)
          ≤ (((tailHiFix (table10RLo.getD 12 0).1
              (table10RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (12 + 1) 0).1
            (table10RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 12) : ℚ) : ℝ) - ((tailLo (rHi10 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_13 :
    max 0 ((((table10CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 13 0 = cellLoZ10 13 := rfl
  have hCH : table10CellHi.getD 13 0 = cellHiZ10 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 13) (rAHi := rHi10 13)
    (rBLo := rLo10 (13 + 1)) (rBHi := rHi10 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 13) - tailHi (rLo10 (13 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 13 0).1 (table10RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (13 + 1))
          ≤ (((tailHiFix (table10RLo.getD (13 + 1) 0).1
              (table10RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 13) : ℚ) : ℝ) - ((tailHi (rLo10 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 13) - tailLo (rHi10 (13 + 1))
        ≤ (((cellHiZ10 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 13)
          ≤ (((tailHiFix (table10RLo.getD 13 0).1
              (table10RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (13 + 1) 0).1
            (table10RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 13) : ℚ) : ℝ) - ((tailLo (rHi10 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_14 :
    max 0 ((((table10CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 14 0 = cellLoZ10 14 := rfl
  have hCH : table10CellHi.getD 14 0 = cellHiZ10 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 14) (rAHi := rHi10 14)
    (rBLo := rLo10 (14 + 1)) (rBHi := rHi10 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 14) - tailHi (rLo10 (14 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 14 0).1 (table10RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (14 + 1))
          ≤ (((tailHiFix (table10RLo.getD (14 + 1) 0).1
              (table10RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 14) : ℚ) : ℝ) - ((tailHi (rLo10 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 14) - tailLo (rHi10 (14 + 1))
        ≤ (((cellHiZ10 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 14)
          ≤ (((tailHiFix (table10RLo.getD 14 0).1
              (table10RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (14 + 1) 0).1
            (table10RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 14) : ℚ) : ℝ) - ((tailLo (rHi10 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_15 :
    max 0 ((((table10CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 15 0 = cellLoZ10 15 := rfl
  have hCH : table10CellHi.getD 15 0 = cellHiZ10 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 15) (rAHi := rHi10 15)
    (rBLo := rLo10 (15 + 1)) (rBHi := rHi10 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 15) - tailHi (rLo10 (15 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 15 0).1 (table10RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (15 + 1))
          ≤ (((tailHiFix (table10RLo.getD (15 + 1) 0).1
              (table10RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 15) : ℚ) : ℝ) - ((tailHi (rLo10 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 15) - tailLo (rHi10 (15 + 1))
        ≤ (((cellHiZ10 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 15)
          ≤ (((tailHiFix (table10RLo.getD 15 0).1
              (table10RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (15 + 1) 0).1
            (table10RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 15) : ℚ) : ℝ) - ((tailLo (rHi10 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_16 :
    max 0 ((((table10CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 16 0 = cellLoZ10 16 := rfl
  have hCH : table10CellHi.getD 16 0 = cellHiZ10 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 16) (rAHi := rHi10 16)
    (rBLo := rLo10 (16 + 1)) (rBHi := rHi10 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 16) - tailHi (rLo10 (16 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 16 0).1 (table10RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (16 + 1))
          ≤ (((tailHiFix (table10RLo.getD (16 + 1) 0).1
              (table10RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 16) : ℚ) : ℝ) - ((tailHi (rLo10 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 16) - tailLo (rHi10 (16 + 1))
        ≤ (((cellHiZ10 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 16)
          ≤ (((tailHiFix (table10RLo.getD 16 0).1
              (table10RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (16 + 1) 0).1
            (table10RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 16) : ℚ) : ℝ) - ((tailLo (rHi10 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_17 :
    max 0 ((((table10CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 17 0 = cellLoZ10 17 := rfl
  have hCH : table10CellHi.getD 17 0 = cellHiZ10 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 17) (rAHi := rHi10 17)
    (rBLo := rLo10 (17 + 1)) (rBHi := rHi10 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 17) - tailHi (rLo10 (17 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 17 0).1 (table10RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (17 + 1))
          ≤ (((tailHiFix (table10RLo.getD (17 + 1) 0).1
              (table10RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 17) : ℚ) : ℝ) - ((tailHi (rLo10 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 17) - tailLo (rHi10 (17 + 1))
        ≤ (((cellHiZ10 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 17)
          ≤ (((tailHiFix (table10RLo.getD 17 0).1
              (table10RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (17 + 1) 0).1
            (table10RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 17) : ℚ) : ℝ) - ((tailLo (rHi10 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_18 :
    max 0 ((((table10CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 18 0 = cellLoZ10 18 := rfl
  have hCH : table10CellHi.getD 18 0 = cellHiZ10 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 18) (rAHi := rHi10 18)
    (rBLo := rLo10 (18 + 1)) (rBHi := rHi10 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 18) - tailHi (rLo10 (18 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 18 0).1 (table10RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (18 + 1))
          ≤ (((tailHiFix (table10RLo.getD (18 + 1) 0).1
              (table10RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 18) : ℚ) : ℝ) - ((tailHi (rLo10 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 18) - tailLo (rHi10 (18 + 1))
        ≤ (((cellHiZ10 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 18)
          ≤ (((tailHiFix (table10RLo.getD 18 0).1
              (table10RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (18 + 1) 0).1
            (table10RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 18) : ℚ) : ℝ) - ((tailLo (rHi10 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_19 :
    max 0 ((((table10CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 19 0 = cellLoZ10 19 := rfl
  have hCH : table10CellHi.getD 19 0 = cellHiZ10 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 19) (rAHi := rHi10 19)
    (rBLo := rLo10 (19 + 1)) (rBHi := rHi10 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 19) - tailHi (rLo10 (19 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 19 0).1 (table10RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (19 + 1))
          ≤ (((tailHiFix (table10RLo.getD (19 + 1) 0).1
              (table10RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 19) : ℚ) : ℝ) - ((tailHi (rLo10 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 19) - tailLo (rHi10 (19 + 1))
        ≤ (((cellHiZ10 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 19)
          ≤ (((tailHiFix (table10RLo.getD 19 0).1
              (table10RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (19 + 1) 0).1
            (table10RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 19) : ℚ) : ℝ) - ((tailLo (rHi10 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_20 :
    max 0 ((((table10CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 20 0 = cellLoZ10 20 := rfl
  have hCH : table10CellHi.getD 20 0 = cellHiZ10 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 20) (rAHi := rHi10 20)
    (rBLo := rLo10 (20 + 1)) (rBHi := rHi10 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 20) - tailHi (rLo10 (20 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 20 0).1 (table10RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (20 + 1))
          ≤ (((tailHiFix (table10RLo.getD (20 + 1) 0).1
              (table10RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 20) : ℚ) : ℝ) - ((tailHi (rLo10 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 20) - tailLo (rHi10 (20 + 1))
        ≤ (((cellHiZ10 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 20)
          ≤ (((tailHiFix (table10RLo.getD 20 0).1
              (table10RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (20 + 1) 0).1
            (table10RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 20) : ℚ) : ℝ) - ((tailLo (rHi10 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_21 :
    max 0 ((((table10CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 21 0 = cellLoZ10 21 := rfl
  have hCH : table10CellHi.getD 21 0 = cellHiZ10 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 21) (rAHi := rHi10 21)
    (rBLo := rLo10 (21 + 1)) (rBHi := rHi10 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 21) - tailHi (rLo10 (21 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 21 0).1 (table10RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (21 + 1))
          ≤ (((tailHiFix (table10RLo.getD (21 + 1) 0).1
              (table10RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 21) : ℚ) : ℝ) - ((tailHi (rLo10 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 21) - tailLo (rHi10 (21 + 1))
        ≤ (((cellHiZ10 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 21)
          ≤ (((tailHiFix (table10RLo.getD 21 0).1
              (table10RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (21 + 1) 0).1
            (table10RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 21) : ℚ) : ℝ) - ((tailLo (rHi10 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_22 :
    max 0 ((((table10CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 22 0 = cellLoZ10 22 := rfl
  have hCH : table10CellHi.getD 22 0 = cellHiZ10 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 22) (rAHi := rHi10 22)
    (rBLo := rLo10 (22 + 1)) (rBHi := rHi10 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 22) - tailHi (rLo10 (22 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 22 0).1 (table10RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (22 + 1))
          ≤ (((tailHiFix (table10RLo.getD (22 + 1) 0).1
              (table10RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 22) : ℚ) : ℝ) - ((tailHi (rLo10 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 22) - tailLo (rHi10 (22 + 1))
        ≤ (((cellHiZ10 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 22)
          ≤ (((tailHiFix (table10RLo.getD 22 0).1
              (table10RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (22 + 1) 0).1
            (table10RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 22) : ℚ) : ℝ) - ((tailLo (rHi10 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_23 :
    max 0 ((((table10CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 23 0 = cellLoZ10 23 := rfl
  have hCH : table10CellHi.getD 23 0 = cellHiZ10 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 23) (rAHi := rHi10 23)
    (rBLo := rLo10 (23 + 1)) (rBHi := rHi10 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 23) - tailHi (rLo10 (23 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 23 0).1 (table10RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (23 + 1))
          ≤ (((tailHiFix (table10RLo.getD (23 + 1) 0).1
              (table10RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 23) : ℚ) : ℝ) - ((tailHi (rLo10 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 23) - tailLo (rHi10 (23 + 1))
        ≤ (((cellHiZ10 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 23)
          ≤ (((tailHiFix (table10RLo.getD 23 0).1
              (table10RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (23 + 1) 0).1
            (table10RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 23) : ℚ) : ℝ) - ((tailLo (rHi10 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_24 :
    max 0 ((((table10CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 24 0 = cellLoZ10 24 := rfl
  have hCH : table10CellHi.getD 24 0 = cellHiZ10 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 24) (rAHi := rHi10 24)
    (rBLo := rLo10 (24 + 1)) (rBHi := rHi10 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 24) - tailHi (rLo10 (24 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 24 0).1 (table10RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (24 + 1))
          ≤ (((tailHiFix (table10RLo.getD (24 + 1) 0).1
              (table10RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 24) : ℚ) : ℝ) - ((tailHi (rLo10 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 24) - tailLo (rHi10 (24 + 1))
        ≤ (((cellHiZ10 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 24)
          ≤ (((tailHiFix (table10RLo.getD 24 0).1
              (table10RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (24 + 1) 0).1
            (table10RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 24) : ℚ) : ℝ) - ((tailLo (rHi10 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_25 :
    max 0 ((((table10CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 25 0 = cellLoZ10 25 := rfl
  have hCH : table10CellHi.getD 25 0 = cellHiZ10 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 25) (rAHi := rHi10 25)
    (rBLo := rLo10 (25 + 1)) (rBHi := rHi10 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 25) - tailHi (rLo10 (25 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 25 0).1 (table10RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (25 + 1))
          ≤ (((tailHiFix (table10RLo.getD (25 + 1) 0).1
              (table10RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 25) : ℚ) : ℝ) - ((tailHi (rLo10 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 25) - tailLo (rHi10 (25 + 1))
        ≤ (((cellHiZ10 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 25)
          ≤ (((tailHiFix (table10RLo.getD 25 0).1
              (table10RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (25 + 1) 0).1
            (table10RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 25) : ℚ) : ℝ) - ((tailLo (rHi10 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_26 :
    max 0 ((((table10CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 26 0 = cellLoZ10 26 := rfl
  have hCH : table10CellHi.getD 26 0 = cellHiZ10 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 26) (rAHi := rHi10 26)
    (rBLo := rLo10 (26 + 1)) (rBHi := rHi10 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 26) - tailHi (rLo10 (26 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 26 0).1 (table10RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (26 + 1))
          ≤ (((tailHiFix (table10RLo.getD (26 + 1) 0).1
              (table10RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 26) : ℚ) : ℝ) - ((tailHi (rLo10 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 26) - tailLo (rHi10 (26 + 1))
        ≤ (((cellHiZ10 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 26)
          ≤ (((tailHiFix (table10RLo.getD 26 0).1
              (table10RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (26 + 1) 0).1
            (table10RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 26) : ℚ) : ℝ) - ((tailLo (rHi10 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_27 :
    max 0 ((((table10CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 27 0 = cellLoZ10 27 := rfl
  have hCH : table10CellHi.getD 27 0 = cellHiZ10 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 27) (rAHi := rHi10 27)
    (rBLo := rLo10 (27 + 1)) (rBHi := rHi10 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 27) - tailHi (rLo10 (27 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 27 0).1 (table10RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (27 + 1))
          ≤ (((tailHiFix (table10RLo.getD (27 + 1) 0).1
              (table10RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 27) : ℚ) : ℝ) - ((tailHi (rLo10 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 27) - tailLo (rHi10 (27 + 1))
        ≤ (((cellHiZ10 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 27)
          ≤ (((tailHiFix (table10RLo.getD 27 0).1
              (table10RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (27 + 1) 0).1
            (table10RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 27) : ℚ) : ℝ) - ((tailLo (rHi10 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_28 :
    max 0 ((((table10CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 28 0 = cellLoZ10 28 := rfl
  have hCH : table10CellHi.getD 28 0 = cellHiZ10 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 28) (rAHi := rHi10 28)
    (rBLo := rLo10 (28 + 1)) (rBHi := rHi10 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 28) - tailHi (rLo10 (28 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 28 0).1 (table10RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (28 + 1))
          ≤ (((tailHiFix (table10RLo.getD (28 + 1) 0).1
              (table10RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 28) : ℚ) : ℝ) - ((tailHi (rLo10 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 28) - tailLo (rHi10 (28 + 1))
        ≤ (((cellHiZ10 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 28)
          ≤ (((tailHiFix (table10RLo.getD 28 0).1
              (table10RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (28 + 1) 0).1
            (table10RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 28) : ℚ) : ℝ) - ((tailLo (rHi10 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_29 :
    max 0 ((((table10CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 29 0 = cellLoZ10 29 := rfl
  have hCH : table10CellHi.getD 29 0 = cellHiZ10 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 29) (rAHi := rHi10 29)
    (rBLo := rLo10 (29 + 1)) (rBHi := rHi10 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 29) - tailHi (rLo10 (29 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 29 0).1 (table10RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (29 + 1))
          ≤ (((tailHiFix (table10RLo.getD (29 + 1) 0).1
              (table10RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 29) : ℚ) : ℝ) - ((tailHi (rLo10 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 29) - tailLo (rHi10 (29 + 1))
        ≤ (((cellHiZ10 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 29)
          ≤ (((tailHiFix (table10RLo.getD 29 0).1
              (table10RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (29 + 1) 0).1
            (table10RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 29) : ℚ) : ℝ) - ((tailLo (rHi10 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_30 :
    max 0 ((((table10CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 30 0 = cellLoZ10 30 := rfl
  have hCH : table10CellHi.getD 30 0 = cellHiZ10 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 30) (rAHi := rHi10 30)
    (rBLo := rLo10 (30 + 1)) (rBHi := rHi10 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 30) - tailHi (rLo10 (30 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 30 0).1 (table10RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (30 + 1))
          ≤ (((tailHiFix (table10RLo.getD (30 + 1) 0).1
              (table10RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 30) : ℚ) : ℝ) - ((tailHi (rLo10 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 30) - tailLo (rHi10 (30 + 1))
        ≤ (((cellHiZ10 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 30)
          ≤ (((tailHiFix (table10RLo.getD 30 0).1
              (table10RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (30 + 1) 0).1
            (table10RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 30) : ℚ) : ℝ) - ((tailLo (rHi10 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_31 :
    max 0 ((((table10CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 31 0 = cellLoZ10 31 := rfl
  have hCH : table10CellHi.getD 31 0 = cellHiZ10 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 31) (rAHi := rHi10 31)
    (rBLo := rLo10 (31 + 1)) (rBHi := rHi10 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 31) - tailHi (rLo10 (31 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 31 0).1 (table10RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (31 + 1))
          ≤ (((tailHiFix (table10RLo.getD (31 + 1) 0).1
              (table10RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 31) : ℚ) : ℝ) - ((tailHi (rLo10 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 31) - tailLo (rHi10 (31 + 1))
        ≤ (((cellHiZ10 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 31)
          ≤ (((tailHiFix (table10RLo.getD 31 0).1
              (table10RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (31 + 1) 0).1
            (table10RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 31) : ℚ) : ℝ) - ((tailLo (rHi10 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_32 :
    max 0 ((((table10CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 32 0 = cellLoZ10 32 := rfl
  have hCH : table10CellHi.getD 32 0 = cellHiZ10 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 32) (rAHi := rHi10 32)
    (rBLo := rLo10 (32 + 1)) (rBHi := rHi10 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 32) - tailHi (rLo10 (32 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 32 0).1 (table10RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (32 + 1))
          ≤ (((tailHiFix (table10RLo.getD (32 + 1) 0).1
              (table10RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 32) : ℚ) : ℝ) - ((tailHi (rLo10 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 32) - tailLo (rHi10 (32 + 1))
        ≤ (((cellHiZ10 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 32)
          ≤ (((tailHiFix (table10RLo.getD 32 0).1
              (table10RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (32 + 1) 0).1
            (table10RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 32) : ℚ) : ℝ) - ((tailLo (rHi10 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_33 :
    max 0 ((((table10CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 33 0 = cellLoZ10 33 := rfl
  have hCH : table10CellHi.getD 33 0 = cellHiZ10 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 33) (rAHi := rHi10 33)
    (rBLo := rLo10 (33 + 1)) (rBHi := rHi10 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 33) - tailHi (rLo10 (33 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 33 0).1 (table10RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (33 + 1))
          ≤ (((tailHiFix (table10RLo.getD (33 + 1) 0).1
              (table10RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 33) : ℚ) : ℝ) - ((tailHi (rLo10 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 33) - tailLo (rHi10 (33 + 1))
        ≤ (((cellHiZ10 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 33)
          ≤ (((tailHiFix (table10RLo.getD 33 0).1
              (table10RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (33 + 1) 0).1
            (table10RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 33) : ℚ) : ℝ) - ((tailLo (rHi10 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_34 :
    max 0 ((((table10CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 34 0 = cellLoZ10 34 := rfl
  have hCH : table10CellHi.getD 34 0 = cellHiZ10 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 34) (rAHi := rHi10 34)
    (rBLo := rLo10 (34 + 1)) (rBHi := rHi10 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 34) - tailHi (rLo10 (34 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 34 0).1 (table10RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (34 + 1))
          ≤ (((tailHiFix (table10RLo.getD (34 + 1) 0).1
              (table10RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 34) : ℚ) : ℝ) - ((tailHi (rLo10 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 34) - tailLo (rHi10 (34 + 1))
        ≤ (((cellHiZ10 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 34)
          ≤ (((tailHiFix (table10RLo.getD 34 0).1
              (table10RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (34 + 1) 0).1
            (table10RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 34) : ℚ) : ℝ) - ((tailLo (rHi10 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_35 :
    max 0 ((((table10CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 35 0 = cellLoZ10 35 := rfl
  have hCH : table10CellHi.getD 35 0 = cellHiZ10 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 35) (rAHi := rHi10 35)
    (rBLo := rLo10 (35 + 1)) (rBHi := rHi10 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 35) - tailHi (rLo10 (35 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 35 0).1 (table10RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (35 + 1))
          ≤ (((tailHiFix (table10RLo.getD (35 + 1) 0).1
              (table10RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 35) : ℚ) : ℝ) - ((tailHi (rLo10 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 35) - tailLo (rHi10 (35 + 1))
        ≤ (((cellHiZ10 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 35)
          ≤ (((tailHiFix (table10RLo.getD 35 0).1
              (table10RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (35 + 1) 0).1
            (table10RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 35) : ℚ) : ℝ) - ((tailLo (rHi10 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_36 :
    max 0 ((((table10CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 36 0 = cellLoZ10 36 := rfl
  have hCH : table10CellHi.getD 36 0 = cellHiZ10 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 36) (rAHi := rHi10 36)
    (rBLo := rLo10 (36 + 1)) (rBHi := rHi10 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 36) - tailHi (rLo10 (36 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 36 0).1 (table10RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (36 + 1))
          ≤ (((tailHiFix (table10RLo.getD (36 + 1) 0).1
              (table10RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 36) : ℚ) : ℝ) - ((tailHi (rLo10 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 36) - tailLo (rHi10 (36 + 1))
        ≤ (((cellHiZ10 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 36)
          ≤ (((tailHiFix (table10RLo.getD 36 0).1
              (table10RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (36 + 1) 0).1
            (table10RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 36) : ℚ) : ℝ) - ((tailLo (rHi10 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_37 :
    max 0 ((((table10CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 37 0 = cellLoZ10 37 := rfl
  have hCH : table10CellHi.getD 37 0 = cellHiZ10 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 37) (rAHi := rHi10 37)
    (rBLo := rLo10 (37 + 1)) (rBHi := rHi10 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 37) - tailHi (rLo10 (37 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 37 0).1 (table10RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (37 + 1))
          ≤ (((tailHiFix (table10RLo.getD (37 + 1) 0).1
              (table10RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 37) : ℚ) : ℝ) - ((tailHi (rLo10 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 37) - tailLo (rHi10 (37 + 1))
        ≤ (((cellHiZ10 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 37)
          ≤ (((tailHiFix (table10RLo.getD 37 0).1
              (table10RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (37 + 1) 0).1
            (table10RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 37) : ℚ) : ℝ) - ((tailLo (rHi10 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_38 :
    max 0 ((((table10CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 38 0 = cellLoZ10 38 := rfl
  have hCH : table10CellHi.getD 38 0 = cellHiZ10 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 38) (rAHi := rHi10 38)
    (rBLo := rLo10 (38 + 1)) (rBHi := rHi10 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 38) - tailHi (rLo10 (38 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 38 0).1 (table10RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (38 + 1))
          ≤ (((tailHiFix (table10RLo.getD (38 + 1) 0).1
              (table10RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 38) : ℚ) : ℝ) - ((tailHi (rLo10 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 38) - tailLo (rHi10 (38 + 1))
        ≤ (((cellHiZ10 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 38)
          ≤ (((tailHiFix (table10RLo.getD 38 0).1
              (table10RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (38 + 1) 0).1
            (table10RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 38) : ℚ) : ℝ) - ((tailLo (rHi10 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_39 :
    max 0 ((((table10CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 39 0 = cellLoZ10 39 := rfl
  have hCH : table10CellHi.getD 39 0 = cellHiZ10 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 39) (rAHi := rHi10 39)
    (rBLo := rLo10 (39 + 1)) (rBHi := rHi10 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 39) - tailHi (rLo10 (39 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 39 0).1 (table10RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (39 + 1))
          ≤ (((tailHiFix (table10RLo.getD (39 + 1) 0).1
              (table10RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 39) : ℚ) : ℝ) - ((tailHi (rLo10 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 39) - tailLo (rHi10 (39 + 1))
        ≤ (((cellHiZ10 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 39)
          ≤ (((tailHiFix (table10RLo.getD 39 0).1
              (table10RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (39 + 1) 0).1
            (table10RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 39) : ℚ) : ℝ) - ((tailLo (rHi10 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_40 :
    max 0 ((((table10CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 40 0 = cellLoZ10 40 := rfl
  have hCH : table10CellHi.getD 40 0 = cellHiZ10 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 40) (rAHi := rHi10 40)
    (rBLo := rLo10 (40 + 1)) (rBHi := rHi10 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 40) - tailHi (rLo10 (40 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 40 0).1 (table10RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (40 + 1))
          ≤ (((tailHiFix (table10RLo.getD (40 + 1) 0).1
              (table10RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 40) : ℚ) : ℝ) - ((tailHi (rLo10 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 40) - tailLo (rHi10 (40 + 1))
        ≤ (((cellHiZ10 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 40)
          ≤ (((tailHiFix (table10RLo.getD 40 0).1
              (table10RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (40 + 1) 0).1
            (table10RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 40) : ℚ) : ℝ) - ((tailLo (rHi10 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_41 :
    max 0 ((((table10CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 41 0 = cellLoZ10 41 := rfl
  have hCH : table10CellHi.getD 41 0 = cellHiZ10 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 41) (rAHi := rHi10 41)
    (rBLo := rLo10 (41 + 1)) (rBHi := rHi10 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 41) - tailHi (rLo10 (41 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 41 0).1 (table10RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (41 + 1))
          ≤ (((tailHiFix (table10RLo.getD (41 + 1) 0).1
              (table10RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 41) : ℚ) : ℝ) - ((tailHi (rLo10 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 41) - tailLo (rHi10 (41 + 1))
        ≤ (((cellHiZ10 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 41)
          ≤ (((tailHiFix (table10RLo.getD 41 0).1
              (table10RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (41 + 1) 0).1
            (table10RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 41) : ℚ) : ℝ) - ((tailLo (rHi10 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_42 :
    max 0 ((((table10CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 42 0 = cellLoZ10 42 := rfl
  have hCH : table10CellHi.getD 42 0 = cellHiZ10 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 42) (rAHi := rHi10 42)
    (rBLo := rLo10 (42 + 1)) (rBHi := rHi10 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 42) - tailHi (rLo10 (42 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 42 0).1 (table10RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (42 + 1))
          ≤ (((tailHiFix (table10RLo.getD (42 + 1) 0).1
              (table10RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 42) : ℚ) : ℝ) - ((tailHi (rLo10 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 42) - tailLo (rHi10 (42 + 1))
        ≤ (((cellHiZ10 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 42)
          ≤ (((tailHiFix (table10RLo.getD 42 0).1
              (table10RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (42 + 1) 0).1
            (table10RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 42) : ℚ) : ℝ) - ((tailLo (rHi10 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_43 :
    max 0 ((((table10CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 43 0 = cellLoZ10 43 := rfl
  have hCH : table10CellHi.getD 43 0 = cellHiZ10 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 43) (rAHi := rHi10 43)
    (rBLo := rLo10 (43 + 1)) (rBHi := rHi10 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 43) - tailHi (rLo10 (43 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 43 0).1 (table10RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (43 + 1))
          ≤ (((tailHiFix (table10RLo.getD (43 + 1) 0).1
              (table10RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 43) : ℚ) : ℝ) - ((tailHi (rLo10 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 43) - tailLo (rHi10 (43 + 1))
        ≤ (((cellHiZ10 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 43)
          ≤ (((tailHiFix (table10RLo.getD 43 0).1
              (table10RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (43 + 1) 0).1
            (table10RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 43) : ℚ) : ℝ) - ((tailLo (rHi10 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_44 :
    max 0 ((((table10CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 44 0 = cellLoZ10 44 := rfl
  have hCH : table10CellHi.getD 44 0 = cellHiZ10 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 44) (rAHi := rHi10 44)
    (rBLo := rLo10 (44 + 1)) (rBHi := rHi10 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 44) - tailHi (rLo10 (44 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 44 0).1 (table10RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (44 + 1))
          ≤ (((tailHiFix (table10RLo.getD (44 + 1) 0).1
              (table10RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 44) : ℚ) : ℝ) - ((tailHi (rLo10 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 44) - tailLo (rHi10 (44 + 1))
        ≤ (((cellHiZ10 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 44)
          ≤ (((tailHiFix (table10RLo.getD 44 0).1
              (table10RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (44 + 1) 0).1
            (table10RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 44) : ℚ) : ℝ) - ((tailLo (rHi10 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_45 :
    max 0 ((((table10CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 45 0 = cellLoZ10 45 := rfl
  have hCH : table10CellHi.getD 45 0 = cellHiZ10 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 45) (rAHi := rHi10 45)
    (rBLo := rLo10 (45 + 1)) (rBHi := rHi10 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 45) - tailHi (rLo10 (45 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 45 0).1 (table10RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (45 + 1))
          ≤ (((tailHiFix (table10RLo.getD (45 + 1) 0).1
              (table10RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 45) : ℚ) : ℝ) - ((tailHi (rLo10 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 45) - tailLo (rHi10 (45 + 1))
        ≤ (((cellHiZ10 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 45)
          ≤ (((tailHiFix (table10RLo.getD 45 0).1
              (table10RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (45 + 1) 0).1
            (table10RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 45) : ℚ) : ℝ) - ((tailLo (rHi10 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_46 :
    max 0 ((((table10CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 46 0 = cellLoZ10 46 := rfl
  have hCH : table10CellHi.getD 46 0 = cellHiZ10 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 46) (rAHi := rHi10 46)
    (rBLo := rLo10 (46 + 1)) (rBHi := rHi10 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 46) - tailHi (rLo10 (46 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 46 0).1 (table10RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (46 + 1))
          ≤ (((tailHiFix (table10RLo.getD (46 + 1) 0).1
              (table10RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 46) : ℚ) : ℝ) - ((tailHi (rLo10 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 46) - tailLo (rHi10 (46 + 1))
        ≤ (((cellHiZ10 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 46)
          ≤ (((tailHiFix (table10RLo.getD 46 0).1
              (table10RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (46 + 1) 0).1
            (table10RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 46) : ℚ) : ℝ) - ((tailLo (rHi10 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_47 :
    max 0 ((((table10CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 47 0 = cellLoZ10 47 := rfl
  have hCH : table10CellHi.getD 47 0 = cellHiZ10 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 47) (rAHi := rHi10 47)
    (rBLo := rLo10 (47 + 1)) (rBHi := rHi10 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 47) - tailHi (rLo10 (47 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 47 0).1 (table10RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (47 + 1))
          ≤ (((tailHiFix (table10RLo.getD (47 + 1) 0).1
              (table10RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 47) : ℚ) : ℝ) - ((tailHi (rLo10 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 47) - tailLo (rHi10 (47 + 1))
        ≤ (((cellHiZ10 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 47)
          ≤ (((tailHiFix (table10RLo.getD 47 0).1
              (table10RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (47 + 1) 0).1
            (table10RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 47) : ℚ) : ℝ) - ((tailLo (rHi10 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_48 :
    max 0 ((((table10CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 48 0 = cellLoZ10 48 := rfl
  have hCH : table10CellHi.getD 48 0 = cellHiZ10 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 48) (rAHi := rHi10 48)
    (rBLo := rLo10 (48 + 1)) (rBHi := rHi10 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 48) - tailHi (rLo10 (48 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 48 0).1 (table10RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (48 + 1))
          ≤ (((tailHiFix (table10RLo.getD (48 + 1) 0).1
              (table10RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 48) : ℚ) : ℝ) - ((tailHi (rLo10 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 48) - tailLo (rHi10 (48 + 1))
        ≤ (((cellHiZ10 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 48)
          ≤ (((tailHiFix (table10RLo.getD 48 0).1
              (table10RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (48 + 1) 0).1
            (table10RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 48) : ℚ) : ℝ) - ((tailLo (rHi10 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_49 :
    max 0 ((((table10CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 49 0 = cellLoZ10 49 := rfl
  have hCH : table10CellHi.getD 49 0 = cellHiZ10 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 49) (rAHi := rHi10 49)
    (rBLo := rLo10 (49 + 1)) (rBHi := rHi10 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 49) - tailHi (rLo10 (49 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 49 0).1 (table10RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (49 + 1))
          ≤ (((tailHiFix (table10RLo.getD (49 + 1) 0).1
              (table10RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 49) : ℚ) : ℝ) - ((tailHi (rLo10 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 49) - tailLo (rHi10 (49 + 1))
        ≤ (((cellHiZ10 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 49)
          ≤ (((tailHiFix (table10RLo.getD 49 0).1
              (table10RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (49 + 1) 0).1
            (table10RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 49) : ℚ) : ℝ) - ((tailLo (rHi10 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_50 :
    max 0 ((((table10CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 50 0 = cellLoZ10 50 := rfl
  have hCH : table10CellHi.getD 50 0 = cellHiZ10 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 50) (rAHi := rHi10 50)
    (rBLo := rLo10 (50 + 1)) (rBHi := rHi10 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 50) - tailHi (rLo10 (50 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 50 0).1 (table10RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (50 + 1))
          ≤ (((tailHiFix (table10RLo.getD (50 + 1) 0).1
              (table10RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 50) : ℚ) : ℝ) - ((tailHi (rLo10 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 50) - tailLo (rHi10 (50 + 1))
        ≤ (((cellHiZ10 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 50)
          ≤ (((tailHiFix (table10RLo.getD 50 0).1
              (table10RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (50 + 1) 0).1
            (table10RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 50) : ℚ) : ℝ) - ((tailLo (rHi10 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_51 :
    max 0 ((((table10CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 51 0 = cellLoZ10 51 := rfl
  have hCH : table10CellHi.getD 51 0 = cellHiZ10 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 51) (rAHi := rHi10 51)
    (rBLo := rLo10 (51 + 1)) (rBHi := rHi10 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 51) - tailHi (rLo10 (51 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 51 0).1 (table10RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (51 + 1))
          ≤ (((tailHiFix (table10RLo.getD (51 + 1) 0).1
              (table10RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 51) : ℚ) : ℝ) - ((tailHi (rLo10 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 51) - tailLo (rHi10 (51 + 1))
        ≤ (((cellHiZ10 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 51)
          ≤ (((tailHiFix (table10RLo.getD 51 0).1
              (table10RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (51 + 1) 0).1
            (table10RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 51) : ℚ) : ℝ) - ((tailLo (rHi10 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_52 :
    max 0 ((((table10CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 52 0 = cellLoZ10 52 := rfl
  have hCH : table10CellHi.getD 52 0 = cellHiZ10 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 52) (rAHi := rHi10 52)
    (rBLo := rLo10 (52 + 1)) (rBHi := rHi10 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 52) - tailHi (rLo10 (52 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 52 0).1 (table10RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (52 + 1))
          ≤ (((tailHiFix (table10RLo.getD (52 + 1) 0).1
              (table10RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 52) : ℚ) : ℝ) - ((tailHi (rLo10 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 52) - tailLo (rHi10 (52 + 1))
        ≤ (((cellHiZ10 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 52)
          ≤ (((tailHiFix (table10RLo.getD 52 0).1
              (table10RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (52 + 1) 0).1
            (table10RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 52) : ℚ) : ℝ) - ((tailLo (rHi10 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_53 :
    max 0 ((((table10CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 53 0 = cellLoZ10 53 := rfl
  have hCH : table10CellHi.getD 53 0 = cellHiZ10 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 53) (rAHi := rHi10 53)
    (rBLo := rLo10 (53 + 1)) (rBHi := rHi10 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 53) - tailHi (rLo10 (53 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 53 0).1 (table10RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (53 + 1))
          ≤ (((tailHiFix (table10RLo.getD (53 + 1) 0).1
              (table10RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 53) : ℚ) : ℝ) - ((tailHi (rLo10 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 53) - tailLo (rHi10 (53 + 1))
        ≤ (((cellHiZ10 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 53)
          ≤ (((tailHiFix (table10RLo.getD 53 0).1
              (table10RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (53 + 1) 0).1
            (table10RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 53) : ℚ) : ℝ) - ((tailLo (rHi10 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_54 :
    max 0 ((((table10CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 54 0 = cellLoZ10 54 := rfl
  have hCH : table10CellHi.getD 54 0 = cellHiZ10 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 54) (rAHi := rHi10 54)
    (rBLo := rLo10 (54 + 1)) (rBHi := rHi10 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 54) - tailHi (rLo10 (54 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 54 0).1 (table10RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (54 + 1))
          ≤ (((tailHiFix (table10RLo.getD (54 + 1) 0).1
              (table10RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 54) : ℚ) : ℝ) - ((tailHi (rLo10 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 54) - tailLo (rHi10 (54 + 1))
        ≤ (((cellHiZ10 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 54)
          ≤ (((tailHiFix (table10RLo.getD 54 0).1
              (table10RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (54 + 1) 0).1
            (table10RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 54) : ℚ) : ℝ) - ((tailLo (rHi10 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_55 :
    max 0 ((((table10CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 55 0 = cellLoZ10 55 := rfl
  have hCH : table10CellHi.getD 55 0 = cellHiZ10 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 55) (rAHi := rHi10 55)
    (rBLo := rLo10 (55 + 1)) (rBHi := rHi10 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 55) - tailHi (rLo10 (55 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 55 0).1 (table10RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (55 + 1))
          ≤ (((tailHiFix (table10RLo.getD (55 + 1) 0).1
              (table10RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 55) : ℚ) : ℝ) - ((tailHi (rLo10 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 55) - tailLo (rHi10 (55 + 1))
        ≤ (((cellHiZ10 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 55)
          ≤ (((tailHiFix (table10RLo.getD 55 0).1
              (table10RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (55 + 1) 0).1
            (table10RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 55) : ℚ) : ℝ) - ((tailLo (rHi10 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_56 :
    max 0 ((((table10CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 56 0 = cellLoZ10 56 := rfl
  have hCH : table10CellHi.getD 56 0 = cellHiZ10 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 56) (rAHi := rHi10 56)
    (rBLo := rLo10 (56 + 1)) (rBHi := rHi10 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 56) - tailHi (rLo10 (56 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 56 0).1 (table10RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (56 + 1))
          ≤ (((tailHiFix (table10RLo.getD (56 + 1) 0).1
              (table10RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 56) : ℚ) : ℝ) - ((tailHi (rLo10 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 56) - tailLo (rHi10 (56 + 1))
        ≤ (((cellHiZ10 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 56)
          ≤ (((tailHiFix (table10RLo.getD 56 0).1
              (table10RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (56 + 1) 0).1
            (table10RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 56) : ℚ) : ℝ) - ((tailLo (rHi10 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_57 :
    max 0 ((((table10CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 57 0 = cellLoZ10 57 := rfl
  have hCH : table10CellHi.getD 57 0 = cellHiZ10 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 57) (rAHi := rHi10 57)
    (rBLo := rLo10 (57 + 1)) (rBHi := rHi10 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 57) - tailHi (rLo10 (57 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 57 0).1 (table10RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (57 + 1))
          ≤ (((tailHiFix (table10RLo.getD (57 + 1) 0).1
              (table10RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 57) : ℚ) : ℝ) - ((tailHi (rLo10 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 57) - tailLo (rHi10 (57 + 1))
        ≤ (((cellHiZ10 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 57)
          ≤ (((tailHiFix (table10RLo.getD 57 0).1
              (table10RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (57 + 1) 0).1
            (table10RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 57) : ℚ) : ℝ) - ((tailLo (rHi10 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_58 :
    max 0 ((((table10CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 58 0 = cellLoZ10 58 := rfl
  have hCH : table10CellHi.getD 58 0 = cellHiZ10 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 58) (rAHi := rHi10 58)
    (rBLo := rLo10 (58 + 1)) (rBHi := rHi10 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 58) - tailHi (rLo10 (58 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 58 0).1 (table10RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (58 + 1))
          ≤ (((tailHiFix (table10RLo.getD (58 + 1) 0).1
              (table10RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 58) : ℚ) : ℝ) - ((tailHi (rLo10 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 58) - tailLo (rHi10 (58 + 1))
        ≤ (((cellHiZ10 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 58)
          ≤ (((tailHiFix (table10RLo.getD 58 0).1
              (table10RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (58 + 1) 0).1
            (table10RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 58) : ℚ) : ℝ) - ((tailLo (rHi10 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_59 :
    max 0 ((((table10CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 59 0 = cellLoZ10 59 := rfl
  have hCH : table10CellHi.getD 59 0 = cellHiZ10 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 59) (rAHi := rHi10 59)
    (rBLo := rLo10 (59 + 1)) (rBHi := rHi10 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 59) - tailHi (rLo10 (59 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 59 0).1 (table10RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (59 + 1))
          ≤ (((tailHiFix (table10RLo.getD (59 + 1) 0).1
              (table10RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 59) : ℚ) : ℝ) - ((tailHi (rLo10 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 59) - tailLo (rHi10 (59 + 1))
        ≤ (((cellHiZ10 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 59)
          ≤ (((tailHiFix (table10RLo.getD 59 0).1
              (table10RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (59 + 1) 0).1
            (table10RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 59) : ℚ) : ℝ) - ((tailLo (rHi10 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_60 :
    max 0 ((((table10CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 60 0 = cellLoZ10 60 := rfl
  have hCH : table10CellHi.getD 60 0 = cellHiZ10 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 60) (rAHi := rHi10 60)
    (rBLo := rLo10 (60 + 1)) (rBHi := rHi10 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 60) - tailHi (rLo10 (60 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 60 0).1 (table10RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (60 + 1))
          ≤ (((tailHiFix (table10RLo.getD (60 + 1) 0).1
              (table10RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 60) : ℚ) : ℝ) - ((tailHi (rLo10 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 60) - tailLo (rHi10 (60 + 1))
        ≤ (((cellHiZ10 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 60)
          ≤ (((tailHiFix (table10RLo.getD 60 0).1
              (table10RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (60 + 1) 0).1
            (table10RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 60) : ℚ) : ℝ) - ((tailLo (rHi10 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_61 :
    max 0 ((((table10CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 61 0 = cellLoZ10 61 := rfl
  have hCH : table10CellHi.getD 61 0 = cellHiZ10 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 61) (rAHi := rHi10 61)
    (rBLo := rLo10 (61 + 1)) (rBHi := rHi10 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 61) - tailHi (rLo10 (61 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 61 0).1 (table10RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (61 + 1))
          ≤ (((tailHiFix (table10RLo.getD (61 + 1) 0).1
              (table10RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 61) : ℚ) : ℝ) - ((tailHi (rLo10 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 61) - tailLo (rHi10 (61 + 1))
        ≤ (((cellHiZ10 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 61)
          ≤ (((tailHiFix (table10RLo.getD 61 0).1
              (table10RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (61 + 1) 0).1
            (table10RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 61) : ℚ) : ℝ) - ((tailLo (rHi10 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_62 :
    max 0 ((((table10CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 62 0 = cellLoZ10 62 := rfl
  have hCH : table10CellHi.getD 62 0 = cellHiZ10 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 62) (rAHi := rHi10 62)
    (rBLo := rLo10 (62 + 1)) (rBHi := rHi10 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 62) - tailHi (rLo10 (62 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 62 0).1 (table10RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (62 + 1))
          ≤ (((tailHiFix (table10RLo.getD (62 + 1) 0).1
              (table10RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 62) : ℚ) : ℝ) - ((tailHi (rLo10 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 62) - tailLo (rHi10 (62 + 1))
        ≤ (((cellHiZ10 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 62)
          ≤ (((tailHiFix (table10RLo.getD 62 0).1
              (table10RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (62 + 1) 0).1
            (table10RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 62) : ℚ) : ℝ) - ((tailLo (rHi10 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 10, cell `k`**: the mass of `{z | θ10 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table10CellLo[k]` / `table10CellHi[k]`. -/
theorem d2_cdf_cell10_63 :
    max 0 ((((table10CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta10 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table10CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table10CellLo.getD 63 0 = cellLoZ10 63 := rfl
  have hCH : table10CellHi.getD 63 0 = cellHiZ10 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
        (by norm_num) (by norm_num) d2_theta10_pos]
  have hALo : ((rLo10 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  have hBLo : ((rLo10 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (181/168 : ℝ)) (by norm_num) d2_theta10_pos
      d2_theta10_le ?_ ?_
    · norm_num [rLo10, table10RLo, List.getD]
    · unfold rLo10
      norm_num [table10RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)
      ≤ ((rHi10 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta10) (w := (1824/1693 : ℝ)) (by norm_num) (by norm_num)
      d2_theta10_ge ?_ ?_
    · norm_num [rHi10, table10RHi, List.getD]
    · unfold rHi10
      norm_num [table10RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta10)
    (by norm_num) (by norm_num) d2_theta10_pos
    (rALo := rLo10 63) (rAHi := rHi10 63)
    (rBLo := rLo10 (63 + 1)) (rBHi := rHi10 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo10, table10RLo, List.getD])
    (by norm_num [rLo10, table10RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ10 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi10 63) - tailHi (rLo10 (63 + 1)) := by
      have h1 : (((tailLoFix (table10RHi.getD 63 0).1 (table10RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi10 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo10 (63 + 1))
          ≤ (((tailHiFix (table10RLo.getD (63 + 1) 0).1
              (table10RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ10 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi10 63) : ℚ) : ℝ) - ((tailHi (rLo10 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta10)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta10_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo10 63) - tailLo (rHi10 (63 + 1))
        ≤ (((cellHiZ10 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo10 63)
          ≤ (((tailHiFix (table10RLo.getD 63 0).1
              (table10RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table10RHi.getD (63 + 1) 0).1
            (table10RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi10 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ10]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo10 63) : ℚ) : ℝ) - ((tailLo (rHi10 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ10 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table10_cellHi_sum_eq :
    table10CellHi.sum = 10002051972411121732899448073770598571334 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table10_cellLo_sum_eq :
    table10CellLo.sum = 9997948026723526841047667265470851310760 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table10_cellLo_clamped_sum_eq :
    (table10CellLo.map (fun x => max 0 x)).sum = 9998128599372554008003567068873006776038 := by decide

end SteinGate
