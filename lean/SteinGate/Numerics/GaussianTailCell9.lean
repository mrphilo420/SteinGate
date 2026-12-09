/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-9 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 9 are bracketed by `D2CDFTable9`.

## Roadmap

- ✔ `d2_theta9_ge`, `d2_theta9_le`, `d2_theta9_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell9_0 … d2_cdf_cell9_63` — the 64 cell bounds.
- ✔ `table9_cellHi_sum_eq`, `table9_cellLo_sum_eq`,
  `table9_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable9

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 9 -/

/-- `575/1606 ≤ d2_theta9`. -/
theorem d2_theta9_ge : (575/1606 : ℝ) ≤ d2_theta9 := by
  have hb := d2_eigenvalues₀_bracket (9 : Fin 12)
  change (d2_bracketLo (9 : Fin 12) : ℝ) ≤ d2_theta9 ∧
    d2_theta9 ≤ (d2_bracketHi (9 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta9 ≤ 546/1525`. -/
theorem d2_theta9_le : d2_theta9 ≤ (546/1525 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (9 : Fin 12)
  change (d2_bracketLo (9 : Fin 12) : ℝ) ≤ d2_theta9 ∧
    d2_theta9 ≤ (d2_bracketHi (9 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta9 > 0`. -/
theorem d2_theta9_pos : 0 < d2_theta9 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 575/1606) d2_theta9_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo9 k = p/q` for the lower boundary bracket `(p, q) = table9RLo[k]`. -/
def rLo9 (k : ℕ) : ℚ :=
  ((table9RLo.getD k 0).1 : ℚ) / ((table9RLo.getD k 0).2 : ℚ)

/-- `rHi9 k = p/q` for the upper boundary bracket `(p, q) = table9RHi[k]`. -/
def rHi9 (k : ℕ) : ℚ :=
  ((table9RHi.getD k 0).1 : ℚ) / ((table9RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ9 (k : ℕ) : ℤ :=
  (tailLoFix (table9RHi.getD k 0).1 (table9RHi.getD k 0).2).lo
    - (tailHiFix (table9RLo.getD (k+1) 0).1 (table9RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ9 (k : ℕ) : ℤ :=
  (tailHiFix (table9RLo.getD k 0).1 (table9RLo.getD k 0).2).hi
    - (tailLoFix (table9RHi.getD (k+1) 0).1 (table9RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_0 :
    max 0 ((((table9CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 0 0 = cellLoZ9 0 := rfl
  have hCH : table9CellHi.getD 0 0 = cellHiZ9 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 0) (rAHi := rHi9 0)
    (rBLo := rLo9 (0 + 1)) (rBHi := rHi9 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 0) - tailHi (rLo9 (0 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 0 0).1 (table9RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (0 + 1))
          ≤ (((tailHiFix (table9RLo.getD (0 + 1) 0).1
              (table9RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 0) : ℚ) : ℝ) - ((tailHi (rLo9 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 0) - tailLo (rHi9 (0 + 1))
        ≤ (((cellHiZ9 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 0)
          ≤ (((tailHiFix (table9RLo.getD 0 0).1
              (table9RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (0 + 1) 0).1
            (table9RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 0) : ℚ) : ℝ) - ((tailLo (rHi9 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_1 :
    max 0 ((((table9CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 1 0 = cellLoZ9 1 := rfl
  have hCH : table9CellHi.getD 1 0 = cellHiZ9 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 1) (rAHi := rHi9 1)
    (rBLo := rLo9 (1 + 1)) (rBHi := rHi9 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 1) - tailHi (rLo9 (1 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 1 0).1 (table9RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (1 + 1))
          ≤ (((tailHiFix (table9RLo.getD (1 + 1) 0).1
              (table9RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 1) : ℚ) : ℝ) - ((tailHi (rLo9 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 1) - tailLo (rHi9 (1 + 1))
        ≤ (((cellHiZ9 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 1)
          ≤ (((tailHiFix (table9RLo.getD 1 0).1
              (table9RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (1 + 1) 0).1
            (table9RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 1) : ℚ) : ℝ) - ((tailLo (rHi9 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_2 :
    max 0 ((((table9CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 2 0 = cellLoZ9 2 := rfl
  have hCH : table9CellHi.getD 2 0 = cellHiZ9 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 2) (rAHi := rHi9 2)
    (rBLo := rLo9 (2 + 1)) (rBHi := rHi9 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 2) - tailHi (rLo9 (2 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 2 0).1 (table9RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (2 + 1))
          ≤ (((tailHiFix (table9RLo.getD (2 + 1) 0).1
              (table9RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 2) : ℚ) : ℝ) - ((tailHi (rLo9 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 2) - tailLo (rHi9 (2 + 1))
        ≤ (((cellHiZ9 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 2)
          ≤ (((tailHiFix (table9RLo.getD 2 0).1
              (table9RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (2 + 1) 0).1
            (table9RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 2) : ℚ) : ℝ) - ((tailLo (rHi9 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_3 :
    max 0 ((((table9CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 3 0 = cellLoZ9 3 := rfl
  have hCH : table9CellHi.getD 3 0 = cellHiZ9 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 3) (rAHi := rHi9 3)
    (rBLo := rLo9 (3 + 1)) (rBHi := rHi9 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 3) - tailHi (rLo9 (3 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 3 0).1 (table9RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (3 + 1))
          ≤ (((tailHiFix (table9RLo.getD (3 + 1) 0).1
              (table9RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 3) : ℚ) : ℝ) - ((tailHi (rLo9 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 3) - tailLo (rHi9 (3 + 1))
        ≤ (((cellHiZ9 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 3)
          ≤ (((tailHiFix (table9RLo.getD 3 0).1
              (table9RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (3 + 1) 0).1
            (table9RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 3) : ℚ) : ℝ) - ((tailLo (rHi9 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_4 :
    max 0 ((((table9CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 4 0 = cellLoZ9 4 := rfl
  have hCH : table9CellHi.getD 4 0 = cellHiZ9 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 4) (rAHi := rHi9 4)
    (rBLo := rLo9 (4 + 1)) (rBHi := rHi9 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 4) - tailHi (rLo9 (4 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 4 0).1 (table9RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (4 + 1))
          ≤ (((tailHiFix (table9RLo.getD (4 + 1) 0).1
              (table9RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 4) : ℚ) : ℝ) - ((tailHi (rLo9 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 4) - tailLo (rHi9 (4 + 1))
        ≤ (((cellHiZ9 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 4)
          ≤ (((tailHiFix (table9RLo.getD 4 0).1
              (table9RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (4 + 1) 0).1
            (table9RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 4) : ℚ) : ℝ) - ((tailLo (rHi9 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_5 :
    max 0 ((((table9CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 5 0 = cellLoZ9 5 := rfl
  have hCH : table9CellHi.getD 5 0 = cellHiZ9 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 5) (rAHi := rHi9 5)
    (rBLo := rLo9 (5 + 1)) (rBHi := rHi9 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 5) - tailHi (rLo9 (5 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 5 0).1 (table9RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (5 + 1))
          ≤ (((tailHiFix (table9RLo.getD (5 + 1) 0).1
              (table9RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 5) : ℚ) : ℝ) - ((tailHi (rLo9 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 5) - tailLo (rHi9 (5 + 1))
        ≤ (((cellHiZ9 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 5)
          ≤ (((tailHiFix (table9RLo.getD 5 0).1
              (table9RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (5 + 1) 0).1
            (table9RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 5) : ℚ) : ℝ) - ((tailLo (rHi9 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_6 :
    max 0 ((((table9CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 6 0 = cellLoZ9 6 := rfl
  have hCH : table9CellHi.getD 6 0 = cellHiZ9 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 6) (rAHi := rHi9 6)
    (rBLo := rLo9 (6 + 1)) (rBHi := rHi9 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 6) - tailHi (rLo9 (6 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 6 0).1 (table9RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (6 + 1))
          ≤ (((tailHiFix (table9RLo.getD (6 + 1) 0).1
              (table9RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 6) : ℚ) : ℝ) - ((tailHi (rLo9 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 6) - tailLo (rHi9 (6 + 1))
        ≤ (((cellHiZ9 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 6)
          ≤ (((tailHiFix (table9RLo.getD 6 0).1
              (table9RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (6 + 1) 0).1
            (table9RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 6) : ℚ) : ℝ) - ((tailLo (rHi9 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_7 :
    max 0 ((((table9CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 7 0 = cellLoZ9 7 := rfl
  have hCH : table9CellHi.getD 7 0 = cellHiZ9 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 7) (rAHi := rHi9 7)
    (rBLo := rLo9 (7 + 1)) (rBHi := rHi9 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 7) - tailHi (rLo9 (7 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 7 0).1 (table9RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (7 + 1))
          ≤ (((tailHiFix (table9RLo.getD (7 + 1) 0).1
              (table9RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 7) : ℚ) : ℝ) - ((tailHi (rLo9 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 7) - tailLo (rHi9 (7 + 1))
        ≤ (((cellHiZ9 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 7)
          ≤ (((tailHiFix (table9RLo.getD 7 0).1
              (table9RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (7 + 1) 0).1
            (table9RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 7) : ℚ) : ℝ) - ((tailLo (rHi9 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_8 :
    max 0 ((((table9CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 8 0 = cellLoZ9 8 := rfl
  have hCH : table9CellHi.getD 8 0 = cellHiZ9 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 8) (rAHi := rHi9 8)
    (rBLo := rLo9 (8 + 1)) (rBHi := rHi9 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 8) - tailHi (rLo9 (8 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 8 0).1 (table9RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (8 + 1))
          ≤ (((tailHiFix (table9RLo.getD (8 + 1) 0).1
              (table9RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 8) : ℚ) : ℝ) - ((tailHi (rLo9 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 8) - tailLo (rHi9 (8 + 1))
        ≤ (((cellHiZ9 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 8)
          ≤ (((tailHiFix (table9RLo.getD 8 0).1
              (table9RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (8 + 1) 0).1
            (table9RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 8) : ℚ) : ℝ) - ((tailLo (rHi9 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_9 :
    max 0 ((((table9CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 9 0 = cellLoZ9 9 := rfl
  have hCH : table9CellHi.getD 9 0 = cellHiZ9 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 9) (rAHi := rHi9 9)
    (rBLo := rLo9 (9 + 1)) (rBHi := rHi9 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 9) - tailHi (rLo9 (9 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 9 0).1 (table9RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (9 + 1))
          ≤ (((tailHiFix (table9RLo.getD (9 + 1) 0).1
              (table9RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 9) : ℚ) : ℝ) - ((tailHi (rLo9 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 9) - tailLo (rHi9 (9 + 1))
        ≤ (((cellHiZ9 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 9)
          ≤ (((tailHiFix (table9RLo.getD 9 0).1
              (table9RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (9 + 1) 0).1
            (table9RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 9) : ℚ) : ℝ) - ((tailLo (rHi9 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_10 :
    max 0 ((((table9CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 10 0 = cellLoZ9 10 := rfl
  have hCH : table9CellHi.getD 10 0 = cellHiZ9 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 10) (rAHi := rHi9 10)
    (rBLo := rLo9 (10 + 1)) (rBHi := rHi9 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 10) - tailHi (rLo9 (10 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 10 0).1 (table9RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (10 + 1))
          ≤ (((tailHiFix (table9RLo.getD (10 + 1) 0).1
              (table9RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 10) : ℚ) : ℝ) - ((tailHi (rLo9 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 10) - tailLo (rHi9 (10 + 1))
        ≤ (((cellHiZ9 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 10)
          ≤ (((tailHiFix (table9RLo.getD 10 0).1
              (table9RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (10 + 1) 0).1
            (table9RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 10) : ℚ) : ℝ) - ((tailLo (rHi9 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_11 :
    max 0 ((((table9CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 11 0 = cellLoZ9 11 := rfl
  have hCH : table9CellHi.getD 11 0 = cellHiZ9 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 11) (rAHi := rHi9 11)
    (rBLo := rLo9 (11 + 1)) (rBHi := rHi9 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 11) - tailHi (rLo9 (11 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 11 0).1 (table9RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (11 + 1))
          ≤ (((tailHiFix (table9RLo.getD (11 + 1) 0).1
              (table9RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 11) : ℚ) : ℝ) - ((tailHi (rLo9 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 11) - tailLo (rHi9 (11 + 1))
        ≤ (((cellHiZ9 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 11)
          ≤ (((tailHiFix (table9RLo.getD 11 0).1
              (table9RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (11 + 1) 0).1
            (table9RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 11) : ℚ) : ℝ) - ((tailLo (rHi9 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_12 :
    max 0 ((((table9CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 12 0 = cellLoZ9 12 := rfl
  have hCH : table9CellHi.getD 12 0 = cellHiZ9 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 12) (rAHi := rHi9 12)
    (rBLo := rLo9 (12 + 1)) (rBHi := rHi9 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 12) - tailHi (rLo9 (12 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 12 0).1 (table9RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (12 + 1))
          ≤ (((tailHiFix (table9RLo.getD (12 + 1) 0).1
              (table9RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 12) : ℚ) : ℝ) - ((tailHi (rLo9 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 12) - tailLo (rHi9 (12 + 1))
        ≤ (((cellHiZ9 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 12)
          ≤ (((tailHiFix (table9RLo.getD 12 0).1
              (table9RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (12 + 1) 0).1
            (table9RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 12) : ℚ) : ℝ) - ((tailLo (rHi9 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_13 :
    max 0 ((((table9CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 13 0 = cellLoZ9 13 := rfl
  have hCH : table9CellHi.getD 13 0 = cellHiZ9 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 13) (rAHi := rHi9 13)
    (rBLo := rLo9 (13 + 1)) (rBHi := rHi9 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 13) - tailHi (rLo9 (13 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 13 0).1 (table9RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (13 + 1))
          ≤ (((tailHiFix (table9RLo.getD (13 + 1) 0).1
              (table9RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 13) : ℚ) : ℝ) - ((tailHi (rLo9 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 13) - tailLo (rHi9 (13 + 1))
        ≤ (((cellHiZ9 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 13)
          ≤ (((tailHiFix (table9RLo.getD 13 0).1
              (table9RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (13 + 1) 0).1
            (table9RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 13) : ℚ) : ℝ) - ((tailLo (rHi9 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_14 :
    max 0 ((((table9CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 14 0 = cellLoZ9 14 := rfl
  have hCH : table9CellHi.getD 14 0 = cellHiZ9 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 14) (rAHi := rHi9 14)
    (rBLo := rLo9 (14 + 1)) (rBHi := rHi9 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 14) - tailHi (rLo9 (14 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 14 0).1 (table9RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (14 + 1))
          ≤ (((tailHiFix (table9RLo.getD (14 + 1) 0).1
              (table9RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 14) : ℚ) : ℝ) - ((tailHi (rLo9 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 14) - tailLo (rHi9 (14 + 1))
        ≤ (((cellHiZ9 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 14)
          ≤ (((tailHiFix (table9RLo.getD 14 0).1
              (table9RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (14 + 1) 0).1
            (table9RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 14) : ℚ) : ℝ) - ((tailLo (rHi9 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_15 :
    max 0 ((((table9CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 15 0 = cellLoZ9 15 := rfl
  have hCH : table9CellHi.getD 15 0 = cellHiZ9 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 15) (rAHi := rHi9 15)
    (rBLo := rLo9 (15 + 1)) (rBHi := rHi9 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 15) - tailHi (rLo9 (15 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 15 0).1 (table9RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (15 + 1))
          ≤ (((tailHiFix (table9RLo.getD (15 + 1) 0).1
              (table9RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 15) : ℚ) : ℝ) - ((tailHi (rLo9 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 15) - tailLo (rHi9 (15 + 1))
        ≤ (((cellHiZ9 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 15)
          ≤ (((tailHiFix (table9RLo.getD 15 0).1
              (table9RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (15 + 1) 0).1
            (table9RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 15) : ℚ) : ℝ) - ((tailLo (rHi9 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_16 :
    max 0 ((((table9CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 16 0 = cellLoZ9 16 := rfl
  have hCH : table9CellHi.getD 16 0 = cellHiZ9 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 16) (rAHi := rHi9 16)
    (rBLo := rLo9 (16 + 1)) (rBHi := rHi9 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 16) - tailHi (rLo9 (16 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 16 0).1 (table9RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (16 + 1))
          ≤ (((tailHiFix (table9RLo.getD (16 + 1) 0).1
              (table9RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 16) : ℚ) : ℝ) - ((tailHi (rLo9 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 16) - tailLo (rHi9 (16 + 1))
        ≤ (((cellHiZ9 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 16)
          ≤ (((tailHiFix (table9RLo.getD 16 0).1
              (table9RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (16 + 1) 0).1
            (table9RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 16) : ℚ) : ℝ) - ((tailLo (rHi9 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_17 :
    max 0 ((((table9CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 17 0 = cellLoZ9 17 := rfl
  have hCH : table9CellHi.getD 17 0 = cellHiZ9 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 17) (rAHi := rHi9 17)
    (rBLo := rLo9 (17 + 1)) (rBHi := rHi9 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 17) - tailHi (rLo9 (17 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 17 0).1 (table9RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (17 + 1))
          ≤ (((tailHiFix (table9RLo.getD (17 + 1) 0).1
              (table9RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 17) : ℚ) : ℝ) - ((tailHi (rLo9 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 17) - tailLo (rHi9 (17 + 1))
        ≤ (((cellHiZ9 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 17)
          ≤ (((tailHiFix (table9RLo.getD 17 0).1
              (table9RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (17 + 1) 0).1
            (table9RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 17) : ℚ) : ℝ) - ((tailLo (rHi9 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_18 :
    max 0 ((((table9CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 18 0 = cellLoZ9 18 := rfl
  have hCH : table9CellHi.getD 18 0 = cellHiZ9 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 18) (rAHi := rHi9 18)
    (rBLo := rLo9 (18 + 1)) (rBHi := rHi9 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 18) - tailHi (rLo9 (18 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 18 0).1 (table9RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (18 + 1))
          ≤ (((tailHiFix (table9RLo.getD (18 + 1) 0).1
              (table9RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 18) : ℚ) : ℝ) - ((tailHi (rLo9 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 18) - tailLo (rHi9 (18 + 1))
        ≤ (((cellHiZ9 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 18)
          ≤ (((tailHiFix (table9RLo.getD 18 0).1
              (table9RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (18 + 1) 0).1
            (table9RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 18) : ℚ) : ℝ) - ((tailLo (rHi9 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_19 :
    max 0 ((((table9CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 19 0 = cellLoZ9 19 := rfl
  have hCH : table9CellHi.getD 19 0 = cellHiZ9 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 19) (rAHi := rHi9 19)
    (rBLo := rLo9 (19 + 1)) (rBHi := rHi9 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 19) - tailHi (rLo9 (19 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 19 0).1 (table9RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (19 + 1))
          ≤ (((tailHiFix (table9RLo.getD (19 + 1) 0).1
              (table9RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 19) : ℚ) : ℝ) - ((tailHi (rLo9 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 19) - tailLo (rHi9 (19 + 1))
        ≤ (((cellHiZ9 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 19)
          ≤ (((tailHiFix (table9RLo.getD 19 0).1
              (table9RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (19 + 1) 0).1
            (table9RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 19) : ℚ) : ℝ) - ((tailLo (rHi9 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_20 :
    max 0 ((((table9CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 20 0 = cellLoZ9 20 := rfl
  have hCH : table9CellHi.getD 20 0 = cellHiZ9 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 20) (rAHi := rHi9 20)
    (rBLo := rLo9 (20 + 1)) (rBHi := rHi9 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 20) - tailHi (rLo9 (20 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 20 0).1 (table9RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (20 + 1))
          ≤ (((tailHiFix (table9RLo.getD (20 + 1) 0).1
              (table9RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 20) : ℚ) : ℝ) - ((tailHi (rLo9 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 20) - tailLo (rHi9 (20 + 1))
        ≤ (((cellHiZ9 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 20)
          ≤ (((tailHiFix (table9RLo.getD 20 0).1
              (table9RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (20 + 1) 0).1
            (table9RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 20) : ℚ) : ℝ) - ((tailLo (rHi9 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_21 :
    max 0 ((((table9CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 21 0 = cellLoZ9 21 := rfl
  have hCH : table9CellHi.getD 21 0 = cellHiZ9 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 21) (rAHi := rHi9 21)
    (rBLo := rLo9 (21 + 1)) (rBHi := rHi9 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 21) - tailHi (rLo9 (21 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 21 0).1 (table9RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (21 + 1))
          ≤ (((tailHiFix (table9RLo.getD (21 + 1) 0).1
              (table9RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 21) : ℚ) : ℝ) - ((tailHi (rLo9 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 21) - tailLo (rHi9 (21 + 1))
        ≤ (((cellHiZ9 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 21)
          ≤ (((tailHiFix (table9RLo.getD 21 0).1
              (table9RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (21 + 1) 0).1
            (table9RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 21) : ℚ) : ℝ) - ((tailLo (rHi9 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_22 :
    max 0 ((((table9CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 22 0 = cellLoZ9 22 := rfl
  have hCH : table9CellHi.getD 22 0 = cellHiZ9 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 22) (rAHi := rHi9 22)
    (rBLo := rLo9 (22 + 1)) (rBHi := rHi9 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 22) - tailHi (rLo9 (22 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 22 0).1 (table9RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (22 + 1))
          ≤ (((tailHiFix (table9RLo.getD (22 + 1) 0).1
              (table9RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 22) : ℚ) : ℝ) - ((tailHi (rLo9 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 22) - tailLo (rHi9 (22 + 1))
        ≤ (((cellHiZ9 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 22)
          ≤ (((tailHiFix (table9RLo.getD 22 0).1
              (table9RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (22 + 1) 0).1
            (table9RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 22) : ℚ) : ℝ) - ((tailLo (rHi9 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_23 :
    max 0 ((((table9CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 23 0 = cellLoZ9 23 := rfl
  have hCH : table9CellHi.getD 23 0 = cellHiZ9 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 23) (rAHi := rHi9 23)
    (rBLo := rLo9 (23 + 1)) (rBHi := rHi9 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 23) - tailHi (rLo9 (23 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 23 0).1 (table9RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (23 + 1))
          ≤ (((tailHiFix (table9RLo.getD (23 + 1) 0).1
              (table9RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 23) : ℚ) : ℝ) - ((tailHi (rLo9 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 23) - tailLo (rHi9 (23 + 1))
        ≤ (((cellHiZ9 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 23)
          ≤ (((tailHiFix (table9RLo.getD 23 0).1
              (table9RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (23 + 1) 0).1
            (table9RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 23) : ℚ) : ℝ) - ((tailLo (rHi9 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_24 :
    max 0 ((((table9CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 24 0 = cellLoZ9 24 := rfl
  have hCH : table9CellHi.getD 24 0 = cellHiZ9 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 24) (rAHi := rHi9 24)
    (rBLo := rLo9 (24 + 1)) (rBHi := rHi9 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 24) - tailHi (rLo9 (24 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 24 0).1 (table9RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (24 + 1))
          ≤ (((tailHiFix (table9RLo.getD (24 + 1) 0).1
              (table9RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 24) : ℚ) : ℝ) - ((tailHi (rLo9 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 24) - tailLo (rHi9 (24 + 1))
        ≤ (((cellHiZ9 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 24)
          ≤ (((tailHiFix (table9RLo.getD 24 0).1
              (table9RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (24 + 1) 0).1
            (table9RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 24) : ℚ) : ℝ) - ((tailLo (rHi9 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_25 :
    max 0 ((((table9CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 25 0 = cellLoZ9 25 := rfl
  have hCH : table9CellHi.getD 25 0 = cellHiZ9 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 25) (rAHi := rHi9 25)
    (rBLo := rLo9 (25 + 1)) (rBHi := rHi9 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 25) - tailHi (rLo9 (25 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 25 0).1 (table9RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (25 + 1))
          ≤ (((tailHiFix (table9RLo.getD (25 + 1) 0).1
              (table9RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 25) : ℚ) : ℝ) - ((tailHi (rLo9 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 25) - tailLo (rHi9 (25 + 1))
        ≤ (((cellHiZ9 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 25)
          ≤ (((tailHiFix (table9RLo.getD 25 0).1
              (table9RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (25 + 1) 0).1
            (table9RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 25) : ℚ) : ℝ) - ((tailLo (rHi9 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_26 :
    max 0 ((((table9CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 26 0 = cellLoZ9 26 := rfl
  have hCH : table9CellHi.getD 26 0 = cellHiZ9 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 26) (rAHi := rHi9 26)
    (rBLo := rLo9 (26 + 1)) (rBHi := rHi9 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 26) - tailHi (rLo9 (26 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 26 0).1 (table9RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (26 + 1))
          ≤ (((tailHiFix (table9RLo.getD (26 + 1) 0).1
              (table9RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 26) : ℚ) : ℝ) - ((tailHi (rLo9 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 26) - tailLo (rHi9 (26 + 1))
        ≤ (((cellHiZ9 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 26)
          ≤ (((tailHiFix (table9RLo.getD 26 0).1
              (table9RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (26 + 1) 0).1
            (table9RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 26) : ℚ) : ℝ) - ((tailLo (rHi9 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_27 :
    max 0 ((((table9CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 27 0 = cellLoZ9 27 := rfl
  have hCH : table9CellHi.getD 27 0 = cellHiZ9 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 27) (rAHi := rHi9 27)
    (rBLo := rLo9 (27 + 1)) (rBHi := rHi9 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 27) - tailHi (rLo9 (27 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 27 0).1 (table9RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (27 + 1))
          ≤ (((tailHiFix (table9RLo.getD (27 + 1) 0).1
              (table9RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 27) : ℚ) : ℝ) - ((tailHi (rLo9 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 27) - tailLo (rHi9 (27 + 1))
        ≤ (((cellHiZ9 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 27)
          ≤ (((tailHiFix (table9RLo.getD 27 0).1
              (table9RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (27 + 1) 0).1
            (table9RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 27) : ℚ) : ℝ) - ((tailLo (rHi9 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_28 :
    max 0 ((((table9CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 28 0 = cellLoZ9 28 := rfl
  have hCH : table9CellHi.getD 28 0 = cellHiZ9 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 28) (rAHi := rHi9 28)
    (rBLo := rLo9 (28 + 1)) (rBHi := rHi9 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 28) - tailHi (rLo9 (28 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 28 0).1 (table9RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (28 + 1))
          ≤ (((tailHiFix (table9RLo.getD (28 + 1) 0).1
              (table9RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 28) : ℚ) : ℝ) - ((tailHi (rLo9 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 28) - tailLo (rHi9 (28 + 1))
        ≤ (((cellHiZ9 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 28)
          ≤ (((tailHiFix (table9RLo.getD 28 0).1
              (table9RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (28 + 1) 0).1
            (table9RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 28) : ℚ) : ℝ) - ((tailLo (rHi9 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_29 :
    max 0 ((((table9CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 29 0 = cellLoZ9 29 := rfl
  have hCH : table9CellHi.getD 29 0 = cellHiZ9 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 29) (rAHi := rHi9 29)
    (rBLo := rLo9 (29 + 1)) (rBHi := rHi9 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 29) - tailHi (rLo9 (29 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 29 0).1 (table9RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (29 + 1))
          ≤ (((tailHiFix (table9RLo.getD (29 + 1) 0).1
              (table9RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 29) : ℚ) : ℝ) - ((tailHi (rLo9 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 29) - tailLo (rHi9 (29 + 1))
        ≤ (((cellHiZ9 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 29)
          ≤ (((tailHiFix (table9RLo.getD 29 0).1
              (table9RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (29 + 1) 0).1
            (table9RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 29) : ℚ) : ℝ) - ((tailLo (rHi9 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_30 :
    max 0 ((((table9CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 30 0 = cellLoZ9 30 := rfl
  have hCH : table9CellHi.getD 30 0 = cellHiZ9 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 30) (rAHi := rHi9 30)
    (rBLo := rLo9 (30 + 1)) (rBHi := rHi9 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 30) - tailHi (rLo9 (30 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 30 0).1 (table9RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (30 + 1))
          ≤ (((tailHiFix (table9RLo.getD (30 + 1) 0).1
              (table9RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 30) : ℚ) : ℝ) - ((tailHi (rLo9 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 30) - tailLo (rHi9 (30 + 1))
        ≤ (((cellHiZ9 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 30)
          ≤ (((tailHiFix (table9RLo.getD 30 0).1
              (table9RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (30 + 1) 0).1
            (table9RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 30) : ℚ) : ℝ) - ((tailLo (rHi9 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_31 :
    max 0 ((((table9CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 31 0 = cellLoZ9 31 := rfl
  have hCH : table9CellHi.getD 31 0 = cellHiZ9 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 31) (rAHi := rHi9 31)
    (rBLo := rLo9 (31 + 1)) (rBHi := rHi9 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 31) - tailHi (rLo9 (31 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 31 0).1 (table9RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (31 + 1))
          ≤ (((tailHiFix (table9RLo.getD (31 + 1) 0).1
              (table9RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 31) : ℚ) : ℝ) - ((tailHi (rLo9 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 31) - tailLo (rHi9 (31 + 1))
        ≤ (((cellHiZ9 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 31)
          ≤ (((tailHiFix (table9RLo.getD 31 0).1
              (table9RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (31 + 1) 0).1
            (table9RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 31) : ℚ) : ℝ) - ((tailLo (rHi9 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_32 :
    max 0 ((((table9CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 32 0 = cellLoZ9 32 := rfl
  have hCH : table9CellHi.getD 32 0 = cellHiZ9 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 32) (rAHi := rHi9 32)
    (rBLo := rLo9 (32 + 1)) (rBHi := rHi9 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 32) - tailHi (rLo9 (32 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 32 0).1 (table9RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (32 + 1))
          ≤ (((tailHiFix (table9RLo.getD (32 + 1) 0).1
              (table9RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 32) : ℚ) : ℝ) - ((tailHi (rLo9 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 32) - tailLo (rHi9 (32 + 1))
        ≤ (((cellHiZ9 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 32)
          ≤ (((tailHiFix (table9RLo.getD 32 0).1
              (table9RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (32 + 1) 0).1
            (table9RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 32) : ℚ) : ℝ) - ((tailLo (rHi9 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_33 :
    max 0 ((((table9CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 33 0 = cellLoZ9 33 := rfl
  have hCH : table9CellHi.getD 33 0 = cellHiZ9 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 33) (rAHi := rHi9 33)
    (rBLo := rLo9 (33 + 1)) (rBHi := rHi9 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 33) - tailHi (rLo9 (33 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 33 0).1 (table9RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (33 + 1))
          ≤ (((tailHiFix (table9RLo.getD (33 + 1) 0).1
              (table9RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 33) : ℚ) : ℝ) - ((tailHi (rLo9 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 33) - tailLo (rHi9 (33 + 1))
        ≤ (((cellHiZ9 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 33)
          ≤ (((tailHiFix (table9RLo.getD 33 0).1
              (table9RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (33 + 1) 0).1
            (table9RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 33) : ℚ) : ℝ) - ((tailLo (rHi9 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_34 :
    max 0 ((((table9CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 34 0 = cellLoZ9 34 := rfl
  have hCH : table9CellHi.getD 34 0 = cellHiZ9 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 34) (rAHi := rHi9 34)
    (rBLo := rLo9 (34 + 1)) (rBHi := rHi9 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 34) - tailHi (rLo9 (34 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 34 0).1 (table9RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (34 + 1))
          ≤ (((tailHiFix (table9RLo.getD (34 + 1) 0).1
              (table9RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 34) : ℚ) : ℝ) - ((tailHi (rLo9 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 34) - tailLo (rHi9 (34 + 1))
        ≤ (((cellHiZ9 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 34)
          ≤ (((tailHiFix (table9RLo.getD 34 0).1
              (table9RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (34 + 1) 0).1
            (table9RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 34) : ℚ) : ℝ) - ((tailLo (rHi9 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_35 :
    max 0 ((((table9CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 35 0 = cellLoZ9 35 := rfl
  have hCH : table9CellHi.getD 35 0 = cellHiZ9 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 35) (rAHi := rHi9 35)
    (rBLo := rLo9 (35 + 1)) (rBHi := rHi9 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 35) - tailHi (rLo9 (35 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 35 0).1 (table9RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (35 + 1))
          ≤ (((tailHiFix (table9RLo.getD (35 + 1) 0).1
              (table9RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 35) : ℚ) : ℝ) - ((tailHi (rLo9 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 35) - tailLo (rHi9 (35 + 1))
        ≤ (((cellHiZ9 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 35)
          ≤ (((tailHiFix (table9RLo.getD 35 0).1
              (table9RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (35 + 1) 0).1
            (table9RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 35) : ℚ) : ℝ) - ((tailLo (rHi9 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_36 :
    max 0 ((((table9CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 36 0 = cellLoZ9 36 := rfl
  have hCH : table9CellHi.getD 36 0 = cellHiZ9 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 36) (rAHi := rHi9 36)
    (rBLo := rLo9 (36 + 1)) (rBHi := rHi9 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 36) - tailHi (rLo9 (36 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 36 0).1 (table9RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (36 + 1))
          ≤ (((tailHiFix (table9RLo.getD (36 + 1) 0).1
              (table9RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 36) : ℚ) : ℝ) - ((tailHi (rLo9 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 36) - tailLo (rHi9 (36 + 1))
        ≤ (((cellHiZ9 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 36)
          ≤ (((tailHiFix (table9RLo.getD 36 0).1
              (table9RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (36 + 1) 0).1
            (table9RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 36) : ℚ) : ℝ) - ((tailLo (rHi9 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_37 :
    max 0 ((((table9CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 37 0 = cellLoZ9 37 := rfl
  have hCH : table9CellHi.getD 37 0 = cellHiZ9 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 37) (rAHi := rHi9 37)
    (rBLo := rLo9 (37 + 1)) (rBHi := rHi9 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 37) - tailHi (rLo9 (37 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 37 0).1 (table9RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (37 + 1))
          ≤ (((tailHiFix (table9RLo.getD (37 + 1) 0).1
              (table9RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 37) : ℚ) : ℝ) - ((tailHi (rLo9 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 37) - tailLo (rHi9 (37 + 1))
        ≤ (((cellHiZ9 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 37)
          ≤ (((tailHiFix (table9RLo.getD 37 0).1
              (table9RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (37 + 1) 0).1
            (table9RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 37) : ℚ) : ℝ) - ((tailLo (rHi9 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_38 :
    max 0 ((((table9CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 38 0 = cellLoZ9 38 := rfl
  have hCH : table9CellHi.getD 38 0 = cellHiZ9 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 38) (rAHi := rHi9 38)
    (rBLo := rLo9 (38 + 1)) (rBHi := rHi9 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 38) - tailHi (rLo9 (38 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 38 0).1 (table9RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (38 + 1))
          ≤ (((tailHiFix (table9RLo.getD (38 + 1) 0).1
              (table9RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 38) : ℚ) : ℝ) - ((tailHi (rLo9 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 38) - tailLo (rHi9 (38 + 1))
        ≤ (((cellHiZ9 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 38)
          ≤ (((tailHiFix (table9RLo.getD 38 0).1
              (table9RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (38 + 1) 0).1
            (table9RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 38) : ℚ) : ℝ) - ((tailLo (rHi9 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_39 :
    max 0 ((((table9CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 39 0 = cellLoZ9 39 := rfl
  have hCH : table9CellHi.getD 39 0 = cellHiZ9 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 39) (rAHi := rHi9 39)
    (rBLo := rLo9 (39 + 1)) (rBHi := rHi9 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 39) - tailHi (rLo9 (39 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 39 0).1 (table9RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (39 + 1))
          ≤ (((tailHiFix (table9RLo.getD (39 + 1) 0).1
              (table9RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 39) : ℚ) : ℝ) - ((tailHi (rLo9 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 39) - tailLo (rHi9 (39 + 1))
        ≤ (((cellHiZ9 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 39)
          ≤ (((tailHiFix (table9RLo.getD 39 0).1
              (table9RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (39 + 1) 0).1
            (table9RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 39) : ℚ) : ℝ) - ((tailLo (rHi9 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_40 :
    max 0 ((((table9CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 40 0 = cellLoZ9 40 := rfl
  have hCH : table9CellHi.getD 40 0 = cellHiZ9 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 40) (rAHi := rHi9 40)
    (rBLo := rLo9 (40 + 1)) (rBHi := rHi9 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 40) - tailHi (rLo9 (40 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 40 0).1 (table9RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (40 + 1))
          ≤ (((tailHiFix (table9RLo.getD (40 + 1) 0).1
              (table9RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 40) : ℚ) : ℝ) - ((tailHi (rLo9 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 40) - tailLo (rHi9 (40 + 1))
        ≤ (((cellHiZ9 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 40)
          ≤ (((tailHiFix (table9RLo.getD 40 0).1
              (table9RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (40 + 1) 0).1
            (table9RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 40) : ℚ) : ℝ) - ((tailLo (rHi9 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_41 :
    max 0 ((((table9CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 41 0 = cellLoZ9 41 := rfl
  have hCH : table9CellHi.getD 41 0 = cellHiZ9 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 41) (rAHi := rHi9 41)
    (rBLo := rLo9 (41 + 1)) (rBHi := rHi9 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 41) - tailHi (rLo9 (41 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 41 0).1 (table9RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (41 + 1))
          ≤ (((tailHiFix (table9RLo.getD (41 + 1) 0).1
              (table9RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 41) : ℚ) : ℝ) - ((tailHi (rLo9 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 41) - tailLo (rHi9 (41 + 1))
        ≤ (((cellHiZ9 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 41)
          ≤ (((tailHiFix (table9RLo.getD 41 0).1
              (table9RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (41 + 1) 0).1
            (table9RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 41) : ℚ) : ℝ) - ((tailLo (rHi9 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_42 :
    max 0 ((((table9CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 42 0 = cellLoZ9 42 := rfl
  have hCH : table9CellHi.getD 42 0 = cellHiZ9 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 42) (rAHi := rHi9 42)
    (rBLo := rLo9 (42 + 1)) (rBHi := rHi9 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 42) - tailHi (rLo9 (42 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 42 0).1 (table9RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (42 + 1))
          ≤ (((tailHiFix (table9RLo.getD (42 + 1) 0).1
              (table9RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 42) : ℚ) : ℝ) - ((tailHi (rLo9 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 42) - tailLo (rHi9 (42 + 1))
        ≤ (((cellHiZ9 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 42)
          ≤ (((tailHiFix (table9RLo.getD 42 0).1
              (table9RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (42 + 1) 0).1
            (table9RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 42) : ℚ) : ℝ) - ((tailLo (rHi9 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_43 :
    max 0 ((((table9CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 43 0 = cellLoZ9 43 := rfl
  have hCH : table9CellHi.getD 43 0 = cellHiZ9 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 43) (rAHi := rHi9 43)
    (rBLo := rLo9 (43 + 1)) (rBHi := rHi9 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 43) - tailHi (rLo9 (43 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 43 0).1 (table9RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (43 + 1))
          ≤ (((tailHiFix (table9RLo.getD (43 + 1) 0).1
              (table9RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 43) : ℚ) : ℝ) - ((tailHi (rLo9 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 43) - tailLo (rHi9 (43 + 1))
        ≤ (((cellHiZ9 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 43)
          ≤ (((tailHiFix (table9RLo.getD 43 0).1
              (table9RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (43 + 1) 0).1
            (table9RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 43) : ℚ) : ℝ) - ((tailLo (rHi9 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_44 :
    max 0 ((((table9CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 44 0 = cellLoZ9 44 := rfl
  have hCH : table9CellHi.getD 44 0 = cellHiZ9 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 44) (rAHi := rHi9 44)
    (rBLo := rLo9 (44 + 1)) (rBHi := rHi9 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 44) - tailHi (rLo9 (44 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 44 0).1 (table9RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (44 + 1))
          ≤ (((tailHiFix (table9RLo.getD (44 + 1) 0).1
              (table9RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 44) : ℚ) : ℝ) - ((tailHi (rLo9 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 44) - tailLo (rHi9 (44 + 1))
        ≤ (((cellHiZ9 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 44)
          ≤ (((tailHiFix (table9RLo.getD 44 0).1
              (table9RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (44 + 1) 0).1
            (table9RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 44) : ℚ) : ℝ) - ((tailLo (rHi9 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_45 :
    max 0 ((((table9CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 45 0 = cellLoZ9 45 := rfl
  have hCH : table9CellHi.getD 45 0 = cellHiZ9 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 45) (rAHi := rHi9 45)
    (rBLo := rLo9 (45 + 1)) (rBHi := rHi9 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 45) - tailHi (rLo9 (45 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 45 0).1 (table9RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (45 + 1))
          ≤ (((tailHiFix (table9RLo.getD (45 + 1) 0).1
              (table9RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 45) : ℚ) : ℝ) - ((tailHi (rLo9 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 45) - tailLo (rHi9 (45 + 1))
        ≤ (((cellHiZ9 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 45)
          ≤ (((tailHiFix (table9RLo.getD 45 0).1
              (table9RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (45 + 1) 0).1
            (table9RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 45) : ℚ) : ℝ) - ((tailLo (rHi9 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_46 :
    max 0 ((((table9CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 46 0 = cellLoZ9 46 := rfl
  have hCH : table9CellHi.getD 46 0 = cellHiZ9 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 46) (rAHi := rHi9 46)
    (rBLo := rLo9 (46 + 1)) (rBHi := rHi9 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 46) - tailHi (rLo9 (46 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 46 0).1 (table9RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (46 + 1))
          ≤ (((tailHiFix (table9RLo.getD (46 + 1) 0).1
              (table9RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 46) : ℚ) : ℝ) - ((tailHi (rLo9 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 46) - tailLo (rHi9 (46 + 1))
        ≤ (((cellHiZ9 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 46)
          ≤ (((tailHiFix (table9RLo.getD 46 0).1
              (table9RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (46 + 1) 0).1
            (table9RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 46) : ℚ) : ℝ) - ((tailLo (rHi9 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_47 :
    max 0 ((((table9CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 47 0 = cellLoZ9 47 := rfl
  have hCH : table9CellHi.getD 47 0 = cellHiZ9 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 47) (rAHi := rHi9 47)
    (rBLo := rLo9 (47 + 1)) (rBHi := rHi9 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 47) - tailHi (rLo9 (47 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 47 0).1 (table9RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (47 + 1))
          ≤ (((tailHiFix (table9RLo.getD (47 + 1) 0).1
              (table9RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 47) : ℚ) : ℝ) - ((tailHi (rLo9 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 47) - tailLo (rHi9 (47 + 1))
        ≤ (((cellHiZ9 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 47)
          ≤ (((tailHiFix (table9RLo.getD 47 0).1
              (table9RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (47 + 1) 0).1
            (table9RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 47) : ℚ) : ℝ) - ((tailLo (rHi9 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_48 :
    max 0 ((((table9CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 48 0 = cellLoZ9 48 := rfl
  have hCH : table9CellHi.getD 48 0 = cellHiZ9 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 48) (rAHi := rHi9 48)
    (rBLo := rLo9 (48 + 1)) (rBHi := rHi9 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 48) - tailHi (rLo9 (48 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 48 0).1 (table9RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (48 + 1))
          ≤ (((tailHiFix (table9RLo.getD (48 + 1) 0).1
              (table9RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 48) : ℚ) : ℝ) - ((tailHi (rLo9 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 48) - tailLo (rHi9 (48 + 1))
        ≤ (((cellHiZ9 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 48)
          ≤ (((tailHiFix (table9RLo.getD 48 0).1
              (table9RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (48 + 1) 0).1
            (table9RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 48) : ℚ) : ℝ) - ((tailLo (rHi9 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_49 :
    max 0 ((((table9CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 49 0 = cellLoZ9 49 := rfl
  have hCH : table9CellHi.getD 49 0 = cellHiZ9 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 49) (rAHi := rHi9 49)
    (rBLo := rLo9 (49 + 1)) (rBHi := rHi9 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 49) - tailHi (rLo9 (49 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 49 0).1 (table9RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (49 + 1))
          ≤ (((tailHiFix (table9RLo.getD (49 + 1) 0).1
              (table9RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 49) : ℚ) : ℝ) - ((tailHi (rLo9 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 49) - tailLo (rHi9 (49 + 1))
        ≤ (((cellHiZ9 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 49)
          ≤ (((tailHiFix (table9RLo.getD 49 0).1
              (table9RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (49 + 1) 0).1
            (table9RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 49) : ℚ) : ℝ) - ((tailLo (rHi9 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_50 :
    max 0 ((((table9CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 50 0 = cellLoZ9 50 := rfl
  have hCH : table9CellHi.getD 50 0 = cellHiZ9 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 50) (rAHi := rHi9 50)
    (rBLo := rLo9 (50 + 1)) (rBHi := rHi9 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 50) - tailHi (rLo9 (50 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 50 0).1 (table9RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (50 + 1))
          ≤ (((tailHiFix (table9RLo.getD (50 + 1) 0).1
              (table9RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 50) : ℚ) : ℝ) - ((tailHi (rLo9 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 50) - tailLo (rHi9 (50 + 1))
        ≤ (((cellHiZ9 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 50)
          ≤ (((tailHiFix (table9RLo.getD 50 0).1
              (table9RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (50 + 1) 0).1
            (table9RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 50) : ℚ) : ℝ) - ((tailLo (rHi9 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_51 :
    max 0 ((((table9CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 51 0 = cellLoZ9 51 := rfl
  have hCH : table9CellHi.getD 51 0 = cellHiZ9 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 51) (rAHi := rHi9 51)
    (rBLo := rLo9 (51 + 1)) (rBHi := rHi9 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 51) - tailHi (rLo9 (51 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 51 0).1 (table9RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (51 + 1))
          ≤ (((tailHiFix (table9RLo.getD (51 + 1) 0).1
              (table9RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 51) : ℚ) : ℝ) - ((tailHi (rLo9 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 51) - tailLo (rHi9 (51 + 1))
        ≤ (((cellHiZ9 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 51)
          ≤ (((tailHiFix (table9RLo.getD 51 0).1
              (table9RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (51 + 1) 0).1
            (table9RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 51) : ℚ) : ℝ) - ((tailLo (rHi9 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_52 :
    max 0 ((((table9CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 52 0 = cellLoZ9 52 := rfl
  have hCH : table9CellHi.getD 52 0 = cellHiZ9 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 52) (rAHi := rHi9 52)
    (rBLo := rLo9 (52 + 1)) (rBHi := rHi9 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 52) - tailHi (rLo9 (52 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 52 0).1 (table9RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (52 + 1))
          ≤ (((tailHiFix (table9RLo.getD (52 + 1) 0).1
              (table9RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 52) : ℚ) : ℝ) - ((tailHi (rLo9 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 52) - tailLo (rHi9 (52 + 1))
        ≤ (((cellHiZ9 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 52)
          ≤ (((tailHiFix (table9RLo.getD 52 0).1
              (table9RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (52 + 1) 0).1
            (table9RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 52) : ℚ) : ℝ) - ((tailLo (rHi9 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_53 :
    max 0 ((((table9CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 53 0 = cellLoZ9 53 := rfl
  have hCH : table9CellHi.getD 53 0 = cellHiZ9 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 53) (rAHi := rHi9 53)
    (rBLo := rLo9 (53 + 1)) (rBHi := rHi9 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 53) - tailHi (rLo9 (53 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 53 0).1 (table9RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (53 + 1))
          ≤ (((tailHiFix (table9RLo.getD (53 + 1) 0).1
              (table9RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 53) : ℚ) : ℝ) - ((tailHi (rLo9 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 53) - tailLo (rHi9 (53 + 1))
        ≤ (((cellHiZ9 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 53)
          ≤ (((tailHiFix (table9RLo.getD 53 0).1
              (table9RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (53 + 1) 0).1
            (table9RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 53) : ℚ) : ℝ) - ((tailLo (rHi9 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_54 :
    max 0 ((((table9CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 54 0 = cellLoZ9 54 := rfl
  have hCH : table9CellHi.getD 54 0 = cellHiZ9 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 54) (rAHi := rHi9 54)
    (rBLo := rLo9 (54 + 1)) (rBHi := rHi9 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 54) - tailHi (rLo9 (54 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 54 0).1 (table9RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (54 + 1))
          ≤ (((tailHiFix (table9RLo.getD (54 + 1) 0).1
              (table9RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 54) : ℚ) : ℝ) - ((tailHi (rLo9 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 54) - tailLo (rHi9 (54 + 1))
        ≤ (((cellHiZ9 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 54)
          ≤ (((tailHiFix (table9RLo.getD 54 0).1
              (table9RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (54 + 1) 0).1
            (table9RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 54) : ℚ) : ℝ) - ((tailLo (rHi9 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_55 :
    max 0 ((((table9CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 55 0 = cellLoZ9 55 := rfl
  have hCH : table9CellHi.getD 55 0 = cellHiZ9 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 55) (rAHi := rHi9 55)
    (rBLo := rLo9 (55 + 1)) (rBHi := rHi9 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 55) - tailHi (rLo9 (55 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 55 0).1 (table9RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (55 + 1))
          ≤ (((tailHiFix (table9RLo.getD (55 + 1) 0).1
              (table9RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 55) : ℚ) : ℝ) - ((tailHi (rLo9 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 55) - tailLo (rHi9 (55 + 1))
        ≤ (((cellHiZ9 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 55)
          ≤ (((tailHiFix (table9RLo.getD 55 0).1
              (table9RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (55 + 1) 0).1
            (table9RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 55) : ℚ) : ℝ) - ((tailLo (rHi9 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_56 :
    max 0 ((((table9CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 56 0 = cellLoZ9 56 := rfl
  have hCH : table9CellHi.getD 56 0 = cellHiZ9 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 56) (rAHi := rHi9 56)
    (rBLo := rLo9 (56 + 1)) (rBHi := rHi9 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 56) - tailHi (rLo9 (56 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 56 0).1 (table9RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (56 + 1))
          ≤ (((tailHiFix (table9RLo.getD (56 + 1) 0).1
              (table9RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 56) : ℚ) : ℝ) - ((tailHi (rLo9 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 56) - tailLo (rHi9 (56 + 1))
        ≤ (((cellHiZ9 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 56)
          ≤ (((tailHiFix (table9RLo.getD 56 0).1
              (table9RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (56 + 1) 0).1
            (table9RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 56) : ℚ) : ℝ) - ((tailLo (rHi9 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_57 :
    max 0 ((((table9CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 57 0 = cellLoZ9 57 := rfl
  have hCH : table9CellHi.getD 57 0 = cellHiZ9 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 57) (rAHi := rHi9 57)
    (rBLo := rLo9 (57 + 1)) (rBHi := rHi9 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 57) - tailHi (rLo9 (57 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 57 0).1 (table9RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (57 + 1))
          ≤ (((tailHiFix (table9RLo.getD (57 + 1) 0).1
              (table9RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 57) : ℚ) : ℝ) - ((tailHi (rLo9 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 57) - tailLo (rHi9 (57 + 1))
        ≤ (((cellHiZ9 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 57)
          ≤ (((tailHiFix (table9RLo.getD 57 0).1
              (table9RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (57 + 1) 0).1
            (table9RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 57) : ℚ) : ℝ) - ((tailLo (rHi9 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_58 :
    max 0 ((((table9CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 58 0 = cellLoZ9 58 := rfl
  have hCH : table9CellHi.getD 58 0 = cellHiZ9 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 58) (rAHi := rHi9 58)
    (rBLo := rLo9 (58 + 1)) (rBHi := rHi9 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 58) - tailHi (rLo9 (58 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 58 0).1 (table9RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (58 + 1))
          ≤ (((tailHiFix (table9RLo.getD (58 + 1) 0).1
              (table9RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 58) : ℚ) : ℝ) - ((tailHi (rLo9 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 58) - tailLo (rHi9 (58 + 1))
        ≤ (((cellHiZ9 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 58)
          ≤ (((tailHiFix (table9RLo.getD 58 0).1
              (table9RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (58 + 1) 0).1
            (table9RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 58) : ℚ) : ℝ) - ((tailLo (rHi9 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_59 :
    max 0 ((((table9CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 59 0 = cellLoZ9 59 := rfl
  have hCH : table9CellHi.getD 59 0 = cellHiZ9 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 59) (rAHi := rHi9 59)
    (rBLo := rLo9 (59 + 1)) (rBHi := rHi9 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 59) - tailHi (rLo9 (59 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 59 0).1 (table9RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (59 + 1))
          ≤ (((tailHiFix (table9RLo.getD (59 + 1) 0).1
              (table9RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 59) : ℚ) : ℝ) - ((tailHi (rLo9 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 59) - tailLo (rHi9 (59 + 1))
        ≤ (((cellHiZ9 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 59)
          ≤ (((tailHiFix (table9RLo.getD 59 0).1
              (table9RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (59 + 1) 0).1
            (table9RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 59) : ℚ) : ℝ) - ((tailLo (rHi9 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_60 :
    max 0 ((((table9CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 60 0 = cellLoZ9 60 := rfl
  have hCH : table9CellHi.getD 60 0 = cellHiZ9 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 60) (rAHi := rHi9 60)
    (rBLo := rLo9 (60 + 1)) (rBHi := rHi9 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 60) - tailHi (rLo9 (60 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 60 0).1 (table9RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (60 + 1))
          ≤ (((tailHiFix (table9RLo.getD (60 + 1) 0).1
              (table9RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 60) : ℚ) : ℝ) - ((tailHi (rLo9 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 60) - tailLo (rHi9 (60 + 1))
        ≤ (((cellHiZ9 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 60)
          ≤ (((tailHiFix (table9RLo.getD 60 0).1
              (table9RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (60 + 1) 0).1
            (table9RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 60) : ℚ) : ℝ) - ((tailLo (rHi9 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_61 :
    max 0 ((((table9CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 61 0 = cellLoZ9 61 := rfl
  have hCH : table9CellHi.getD 61 0 = cellHiZ9 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 61) (rAHi := rHi9 61)
    (rBLo := rLo9 (61 + 1)) (rBHi := rHi9 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 61) - tailHi (rLo9 (61 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 61 0).1 (table9RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (61 + 1))
          ≤ (((tailHiFix (table9RLo.getD (61 + 1) 0).1
              (table9RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 61) : ℚ) : ℝ) - ((tailHi (rLo9 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 61) - tailLo (rHi9 (61 + 1))
        ≤ (((cellHiZ9 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 61)
          ≤ (((tailHiFix (table9RLo.getD 61 0).1
              (table9RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (61 + 1) 0).1
            (table9RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 61) : ℚ) : ℝ) - ((tailLo (rHi9 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_62 :
    max 0 ((((table9CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 62 0 = cellLoZ9 62 := rfl
  have hCH : table9CellHi.getD 62 0 = cellHiZ9 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 62) (rAHi := rHi9 62)
    (rBLo := rLo9 (62 + 1)) (rBHi := rHi9 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 62) - tailHi (rLo9 (62 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 62 0).1 (table9RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (62 + 1))
          ≤ (((tailHiFix (table9RLo.getD (62 + 1) 0).1
              (table9RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 62) : ℚ) : ℝ) - ((tailHi (rLo9 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 62) - tailLo (rHi9 (62 + 1))
        ≤ (((cellHiZ9 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 62)
          ≤ (((tailHiFix (table9RLo.getD 62 0).1
              (table9RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (62 + 1) 0).1
            (table9RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 62) : ℚ) : ℝ) - ((tailLo (rHi9 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 9, cell `k`**: the mass of `{z | θ9 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table9CellLo[k]` / `table9CellHi[k]`. -/
theorem d2_cdf_cell9_63 :
    max 0 ((((table9CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta9 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table9CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table9CellLo.getD 63 0 = cellLoZ9 63 := rfl
  have hCH : table9CellHi.getD 63 0 = cellHiZ9 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
        (by norm_num) (by norm_num) d2_theta9_pos]
  have hALo : ((rLo9 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  have hBLo : ((rLo9 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (546/1525 : ℝ)) (by norm_num) d2_theta9_pos
      d2_theta9_le ?_ ?_
    · norm_num [rLo9, table9RLo, List.getD]
    · unfold rLo9
      norm_num [table9RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)
      ≤ ((rHi9 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta9) (w := (575/1606 : ℝ)) (by norm_num) (by norm_num)
      d2_theta9_ge ?_ ?_
    · norm_num [rHi9, table9RHi, List.getD]
    · unfold rHi9
      norm_num [table9RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta9)
    (by norm_num) (by norm_num) d2_theta9_pos
    (rALo := rLo9 63) (rAHi := rHi9 63)
    (rBLo := rLo9 (63 + 1)) (rBHi := rHi9 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo9, table9RLo, List.getD])
    (by norm_num [rLo9, table9RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ9 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi9 63) - tailHi (rLo9 (63 + 1)) := by
      have h1 : (((tailLoFix (table9RHi.getD 63 0).1 (table9RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi9 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo9 (63 + 1))
          ≤ (((tailHiFix (table9RLo.getD (63 + 1) 0).1
              (table9RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ9 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi9 63) : ℚ) : ℝ) - ((tailHi (rLo9 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta9)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta9_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo9 63) - tailLo (rHi9 (63 + 1))
        ≤ (((cellHiZ9 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo9 63)
          ≤ (((tailHiFix (table9RLo.getD 63 0).1
              (table9RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table9RHi.getD (63 + 1) 0).1
            (table9RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi9 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ9]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo9 63) : ℚ) : ℝ) - ((tailLo (rHi9 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ9 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table9_cellHi_sum_eq :
    table9CellHi.sum = 10000647648852331027979177987062252307668 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table9_cellLo_sum_eq :
    table9CellLo.sum = 9999352351147668972020817959073015734528 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table9_cellLo_clamped_sum_eq :
    (table9CellLo.map (fun x => max 0 x)).sum = 9999352473065520073158946035962856116364 := by decide

end SteinGate
