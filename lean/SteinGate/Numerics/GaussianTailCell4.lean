/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-4 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 4 are bracketed by `D2CDFTable4`.

## Roadmap

- ✔ `d2_theta4_ge`, `d2_theta4_le`, `d2_theta4_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell4_0 … d2_cdf_cell4_63` — the 64 cell bounds.
- ✔ `table4_cellHi_sum_eq`, `table4_cellLo_sum_eq`,
  `table4_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable4

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 4 -/

/-- `245/3728 ≤ d2_theta4`. -/
theorem d2_theta4_ge : (245/3728 : ℝ) ≤ d2_theta4 := by
  have hb := d2_eigenvalues₀_bracket (4 : Fin 12)
  change (d2_bracketLo (4 : Fin 12) : ℝ) ≤ d2_theta4 ∧
    d2_theta4 ≤ (d2_bracketHi (4 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta4 ≤ 37/563`. -/
theorem d2_theta4_le : d2_theta4 ≤ (37/563 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (4 : Fin 12)
  change (d2_bracketLo (4 : Fin 12) : ℝ) ≤ d2_theta4 ∧
    d2_theta4 ≤ (d2_bracketHi (4 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta4 > 0`. -/
theorem d2_theta4_pos : 0 < d2_theta4 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 245/3728) d2_theta4_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo4 k = p/q` for the lower boundary bracket `(p, q) = table4RLo[k]`. -/
def rLo4 (k : ℕ) : ℚ :=
  ((table4RLo.getD k 0).1 : ℚ) / ((table4RLo.getD k 0).2 : ℚ)

/-- `rHi4 k = p/q` for the upper boundary bracket `(p, q) = table4RHi[k]`. -/
def rHi4 (k : ℕ) : ℚ :=
  ((table4RHi.getD k 0).1 : ℚ) / ((table4RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ4 (k : ℕ) : ℤ :=
  (tailLoFix (table4RHi.getD k 0).1 (table4RHi.getD k 0).2).lo
    - (tailHiFix (table4RLo.getD (k+1) 0).1 (table4RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ4 (k : ℕ) : ℤ :=
  (tailHiFix (table4RLo.getD k 0).1 (table4RLo.getD k 0).2).hi
    - (tailLoFix (table4RHi.getD (k+1) 0).1 (table4RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_0 :
    max 0 ((((table4CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 0 0 = cellLoZ4 0 := rfl
  have hCH : table4CellHi.getD 0 0 = cellHiZ4 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 0) (rAHi := rHi4 0)
    (rBLo := rLo4 (0 + 1)) (rBHi := rHi4 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 0) - tailHi (rLo4 (0 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 0 0).1 (table4RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (0 + 1))
          ≤ (((tailHiFix (table4RLo.getD (0 + 1) 0).1
              (table4RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 0) : ℚ) : ℝ) - ((tailHi (rLo4 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 0) - tailLo (rHi4 (0 + 1))
        ≤ (((cellHiZ4 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 0)
          ≤ (((tailHiFix (table4RLo.getD 0 0).1
              (table4RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (0 + 1) 0).1
            (table4RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 0) : ℚ) : ℝ) - ((tailLo (rHi4 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_1 :
    max 0 ((((table4CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 1 0 = cellLoZ4 1 := rfl
  have hCH : table4CellHi.getD 1 0 = cellHiZ4 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 1) (rAHi := rHi4 1)
    (rBLo := rLo4 (1 + 1)) (rBHi := rHi4 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 1) - tailHi (rLo4 (1 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 1 0).1 (table4RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (1 + 1))
          ≤ (((tailHiFix (table4RLo.getD (1 + 1) 0).1
              (table4RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 1) : ℚ) : ℝ) - ((tailHi (rLo4 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 1) - tailLo (rHi4 (1 + 1))
        ≤ (((cellHiZ4 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 1)
          ≤ (((tailHiFix (table4RLo.getD 1 0).1
              (table4RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (1 + 1) 0).1
            (table4RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 1) : ℚ) : ℝ) - ((tailLo (rHi4 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_2 :
    max 0 ((((table4CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 2 0 = cellLoZ4 2 := rfl
  have hCH : table4CellHi.getD 2 0 = cellHiZ4 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 2) (rAHi := rHi4 2)
    (rBLo := rLo4 (2 + 1)) (rBHi := rHi4 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 2) - tailHi (rLo4 (2 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 2 0).1 (table4RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (2 + 1))
          ≤ (((tailHiFix (table4RLo.getD (2 + 1) 0).1
              (table4RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 2) : ℚ) : ℝ) - ((tailHi (rLo4 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 2) - tailLo (rHi4 (2 + 1))
        ≤ (((cellHiZ4 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 2)
          ≤ (((tailHiFix (table4RLo.getD 2 0).1
              (table4RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (2 + 1) 0).1
            (table4RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 2) : ℚ) : ℝ) - ((tailLo (rHi4 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_3 :
    max 0 ((((table4CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 3 0 = cellLoZ4 3 := rfl
  have hCH : table4CellHi.getD 3 0 = cellHiZ4 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 3) (rAHi := rHi4 3)
    (rBLo := rLo4 (3 + 1)) (rBHi := rHi4 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 3) - tailHi (rLo4 (3 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 3 0).1 (table4RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (3 + 1))
          ≤ (((tailHiFix (table4RLo.getD (3 + 1) 0).1
              (table4RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 3) : ℚ) : ℝ) - ((tailHi (rLo4 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 3) - tailLo (rHi4 (3 + 1))
        ≤ (((cellHiZ4 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 3)
          ≤ (((tailHiFix (table4RLo.getD 3 0).1
              (table4RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (3 + 1) 0).1
            (table4RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 3) : ℚ) : ℝ) - ((tailLo (rHi4 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_4 :
    max 0 ((((table4CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 4 0 = cellLoZ4 4 := rfl
  have hCH : table4CellHi.getD 4 0 = cellHiZ4 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 4) (rAHi := rHi4 4)
    (rBLo := rLo4 (4 + 1)) (rBHi := rHi4 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 4) - tailHi (rLo4 (4 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 4 0).1 (table4RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (4 + 1))
          ≤ (((tailHiFix (table4RLo.getD (4 + 1) 0).1
              (table4RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 4) : ℚ) : ℝ) - ((tailHi (rLo4 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 4) - tailLo (rHi4 (4 + 1))
        ≤ (((cellHiZ4 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 4)
          ≤ (((tailHiFix (table4RLo.getD 4 0).1
              (table4RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (4 + 1) 0).1
            (table4RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 4) : ℚ) : ℝ) - ((tailLo (rHi4 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_5 :
    max 0 ((((table4CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 5 0 = cellLoZ4 5 := rfl
  have hCH : table4CellHi.getD 5 0 = cellHiZ4 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 5) (rAHi := rHi4 5)
    (rBLo := rLo4 (5 + 1)) (rBHi := rHi4 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 5) - tailHi (rLo4 (5 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 5 0).1 (table4RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (5 + 1))
          ≤ (((tailHiFix (table4RLo.getD (5 + 1) 0).1
              (table4RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 5) : ℚ) : ℝ) - ((tailHi (rLo4 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 5) - tailLo (rHi4 (5 + 1))
        ≤ (((cellHiZ4 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 5)
          ≤ (((tailHiFix (table4RLo.getD 5 0).1
              (table4RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (5 + 1) 0).1
            (table4RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 5) : ℚ) : ℝ) - ((tailLo (rHi4 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_6 :
    max 0 ((((table4CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 6 0 = cellLoZ4 6 := rfl
  have hCH : table4CellHi.getD 6 0 = cellHiZ4 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 6) (rAHi := rHi4 6)
    (rBLo := rLo4 (6 + 1)) (rBHi := rHi4 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 6) - tailHi (rLo4 (6 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 6 0).1 (table4RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (6 + 1))
          ≤ (((tailHiFix (table4RLo.getD (6 + 1) 0).1
              (table4RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 6) : ℚ) : ℝ) - ((tailHi (rLo4 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 6) - tailLo (rHi4 (6 + 1))
        ≤ (((cellHiZ4 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 6)
          ≤ (((tailHiFix (table4RLo.getD 6 0).1
              (table4RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (6 + 1) 0).1
            (table4RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 6) : ℚ) : ℝ) - ((tailLo (rHi4 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_7 :
    max 0 ((((table4CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 7 0 = cellLoZ4 7 := rfl
  have hCH : table4CellHi.getD 7 0 = cellHiZ4 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 7) (rAHi := rHi4 7)
    (rBLo := rLo4 (7 + 1)) (rBHi := rHi4 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 7) - tailHi (rLo4 (7 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 7 0).1 (table4RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (7 + 1))
          ≤ (((tailHiFix (table4RLo.getD (7 + 1) 0).1
              (table4RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 7) : ℚ) : ℝ) - ((tailHi (rLo4 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 7) - tailLo (rHi4 (7 + 1))
        ≤ (((cellHiZ4 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 7)
          ≤ (((tailHiFix (table4RLo.getD 7 0).1
              (table4RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (7 + 1) 0).1
            (table4RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 7) : ℚ) : ℝ) - ((tailLo (rHi4 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_8 :
    max 0 ((((table4CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 8 0 = cellLoZ4 8 := rfl
  have hCH : table4CellHi.getD 8 0 = cellHiZ4 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 8) (rAHi := rHi4 8)
    (rBLo := rLo4 (8 + 1)) (rBHi := rHi4 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 8) - tailHi (rLo4 (8 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 8 0).1 (table4RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (8 + 1))
          ≤ (((tailHiFix (table4RLo.getD (8 + 1) 0).1
              (table4RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 8) : ℚ) : ℝ) - ((tailHi (rLo4 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 8) - tailLo (rHi4 (8 + 1))
        ≤ (((cellHiZ4 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 8)
          ≤ (((tailHiFix (table4RLo.getD 8 0).1
              (table4RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (8 + 1) 0).1
            (table4RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 8) : ℚ) : ℝ) - ((tailLo (rHi4 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_9 :
    max 0 ((((table4CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 9 0 = cellLoZ4 9 := rfl
  have hCH : table4CellHi.getD 9 0 = cellHiZ4 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 9) (rAHi := rHi4 9)
    (rBLo := rLo4 (9 + 1)) (rBHi := rHi4 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 9) - tailHi (rLo4 (9 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 9 0).1 (table4RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (9 + 1))
          ≤ (((tailHiFix (table4RLo.getD (9 + 1) 0).1
              (table4RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 9) : ℚ) : ℝ) - ((tailHi (rLo4 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 9) - tailLo (rHi4 (9 + 1))
        ≤ (((cellHiZ4 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 9)
          ≤ (((tailHiFix (table4RLo.getD 9 0).1
              (table4RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (9 + 1) 0).1
            (table4RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 9) : ℚ) : ℝ) - ((tailLo (rHi4 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_10 :
    max 0 ((((table4CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 10 0 = cellLoZ4 10 := rfl
  have hCH : table4CellHi.getD 10 0 = cellHiZ4 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 10) (rAHi := rHi4 10)
    (rBLo := rLo4 (10 + 1)) (rBHi := rHi4 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 10) - tailHi (rLo4 (10 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 10 0).1 (table4RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (10 + 1))
          ≤ (((tailHiFix (table4RLo.getD (10 + 1) 0).1
              (table4RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 10) : ℚ) : ℝ) - ((tailHi (rLo4 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 10) - tailLo (rHi4 (10 + 1))
        ≤ (((cellHiZ4 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 10)
          ≤ (((tailHiFix (table4RLo.getD 10 0).1
              (table4RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (10 + 1) 0).1
            (table4RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 10) : ℚ) : ℝ) - ((tailLo (rHi4 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_11 :
    max 0 ((((table4CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 11 0 = cellLoZ4 11 := rfl
  have hCH : table4CellHi.getD 11 0 = cellHiZ4 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 11) (rAHi := rHi4 11)
    (rBLo := rLo4 (11 + 1)) (rBHi := rHi4 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 11) - tailHi (rLo4 (11 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 11 0).1 (table4RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (11 + 1))
          ≤ (((tailHiFix (table4RLo.getD (11 + 1) 0).1
              (table4RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 11) : ℚ) : ℝ) - ((tailHi (rLo4 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 11) - tailLo (rHi4 (11 + 1))
        ≤ (((cellHiZ4 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 11)
          ≤ (((tailHiFix (table4RLo.getD 11 0).1
              (table4RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (11 + 1) 0).1
            (table4RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 11) : ℚ) : ℝ) - ((tailLo (rHi4 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_12 :
    max 0 ((((table4CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 12 0 = cellLoZ4 12 := rfl
  have hCH : table4CellHi.getD 12 0 = cellHiZ4 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 12) (rAHi := rHi4 12)
    (rBLo := rLo4 (12 + 1)) (rBHi := rHi4 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 12) - tailHi (rLo4 (12 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 12 0).1 (table4RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (12 + 1))
          ≤ (((tailHiFix (table4RLo.getD (12 + 1) 0).1
              (table4RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 12) : ℚ) : ℝ) - ((tailHi (rLo4 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 12) - tailLo (rHi4 (12 + 1))
        ≤ (((cellHiZ4 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 12)
          ≤ (((tailHiFix (table4RLo.getD 12 0).1
              (table4RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (12 + 1) 0).1
            (table4RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 12) : ℚ) : ℝ) - ((tailLo (rHi4 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_13 :
    max 0 ((((table4CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 13 0 = cellLoZ4 13 := rfl
  have hCH : table4CellHi.getD 13 0 = cellHiZ4 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 13) (rAHi := rHi4 13)
    (rBLo := rLo4 (13 + 1)) (rBHi := rHi4 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 13) - tailHi (rLo4 (13 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 13 0).1 (table4RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (13 + 1))
          ≤ (((tailHiFix (table4RLo.getD (13 + 1) 0).1
              (table4RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 13) : ℚ) : ℝ) - ((tailHi (rLo4 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 13) - tailLo (rHi4 (13 + 1))
        ≤ (((cellHiZ4 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 13)
          ≤ (((tailHiFix (table4RLo.getD 13 0).1
              (table4RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (13 + 1) 0).1
            (table4RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 13) : ℚ) : ℝ) - ((tailLo (rHi4 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_14 :
    max 0 ((((table4CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 14 0 = cellLoZ4 14 := rfl
  have hCH : table4CellHi.getD 14 0 = cellHiZ4 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 14) (rAHi := rHi4 14)
    (rBLo := rLo4 (14 + 1)) (rBHi := rHi4 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 14) - tailHi (rLo4 (14 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 14 0).1 (table4RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (14 + 1))
          ≤ (((tailHiFix (table4RLo.getD (14 + 1) 0).1
              (table4RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 14) : ℚ) : ℝ) - ((tailHi (rLo4 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 14) - tailLo (rHi4 (14 + 1))
        ≤ (((cellHiZ4 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 14)
          ≤ (((tailHiFix (table4RLo.getD 14 0).1
              (table4RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (14 + 1) 0).1
            (table4RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 14) : ℚ) : ℝ) - ((tailLo (rHi4 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_15 :
    max 0 ((((table4CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 15 0 = cellLoZ4 15 := rfl
  have hCH : table4CellHi.getD 15 0 = cellHiZ4 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 15) (rAHi := rHi4 15)
    (rBLo := rLo4 (15 + 1)) (rBHi := rHi4 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 15) - tailHi (rLo4 (15 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 15 0).1 (table4RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (15 + 1))
          ≤ (((tailHiFix (table4RLo.getD (15 + 1) 0).1
              (table4RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 15) : ℚ) : ℝ) - ((tailHi (rLo4 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 15) - tailLo (rHi4 (15 + 1))
        ≤ (((cellHiZ4 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 15)
          ≤ (((tailHiFix (table4RLo.getD 15 0).1
              (table4RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (15 + 1) 0).1
            (table4RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 15) : ℚ) : ℝ) - ((tailLo (rHi4 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_16 :
    max 0 ((((table4CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 16 0 = cellLoZ4 16 := rfl
  have hCH : table4CellHi.getD 16 0 = cellHiZ4 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 16) (rAHi := rHi4 16)
    (rBLo := rLo4 (16 + 1)) (rBHi := rHi4 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 16) - tailHi (rLo4 (16 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 16 0).1 (table4RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (16 + 1))
          ≤ (((tailHiFix (table4RLo.getD (16 + 1) 0).1
              (table4RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 16) : ℚ) : ℝ) - ((tailHi (rLo4 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 16) - tailLo (rHi4 (16 + 1))
        ≤ (((cellHiZ4 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 16)
          ≤ (((tailHiFix (table4RLo.getD 16 0).1
              (table4RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (16 + 1) 0).1
            (table4RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 16) : ℚ) : ℝ) - ((tailLo (rHi4 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_17 :
    max 0 ((((table4CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 17 0 = cellLoZ4 17 := rfl
  have hCH : table4CellHi.getD 17 0 = cellHiZ4 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 17) (rAHi := rHi4 17)
    (rBLo := rLo4 (17 + 1)) (rBHi := rHi4 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 17) - tailHi (rLo4 (17 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 17 0).1 (table4RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (17 + 1))
          ≤ (((tailHiFix (table4RLo.getD (17 + 1) 0).1
              (table4RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 17) : ℚ) : ℝ) - ((tailHi (rLo4 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 17) - tailLo (rHi4 (17 + 1))
        ≤ (((cellHiZ4 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 17)
          ≤ (((tailHiFix (table4RLo.getD 17 0).1
              (table4RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (17 + 1) 0).1
            (table4RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 17) : ℚ) : ℝ) - ((tailLo (rHi4 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_18 :
    max 0 ((((table4CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 18 0 = cellLoZ4 18 := rfl
  have hCH : table4CellHi.getD 18 0 = cellHiZ4 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 18) (rAHi := rHi4 18)
    (rBLo := rLo4 (18 + 1)) (rBHi := rHi4 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 18) - tailHi (rLo4 (18 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 18 0).1 (table4RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (18 + 1))
          ≤ (((tailHiFix (table4RLo.getD (18 + 1) 0).1
              (table4RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 18) : ℚ) : ℝ) - ((tailHi (rLo4 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 18) - tailLo (rHi4 (18 + 1))
        ≤ (((cellHiZ4 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 18)
          ≤ (((tailHiFix (table4RLo.getD 18 0).1
              (table4RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (18 + 1) 0).1
            (table4RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 18) : ℚ) : ℝ) - ((tailLo (rHi4 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_19 :
    max 0 ((((table4CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 19 0 = cellLoZ4 19 := rfl
  have hCH : table4CellHi.getD 19 0 = cellHiZ4 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 19) (rAHi := rHi4 19)
    (rBLo := rLo4 (19 + 1)) (rBHi := rHi4 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 19) - tailHi (rLo4 (19 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 19 0).1 (table4RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (19 + 1))
          ≤ (((tailHiFix (table4RLo.getD (19 + 1) 0).1
              (table4RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 19) : ℚ) : ℝ) - ((tailHi (rLo4 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 19) - tailLo (rHi4 (19 + 1))
        ≤ (((cellHiZ4 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 19)
          ≤ (((tailHiFix (table4RLo.getD 19 0).1
              (table4RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (19 + 1) 0).1
            (table4RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 19) : ℚ) : ℝ) - ((tailLo (rHi4 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_20 :
    max 0 ((((table4CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 20 0 = cellLoZ4 20 := rfl
  have hCH : table4CellHi.getD 20 0 = cellHiZ4 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 20) (rAHi := rHi4 20)
    (rBLo := rLo4 (20 + 1)) (rBHi := rHi4 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 20) - tailHi (rLo4 (20 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 20 0).1 (table4RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (20 + 1))
          ≤ (((tailHiFix (table4RLo.getD (20 + 1) 0).1
              (table4RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 20) : ℚ) : ℝ) - ((tailHi (rLo4 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 20) - tailLo (rHi4 (20 + 1))
        ≤ (((cellHiZ4 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 20)
          ≤ (((tailHiFix (table4RLo.getD 20 0).1
              (table4RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (20 + 1) 0).1
            (table4RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 20) : ℚ) : ℝ) - ((tailLo (rHi4 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_21 :
    max 0 ((((table4CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 21 0 = cellLoZ4 21 := rfl
  have hCH : table4CellHi.getD 21 0 = cellHiZ4 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 21) (rAHi := rHi4 21)
    (rBLo := rLo4 (21 + 1)) (rBHi := rHi4 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 21) - tailHi (rLo4 (21 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 21 0).1 (table4RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (21 + 1))
          ≤ (((tailHiFix (table4RLo.getD (21 + 1) 0).1
              (table4RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 21) : ℚ) : ℝ) - ((tailHi (rLo4 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 21) - tailLo (rHi4 (21 + 1))
        ≤ (((cellHiZ4 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 21)
          ≤ (((tailHiFix (table4RLo.getD 21 0).1
              (table4RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (21 + 1) 0).1
            (table4RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 21) : ℚ) : ℝ) - ((tailLo (rHi4 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_22 :
    max 0 ((((table4CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 22 0 = cellLoZ4 22 := rfl
  have hCH : table4CellHi.getD 22 0 = cellHiZ4 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 22) (rAHi := rHi4 22)
    (rBLo := rLo4 (22 + 1)) (rBHi := rHi4 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 22) - tailHi (rLo4 (22 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 22 0).1 (table4RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (22 + 1))
          ≤ (((tailHiFix (table4RLo.getD (22 + 1) 0).1
              (table4RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 22) : ℚ) : ℝ) - ((tailHi (rLo4 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 22) - tailLo (rHi4 (22 + 1))
        ≤ (((cellHiZ4 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 22)
          ≤ (((tailHiFix (table4RLo.getD 22 0).1
              (table4RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (22 + 1) 0).1
            (table4RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 22) : ℚ) : ℝ) - ((tailLo (rHi4 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_23 :
    max 0 ((((table4CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 23 0 = cellLoZ4 23 := rfl
  have hCH : table4CellHi.getD 23 0 = cellHiZ4 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 23) (rAHi := rHi4 23)
    (rBLo := rLo4 (23 + 1)) (rBHi := rHi4 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 23) - tailHi (rLo4 (23 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 23 0).1 (table4RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (23 + 1))
          ≤ (((tailHiFix (table4RLo.getD (23 + 1) 0).1
              (table4RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 23) : ℚ) : ℝ) - ((tailHi (rLo4 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 23) - tailLo (rHi4 (23 + 1))
        ≤ (((cellHiZ4 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 23)
          ≤ (((tailHiFix (table4RLo.getD 23 0).1
              (table4RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (23 + 1) 0).1
            (table4RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 23) : ℚ) : ℝ) - ((tailLo (rHi4 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_24 :
    max 0 ((((table4CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 24 0 = cellLoZ4 24 := rfl
  have hCH : table4CellHi.getD 24 0 = cellHiZ4 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 24) (rAHi := rHi4 24)
    (rBLo := rLo4 (24 + 1)) (rBHi := rHi4 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 24) - tailHi (rLo4 (24 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 24 0).1 (table4RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (24 + 1))
          ≤ (((tailHiFix (table4RLo.getD (24 + 1) 0).1
              (table4RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 24) : ℚ) : ℝ) - ((tailHi (rLo4 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 24) - tailLo (rHi4 (24 + 1))
        ≤ (((cellHiZ4 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 24)
          ≤ (((tailHiFix (table4RLo.getD 24 0).1
              (table4RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (24 + 1) 0).1
            (table4RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 24) : ℚ) : ℝ) - ((tailLo (rHi4 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_25 :
    max 0 ((((table4CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 25 0 = cellLoZ4 25 := rfl
  have hCH : table4CellHi.getD 25 0 = cellHiZ4 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 25) (rAHi := rHi4 25)
    (rBLo := rLo4 (25 + 1)) (rBHi := rHi4 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 25) - tailHi (rLo4 (25 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 25 0).1 (table4RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (25 + 1))
          ≤ (((tailHiFix (table4RLo.getD (25 + 1) 0).1
              (table4RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 25) : ℚ) : ℝ) - ((tailHi (rLo4 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 25) - tailLo (rHi4 (25 + 1))
        ≤ (((cellHiZ4 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 25)
          ≤ (((tailHiFix (table4RLo.getD 25 0).1
              (table4RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (25 + 1) 0).1
            (table4RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 25) : ℚ) : ℝ) - ((tailLo (rHi4 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_26 :
    max 0 ((((table4CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 26 0 = cellLoZ4 26 := rfl
  have hCH : table4CellHi.getD 26 0 = cellHiZ4 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 26) (rAHi := rHi4 26)
    (rBLo := rLo4 (26 + 1)) (rBHi := rHi4 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 26) - tailHi (rLo4 (26 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 26 0).1 (table4RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (26 + 1))
          ≤ (((tailHiFix (table4RLo.getD (26 + 1) 0).1
              (table4RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 26) : ℚ) : ℝ) - ((tailHi (rLo4 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 26) - tailLo (rHi4 (26 + 1))
        ≤ (((cellHiZ4 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 26)
          ≤ (((tailHiFix (table4RLo.getD 26 0).1
              (table4RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (26 + 1) 0).1
            (table4RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 26) : ℚ) : ℝ) - ((tailLo (rHi4 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_27 :
    max 0 ((((table4CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 27 0 = cellLoZ4 27 := rfl
  have hCH : table4CellHi.getD 27 0 = cellHiZ4 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 27) (rAHi := rHi4 27)
    (rBLo := rLo4 (27 + 1)) (rBHi := rHi4 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 27) - tailHi (rLo4 (27 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 27 0).1 (table4RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (27 + 1))
          ≤ (((tailHiFix (table4RLo.getD (27 + 1) 0).1
              (table4RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 27) : ℚ) : ℝ) - ((tailHi (rLo4 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 27) - tailLo (rHi4 (27 + 1))
        ≤ (((cellHiZ4 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 27)
          ≤ (((tailHiFix (table4RLo.getD 27 0).1
              (table4RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (27 + 1) 0).1
            (table4RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 27) : ℚ) : ℝ) - ((tailLo (rHi4 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_28 :
    max 0 ((((table4CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 28 0 = cellLoZ4 28 := rfl
  have hCH : table4CellHi.getD 28 0 = cellHiZ4 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 28) (rAHi := rHi4 28)
    (rBLo := rLo4 (28 + 1)) (rBHi := rHi4 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 28) - tailHi (rLo4 (28 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 28 0).1 (table4RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (28 + 1))
          ≤ (((tailHiFix (table4RLo.getD (28 + 1) 0).1
              (table4RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 28) : ℚ) : ℝ) - ((tailHi (rLo4 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 28) - tailLo (rHi4 (28 + 1))
        ≤ (((cellHiZ4 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 28)
          ≤ (((tailHiFix (table4RLo.getD 28 0).1
              (table4RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (28 + 1) 0).1
            (table4RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 28) : ℚ) : ℝ) - ((tailLo (rHi4 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_29 :
    max 0 ((((table4CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 29 0 = cellLoZ4 29 := rfl
  have hCH : table4CellHi.getD 29 0 = cellHiZ4 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 29) (rAHi := rHi4 29)
    (rBLo := rLo4 (29 + 1)) (rBHi := rHi4 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 29) - tailHi (rLo4 (29 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 29 0).1 (table4RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (29 + 1))
          ≤ (((tailHiFix (table4RLo.getD (29 + 1) 0).1
              (table4RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 29) : ℚ) : ℝ) - ((tailHi (rLo4 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 29) - tailLo (rHi4 (29 + 1))
        ≤ (((cellHiZ4 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 29)
          ≤ (((tailHiFix (table4RLo.getD 29 0).1
              (table4RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (29 + 1) 0).1
            (table4RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 29) : ℚ) : ℝ) - ((tailLo (rHi4 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_30 :
    max 0 ((((table4CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 30 0 = cellLoZ4 30 := rfl
  have hCH : table4CellHi.getD 30 0 = cellHiZ4 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 30) (rAHi := rHi4 30)
    (rBLo := rLo4 (30 + 1)) (rBHi := rHi4 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 30) - tailHi (rLo4 (30 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 30 0).1 (table4RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (30 + 1))
          ≤ (((tailHiFix (table4RLo.getD (30 + 1) 0).1
              (table4RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 30) : ℚ) : ℝ) - ((tailHi (rLo4 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 30) - tailLo (rHi4 (30 + 1))
        ≤ (((cellHiZ4 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 30)
          ≤ (((tailHiFix (table4RLo.getD 30 0).1
              (table4RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (30 + 1) 0).1
            (table4RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 30) : ℚ) : ℝ) - ((tailLo (rHi4 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_31 :
    max 0 ((((table4CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 31 0 = cellLoZ4 31 := rfl
  have hCH : table4CellHi.getD 31 0 = cellHiZ4 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 31) (rAHi := rHi4 31)
    (rBLo := rLo4 (31 + 1)) (rBHi := rHi4 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 31) - tailHi (rLo4 (31 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 31 0).1 (table4RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (31 + 1))
          ≤ (((tailHiFix (table4RLo.getD (31 + 1) 0).1
              (table4RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 31) : ℚ) : ℝ) - ((tailHi (rLo4 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 31) - tailLo (rHi4 (31 + 1))
        ≤ (((cellHiZ4 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 31)
          ≤ (((tailHiFix (table4RLo.getD 31 0).1
              (table4RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (31 + 1) 0).1
            (table4RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 31) : ℚ) : ℝ) - ((tailLo (rHi4 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_32 :
    max 0 ((((table4CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 32 0 = cellLoZ4 32 := rfl
  have hCH : table4CellHi.getD 32 0 = cellHiZ4 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 32) (rAHi := rHi4 32)
    (rBLo := rLo4 (32 + 1)) (rBHi := rHi4 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 32) - tailHi (rLo4 (32 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 32 0).1 (table4RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (32 + 1))
          ≤ (((tailHiFix (table4RLo.getD (32 + 1) 0).1
              (table4RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 32) : ℚ) : ℝ) - ((tailHi (rLo4 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 32) - tailLo (rHi4 (32 + 1))
        ≤ (((cellHiZ4 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 32)
          ≤ (((tailHiFix (table4RLo.getD 32 0).1
              (table4RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (32 + 1) 0).1
            (table4RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 32) : ℚ) : ℝ) - ((tailLo (rHi4 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_33 :
    max 0 ((((table4CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 33 0 = cellLoZ4 33 := rfl
  have hCH : table4CellHi.getD 33 0 = cellHiZ4 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 33) (rAHi := rHi4 33)
    (rBLo := rLo4 (33 + 1)) (rBHi := rHi4 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 33) - tailHi (rLo4 (33 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 33 0).1 (table4RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (33 + 1))
          ≤ (((tailHiFix (table4RLo.getD (33 + 1) 0).1
              (table4RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 33) : ℚ) : ℝ) - ((tailHi (rLo4 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 33) - tailLo (rHi4 (33 + 1))
        ≤ (((cellHiZ4 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 33)
          ≤ (((tailHiFix (table4RLo.getD 33 0).1
              (table4RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (33 + 1) 0).1
            (table4RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 33) : ℚ) : ℝ) - ((tailLo (rHi4 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_34 :
    max 0 ((((table4CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 34 0 = cellLoZ4 34 := rfl
  have hCH : table4CellHi.getD 34 0 = cellHiZ4 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 34) (rAHi := rHi4 34)
    (rBLo := rLo4 (34 + 1)) (rBHi := rHi4 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 34) - tailHi (rLo4 (34 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 34 0).1 (table4RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (34 + 1))
          ≤ (((tailHiFix (table4RLo.getD (34 + 1) 0).1
              (table4RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 34) : ℚ) : ℝ) - ((tailHi (rLo4 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 34) - tailLo (rHi4 (34 + 1))
        ≤ (((cellHiZ4 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 34)
          ≤ (((tailHiFix (table4RLo.getD 34 0).1
              (table4RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (34 + 1) 0).1
            (table4RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 34) : ℚ) : ℝ) - ((tailLo (rHi4 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_35 :
    max 0 ((((table4CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 35 0 = cellLoZ4 35 := rfl
  have hCH : table4CellHi.getD 35 0 = cellHiZ4 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 35) (rAHi := rHi4 35)
    (rBLo := rLo4 (35 + 1)) (rBHi := rHi4 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 35) - tailHi (rLo4 (35 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 35 0).1 (table4RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (35 + 1))
          ≤ (((tailHiFix (table4RLo.getD (35 + 1) 0).1
              (table4RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 35) : ℚ) : ℝ) - ((tailHi (rLo4 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 35) - tailLo (rHi4 (35 + 1))
        ≤ (((cellHiZ4 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 35)
          ≤ (((tailHiFix (table4RLo.getD 35 0).1
              (table4RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (35 + 1) 0).1
            (table4RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 35) : ℚ) : ℝ) - ((tailLo (rHi4 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_36 :
    max 0 ((((table4CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 36 0 = cellLoZ4 36 := rfl
  have hCH : table4CellHi.getD 36 0 = cellHiZ4 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 36) (rAHi := rHi4 36)
    (rBLo := rLo4 (36 + 1)) (rBHi := rHi4 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 36) - tailHi (rLo4 (36 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 36 0).1 (table4RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (36 + 1))
          ≤ (((tailHiFix (table4RLo.getD (36 + 1) 0).1
              (table4RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 36) : ℚ) : ℝ) - ((tailHi (rLo4 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 36) - tailLo (rHi4 (36 + 1))
        ≤ (((cellHiZ4 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 36)
          ≤ (((tailHiFix (table4RLo.getD 36 0).1
              (table4RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (36 + 1) 0).1
            (table4RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 36) : ℚ) : ℝ) - ((tailLo (rHi4 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_37 :
    max 0 ((((table4CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 37 0 = cellLoZ4 37 := rfl
  have hCH : table4CellHi.getD 37 0 = cellHiZ4 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 37) (rAHi := rHi4 37)
    (rBLo := rLo4 (37 + 1)) (rBHi := rHi4 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 37) - tailHi (rLo4 (37 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 37 0).1 (table4RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (37 + 1))
          ≤ (((tailHiFix (table4RLo.getD (37 + 1) 0).1
              (table4RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 37) : ℚ) : ℝ) - ((tailHi (rLo4 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 37) - tailLo (rHi4 (37 + 1))
        ≤ (((cellHiZ4 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 37)
          ≤ (((tailHiFix (table4RLo.getD 37 0).1
              (table4RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (37 + 1) 0).1
            (table4RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 37) : ℚ) : ℝ) - ((tailLo (rHi4 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_38 :
    max 0 ((((table4CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 38 0 = cellLoZ4 38 := rfl
  have hCH : table4CellHi.getD 38 0 = cellHiZ4 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 38) (rAHi := rHi4 38)
    (rBLo := rLo4 (38 + 1)) (rBHi := rHi4 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 38) - tailHi (rLo4 (38 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 38 0).1 (table4RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (38 + 1))
          ≤ (((tailHiFix (table4RLo.getD (38 + 1) 0).1
              (table4RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 38) : ℚ) : ℝ) - ((tailHi (rLo4 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 38) - tailLo (rHi4 (38 + 1))
        ≤ (((cellHiZ4 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 38)
          ≤ (((tailHiFix (table4RLo.getD 38 0).1
              (table4RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (38 + 1) 0).1
            (table4RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 38) : ℚ) : ℝ) - ((tailLo (rHi4 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_39 :
    max 0 ((((table4CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 39 0 = cellLoZ4 39 := rfl
  have hCH : table4CellHi.getD 39 0 = cellHiZ4 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 39) (rAHi := rHi4 39)
    (rBLo := rLo4 (39 + 1)) (rBHi := rHi4 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 39) - tailHi (rLo4 (39 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 39 0).1 (table4RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (39 + 1))
          ≤ (((tailHiFix (table4RLo.getD (39 + 1) 0).1
              (table4RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 39) : ℚ) : ℝ) - ((tailHi (rLo4 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 39) - tailLo (rHi4 (39 + 1))
        ≤ (((cellHiZ4 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 39)
          ≤ (((tailHiFix (table4RLo.getD 39 0).1
              (table4RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (39 + 1) 0).1
            (table4RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 39) : ℚ) : ℝ) - ((tailLo (rHi4 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_40 :
    max 0 ((((table4CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 40 0 = cellLoZ4 40 := rfl
  have hCH : table4CellHi.getD 40 0 = cellHiZ4 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 40) (rAHi := rHi4 40)
    (rBLo := rLo4 (40 + 1)) (rBHi := rHi4 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 40) - tailHi (rLo4 (40 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 40 0).1 (table4RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (40 + 1))
          ≤ (((tailHiFix (table4RLo.getD (40 + 1) 0).1
              (table4RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 40) : ℚ) : ℝ) - ((tailHi (rLo4 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 40) - tailLo (rHi4 (40 + 1))
        ≤ (((cellHiZ4 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 40)
          ≤ (((tailHiFix (table4RLo.getD 40 0).1
              (table4RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (40 + 1) 0).1
            (table4RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 40) : ℚ) : ℝ) - ((tailLo (rHi4 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_41 :
    max 0 ((((table4CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 41 0 = cellLoZ4 41 := rfl
  have hCH : table4CellHi.getD 41 0 = cellHiZ4 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 41) (rAHi := rHi4 41)
    (rBLo := rLo4 (41 + 1)) (rBHi := rHi4 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 41) - tailHi (rLo4 (41 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 41 0).1 (table4RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (41 + 1))
          ≤ (((tailHiFix (table4RLo.getD (41 + 1) 0).1
              (table4RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 41) : ℚ) : ℝ) - ((tailHi (rLo4 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 41) - tailLo (rHi4 (41 + 1))
        ≤ (((cellHiZ4 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 41)
          ≤ (((tailHiFix (table4RLo.getD 41 0).1
              (table4RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (41 + 1) 0).1
            (table4RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 41) : ℚ) : ℝ) - ((tailLo (rHi4 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_42 :
    max 0 ((((table4CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 42 0 = cellLoZ4 42 := rfl
  have hCH : table4CellHi.getD 42 0 = cellHiZ4 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 42) (rAHi := rHi4 42)
    (rBLo := rLo4 (42 + 1)) (rBHi := rHi4 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 42) - tailHi (rLo4 (42 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 42 0).1 (table4RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (42 + 1))
          ≤ (((tailHiFix (table4RLo.getD (42 + 1) 0).1
              (table4RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 42) : ℚ) : ℝ) - ((tailHi (rLo4 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 42) - tailLo (rHi4 (42 + 1))
        ≤ (((cellHiZ4 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 42)
          ≤ (((tailHiFix (table4RLo.getD 42 0).1
              (table4RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (42 + 1) 0).1
            (table4RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 42) : ℚ) : ℝ) - ((tailLo (rHi4 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_43 :
    max 0 ((((table4CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 43 0 = cellLoZ4 43 := rfl
  have hCH : table4CellHi.getD 43 0 = cellHiZ4 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 43) (rAHi := rHi4 43)
    (rBLo := rLo4 (43 + 1)) (rBHi := rHi4 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 43) - tailHi (rLo4 (43 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 43 0).1 (table4RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (43 + 1))
          ≤ (((tailHiFix (table4RLo.getD (43 + 1) 0).1
              (table4RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 43) : ℚ) : ℝ) - ((tailHi (rLo4 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 43) - tailLo (rHi4 (43 + 1))
        ≤ (((cellHiZ4 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 43)
          ≤ (((tailHiFix (table4RLo.getD 43 0).1
              (table4RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (43 + 1) 0).1
            (table4RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 43) : ℚ) : ℝ) - ((tailLo (rHi4 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_44 :
    max 0 ((((table4CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 44 0 = cellLoZ4 44 := rfl
  have hCH : table4CellHi.getD 44 0 = cellHiZ4 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 44) (rAHi := rHi4 44)
    (rBLo := rLo4 (44 + 1)) (rBHi := rHi4 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 44) - tailHi (rLo4 (44 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 44 0).1 (table4RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (44 + 1))
          ≤ (((tailHiFix (table4RLo.getD (44 + 1) 0).1
              (table4RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 44) : ℚ) : ℝ) - ((tailHi (rLo4 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 44) - tailLo (rHi4 (44 + 1))
        ≤ (((cellHiZ4 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 44)
          ≤ (((tailHiFix (table4RLo.getD 44 0).1
              (table4RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (44 + 1) 0).1
            (table4RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 44) : ℚ) : ℝ) - ((tailLo (rHi4 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_45 :
    max 0 ((((table4CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 45 0 = cellLoZ4 45 := rfl
  have hCH : table4CellHi.getD 45 0 = cellHiZ4 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 45) (rAHi := rHi4 45)
    (rBLo := rLo4 (45 + 1)) (rBHi := rHi4 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 45) - tailHi (rLo4 (45 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 45 0).1 (table4RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (45 + 1))
          ≤ (((tailHiFix (table4RLo.getD (45 + 1) 0).1
              (table4RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 45) : ℚ) : ℝ) - ((tailHi (rLo4 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 45) - tailLo (rHi4 (45 + 1))
        ≤ (((cellHiZ4 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 45)
          ≤ (((tailHiFix (table4RLo.getD 45 0).1
              (table4RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (45 + 1) 0).1
            (table4RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 45) : ℚ) : ℝ) - ((tailLo (rHi4 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_46 :
    max 0 ((((table4CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 46 0 = cellLoZ4 46 := rfl
  have hCH : table4CellHi.getD 46 0 = cellHiZ4 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 46) (rAHi := rHi4 46)
    (rBLo := rLo4 (46 + 1)) (rBHi := rHi4 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 46) - tailHi (rLo4 (46 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 46 0).1 (table4RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (46 + 1))
          ≤ (((tailHiFix (table4RLo.getD (46 + 1) 0).1
              (table4RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 46) : ℚ) : ℝ) - ((tailHi (rLo4 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 46) - tailLo (rHi4 (46 + 1))
        ≤ (((cellHiZ4 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 46)
          ≤ (((tailHiFix (table4RLo.getD 46 0).1
              (table4RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (46 + 1) 0).1
            (table4RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 46) : ℚ) : ℝ) - ((tailLo (rHi4 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_47 :
    max 0 ((((table4CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 47 0 = cellLoZ4 47 := rfl
  have hCH : table4CellHi.getD 47 0 = cellHiZ4 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 47) (rAHi := rHi4 47)
    (rBLo := rLo4 (47 + 1)) (rBHi := rHi4 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 47) - tailHi (rLo4 (47 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 47 0).1 (table4RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (47 + 1))
          ≤ (((tailHiFix (table4RLo.getD (47 + 1) 0).1
              (table4RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 47) : ℚ) : ℝ) - ((tailHi (rLo4 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 47) - tailLo (rHi4 (47 + 1))
        ≤ (((cellHiZ4 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 47)
          ≤ (((tailHiFix (table4RLo.getD 47 0).1
              (table4RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (47 + 1) 0).1
            (table4RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 47) : ℚ) : ℝ) - ((tailLo (rHi4 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_48 :
    max 0 ((((table4CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 48 0 = cellLoZ4 48 := rfl
  have hCH : table4CellHi.getD 48 0 = cellHiZ4 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 48) (rAHi := rHi4 48)
    (rBLo := rLo4 (48 + 1)) (rBHi := rHi4 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 48) - tailHi (rLo4 (48 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 48 0).1 (table4RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (48 + 1))
          ≤ (((tailHiFix (table4RLo.getD (48 + 1) 0).1
              (table4RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 48) : ℚ) : ℝ) - ((tailHi (rLo4 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 48) - tailLo (rHi4 (48 + 1))
        ≤ (((cellHiZ4 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 48)
          ≤ (((tailHiFix (table4RLo.getD 48 0).1
              (table4RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (48 + 1) 0).1
            (table4RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 48) : ℚ) : ℝ) - ((tailLo (rHi4 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_49 :
    max 0 ((((table4CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 49 0 = cellLoZ4 49 := rfl
  have hCH : table4CellHi.getD 49 0 = cellHiZ4 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 49) (rAHi := rHi4 49)
    (rBLo := rLo4 (49 + 1)) (rBHi := rHi4 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 49) - tailHi (rLo4 (49 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 49 0).1 (table4RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (49 + 1))
          ≤ (((tailHiFix (table4RLo.getD (49 + 1) 0).1
              (table4RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 49) : ℚ) : ℝ) - ((tailHi (rLo4 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 49) - tailLo (rHi4 (49 + 1))
        ≤ (((cellHiZ4 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 49)
          ≤ (((tailHiFix (table4RLo.getD 49 0).1
              (table4RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (49 + 1) 0).1
            (table4RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 49) : ℚ) : ℝ) - ((tailLo (rHi4 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_50 :
    max 0 ((((table4CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 50 0 = cellLoZ4 50 := rfl
  have hCH : table4CellHi.getD 50 0 = cellHiZ4 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 50) (rAHi := rHi4 50)
    (rBLo := rLo4 (50 + 1)) (rBHi := rHi4 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 50) - tailHi (rLo4 (50 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 50 0).1 (table4RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (50 + 1))
          ≤ (((tailHiFix (table4RLo.getD (50 + 1) 0).1
              (table4RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 50) : ℚ) : ℝ) - ((tailHi (rLo4 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 50) - tailLo (rHi4 (50 + 1))
        ≤ (((cellHiZ4 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 50)
          ≤ (((tailHiFix (table4RLo.getD 50 0).1
              (table4RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (50 + 1) 0).1
            (table4RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 50) : ℚ) : ℝ) - ((tailLo (rHi4 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_51 :
    max 0 ((((table4CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 51 0 = cellLoZ4 51 := rfl
  have hCH : table4CellHi.getD 51 0 = cellHiZ4 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 51) (rAHi := rHi4 51)
    (rBLo := rLo4 (51 + 1)) (rBHi := rHi4 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 51) - tailHi (rLo4 (51 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 51 0).1 (table4RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (51 + 1))
          ≤ (((tailHiFix (table4RLo.getD (51 + 1) 0).1
              (table4RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 51) : ℚ) : ℝ) - ((tailHi (rLo4 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 51) - tailLo (rHi4 (51 + 1))
        ≤ (((cellHiZ4 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 51)
          ≤ (((tailHiFix (table4RLo.getD 51 0).1
              (table4RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (51 + 1) 0).1
            (table4RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 51) : ℚ) : ℝ) - ((tailLo (rHi4 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_52 :
    max 0 ((((table4CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 52 0 = cellLoZ4 52 := rfl
  have hCH : table4CellHi.getD 52 0 = cellHiZ4 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 52) (rAHi := rHi4 52)
    (rBLo := rLo4 (52 + 1)) (rBHi := rHi4 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 52) - tailHi (rLo4 (52 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 52 0).1 (table4RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (52 + 1))
          ≤ (((tailHiFix (table4RLo.getD (52 + 1) 0).1
              (table4RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 52) : ℚ) : ℝ) - ((tailHi (rLo4 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 52) - tailLo (rHi4 (52 + 1))
        ≤ (((cellHiZ4 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 52)
          ≤ (((tailHiFix (table4RLo.getD 52 0).1
              (table4RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (52 + 1) 0).1
            (table4RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 52) : ℚ) : ℝ) - ((tailLo (rHi4 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_53 :
    max 0 ((((table4CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 53 0 = cellLoZ4 53 := rfl
  have hCH : table4CellHi.getD 53 0 = cellHiZ4 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 53) (rAHi := rHi4 53)
    (rBLo := rLo4 (53 + 1)) (rBHi := rHi4 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 53) - tailHi (rLo4 (53 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 53 0).1 (table4RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (53 + 1))
          ≤ (((tailHiFix (table4RLo.getD (53 + 1) 0).1
              (table4RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 53) : ℚ) : ℝ) - ((tailHi (rLo4 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 53) - tailLo (rHi4 (53 + 1))
        ≤ (((cellHiZ4 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 53)
          ≤ (((tailHiFix (table4RLo.getD 53 0).1
              (table4RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (53 + 1) 0).1
            (table4RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 53) : ℚ) : ℝ) - ((tailLo (rHi4 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_54 :
    max 0 ((((table4CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 54 0 = cellLoZ4 54 := rfl
  have hCH : table4CellHi.getD 54 0 = cellHiZ4 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 54) (rAHi := rHi4 54)
    (rBLo := rLo4 (54 + 1)) (rBHi := rHi4 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 54) - tailHi (rLo4 (54 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 54 0).1 (table4RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (54 + 1))
          ≤ (((tailHiFix (table4RLo.getD (54 + 1) 0).1
              (table4RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 54) : ℚ) : ℝ) - ((tailHi (rLo4 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 54) - tailLo (rHi4 (54 + 1))
        ≤ (((cellHiZ4 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 54)
          ≤ (((tailHiFix (table4RLo.getD 54 0).1
              (table4RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (54 + 1) 0).1
            (table4RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 54) : ℚ) : ℝ) - ((tailLo (rHi4 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_55 :
    max 0 ((((table4CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 55 0 = cellLoZ4 55 := rfl
  have hCH : table4CellHi.getD 55 0 = cellHiZ4 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 55) (rAHi := rHi4 55)
    (rBLo := rLo4 (55 + 1)) (rBHi := rHi4 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 55) - tailHi (rLo4 (55 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 55 0).1 (table4RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (55 + 1))
          ≤ (((tailHiFix (table4RLo.getD (55 + 1) 0).1
              (table4RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 55) : ℚ) : ℝ) - ((tailHi (rLo4 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 55) - tailLo (rHi4 (55 + 1))
        ≤ (((cellHiZ4 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 55)
          ≤ (((tailHiFix (table4RLo.getD 55 0).1
              (table4RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (55 + 1) 0).1
            (table4RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 55) : ℚ) : ℝ) - ((tailLo (rHi4 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_56 :
    max 0 ((((table4CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 56 0 = cellLoZ4 56 := rfl
  have hCH : table4CellHi.getD 56 0 = cellHiZ4 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 56) (rAHi := rHi4 56)
    (rBLo := rLo4 (56 + 1)) (rBHi := rHi4 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 56) - tailHi (rLo4 (56 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 56 0).1 (table4RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (56 + 1))
          ≤ (((tailHiFix (table4RLo.getD (56 + 1) 0).1
              (table4RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 56) : ℚ) : ℝ) - ((tailHi (rLo4 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 56) - tailLo (rHi4 (56 + 1))
        ≤ (((cellHiZ4 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 56)
          ≤ (((tailHiFix (table4RLo.getD 56 0).1
              (table4RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (56 + 1) 0).1
            (table4RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 56) : ℚ) : ℝ) - ((tailLo (rHi4 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_57 :
    max 0 ((((table4CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 57 0 = cellLoZ4 57 := rfl
  have hCH : table4CellHi.getD 57 0 = cellHiZ4 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 57) (rAHi := rHi4 57)
    (rBLo := rLo4 (57 + 1)) (rBHi := rHi4 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 57) - tailHi (rLo4 (57 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 57 0).1 (table4RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (57 + 1))
          ≤ (((tailHiFix (table4RLo.getD (57 + 1) 0).1
              (table4RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 57) : ℚ) : ℝ) - ((tailHi (rLo4 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 57) - tailLo (rHi4 (57 + 1))
        ≤ (((cellHiZ4 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 57)
          ≤ (((tailHiFix (table4RLo.getD 57 0).1
              (table4RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (57 + 1) 0).1
            (table4RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 57) : ℚ) : ℝ) - ((tailLo (rHi4 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_58 :
    max 0 ((((table4CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 58 0 = cellLoZ4 58 := rfl
  have hCH : table4CellHi.getD 58 0 = cellHiZ4 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 58) (rAHi := rHi4 58)
    (rBLo := rLo4 (58 + 1)) (rBHi := rHi4 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 58) - tailHi (rLo4 (58 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 58 0).1 (table4RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (58 + 1))
          ≤ (((tailHiFix (table4RLo.getD (58 + 1) 0).1
              (table4RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 58) : ℚ) : ℝ) - ((tailHi (rLo4 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 58) - tailLo (rHi4 (58 + 1))
        ≤ (((cellHiZ4 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 58)
          ≤ (((tailHiFix (table4RLo.getD 58 0).1
              (table4RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (58 + 1) 0).1
            (table4RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 58) : ℚ) : ℝ) - ((tailLo (rHi4 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_59 :
    max 0 ((((table4CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 59 0 = cellLoZ4 59 := rfl
  have hCH : table4CellHi.getD 59 0 = cellHiZ4 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 59) (rAHi := rHi4 59)
    (rBLo := rLo4 (59 + 1)) (rBHi := rHi4 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 59) - tailHi (rLo4 (59 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 59 0).1 (table4RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (59 + 1))
          ≤ (((tailHiFix (table4RLo.getD (59 + 1) 0).1
              (table4RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 59) : ℚ) : ℝ) - ((tailHi (rLo4 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 59) - tailLo (rHi4 (59 + 1))
        ≤ (((cellHiZ4 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 59)
          ≤ (((tailHiFix (table4RLo.getD 59 0).1
              (table4RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (59 + 1) 0).1
            (table4RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 59) : ℚ) : ℝ) - ((tailLo (rHi4 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_60 :
    max 0 ((((table4CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 60 0 = cellLoZ4 60 := rfl
  have hCH : table4CellHi.getD 60 0 = cellHiZ4 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 60) (rAHi := rHi4 60)
    (rBLo := rLo4 (60 + 1)) (rBHi := rHi4 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 60) - tailHi (rLo4 (60 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 60 0).1 (table4RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (60 + 1))
          ≤ (((tailHiFix (table4RLo.getD (60 + 1) 0).1
              (table4RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 60) : ℚ) : ℝ) - ((tailHi (rLo4 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 60) - tailLo (rHi4 (60 + 1))
        ≤ (((cellHiZ4 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 60)
          ≤ (((tailHiFix (table4RLo.getD 60 0).1
              (table4RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (60 + 1) 0).1
            (table4RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 60) : ℚ) : ℝ) - ((tailLo (rHi4 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_61 :
    max 0 ((((table4CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 61 0 = cellLoZ4 61 := rfl
  have hCH : table4CellHi.getD 61 0 = cellHiZ4 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 61) (rAHi := rHi4 61)
    (rBLo := rLo4 (61 + 1)) (rBHi := rHi4 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 61) - tailHi (rLo4 (61 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 61 0).1 (table4RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (61 + 1))
          ≤ (((tailHiFix (table4RLo.getD (61 + 1) 0).1
              (table4RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 61) : ℚ) : ℝ) - ((tailHi (rLo4 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 61) - tailLo (rHi4 (61 + 1))
        ≤ (((cellHiZ4 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 61)
          ≤ (((tailHiFix (table4RLo.getD 61 0).1
              (table4RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (61 + 1) 0).1
            (table4RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 61) : ℚ) : ℝ) - ((tailLo (rHi4 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_62 :
    max 0 ((((table4CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 62 0 = cellLoZ4 62 := rfl
  have hCH : table4CellHi.getD 62 0 = cellHiZ4 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 62) (rAHi := rHi4 62)
    (rBLo := rLo4 (62 + 1)) (rBHi := rHi4 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 62) - tailHi (rLo4 (62 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 62 0).1 (table4RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (62 + 1))
          ≤ (((tailHiFix (table4RLo.getD (62 + 1) 0).1
              (table4RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 62) : ℚ) : ℝ) - ((tailHi (rLo4 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 62) - tailLo (rHi4 (62 + 1))
        ≤ (((cellHiZ4 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 62)
          ≤ (((tailHiFix (table4RLo.getD 62 0).1
              (table4RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (62 + 1) 0).1
            (table4RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 62) : ℚ) : ℝ) - ((tailLo (rHi4 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 4, cell `k`**: the mass of `{z | θ4 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table4CellLo[k]` / `table4CellHi[k]`. -/
theorem d2_cdf_cell4_63 :
    max 0 ((((table4CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta4 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table4CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table4CellLo.getD 63 0 = cellLoZ4 63 := rfl
  have hCH : table4CellHi.getD 63 0 = cellHiZ4 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
        (by norm_num) (by norm_num) d2_theta4_pos]
  have hALo : ((rLo4 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  have hBLo : ((rLo4 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (37/563 : ℝ)) (by norm_num) d2_theta4_pos
      d2_theta4_le ?_ ?_
    · norm_num [rLo4, table4RLo, List.getD]
    · unfold rLo4
      norm_num [table4RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)
      ≤ ((rHi4 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta4) (w := (245/3728 : ℝ)) (by norm_num) (by norm_num)
      d2_theta4_ge ?_ ?_
    · norm_num [rHi4, table4RHi, List.getD]
    · unfold rHi4
      norm_num [table4RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta4)
    (by norm_num) (by norm_num) d2_theta4_pos
    (rALo := rLo4 63) (rAHi := rHi4 63)
    (rBLo := rLo4 (63 + 1)) (rBHi := rHi4 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo4, table4RLo, List.getD])
    (by norm_num [rLo4, table4RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ4 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi4 63) - tailHi (rLo4 (63 + 1)) := by
      have h1 : (((tailLoFix (table4RHi.getD 63 0).1 (table4RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi4 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo4 (63 + 1))
          ≤ (((tailHiFix (table4RLo.getD (63 + 1) 0).1
              (table4RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ4 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi4 63) : ℚ) : ℝ) - ((tailHi (rLo4 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta4)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta4_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo4 63) - tailLo (rHi4 (63 + 1))
        ≤ (((cellHiZ4 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo4 63)
          ≤ (((tailHiFix (table4RLo.getD 63 0).1
              (table4RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table4RHi.getD (63 + 1) 0).1
            (table4RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi4 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ4]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo4 63) : ℚ) : ℝ) - ((tailLo (rHi4 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ4 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table4_cellHi_sum_eq :
    table4CellHi.sum = 10000063435715494445478871331229003665542 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table4_cellLo_sum_eq :
    table4CellLo.sum = 9999936564284505554521124668770996334457 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table4_cellLo_clamped_sum_eq :
    (table4CellLo.map (fun x => max 0 x)).sum = 9999936564284505647748338946917531366553 := by decide

end SteinGate
