/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-11 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  Companion of `GaussianTailCell` (term 0): the
generic identity `gaussTailAbs_cell` and the packaged rational bounds are
imported, and the 64 cell masses of term 11 are bracketed by `D2CDFTable11`.

## Roadmap

- ✔ `d2_theta11_ge`, `d2_theta11_le`, `d2_theta11_pos` — the eigenvalue bracket.
- ✔ `d2_cdf_cell11_0 … d2_cdf_cell11_63` — the 64 cell bounds.
- ✔ `table11_cellHi_sum_eq`, `table11_cellLo_sum_eq`,
  `table11_cellLo_clamped_sum_eq` — the exact aggregate sums.
-/

import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFTable11

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The eigenvalue bracket for term 11 -/

/-- `1016/841 ≤ d2_theta11`. -/
theorem d2_theta11_ge : (1016/841 : ℝ) ≤ d2_theta11 := by
  have hb := d2_eigenvalues₀_bracket (11 : Fin 12)
  change (d2_bracketLo (11 : Fin 12) : ℝ) ≤ d2_theta11 ∧
    d2_theta11 ≤ (d2_bracketHi (11 : Fin 12) : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta11 ≤ 209/173`. -/
theorem d2_theta11_le : d2_theta11 ≤ (209/173 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (11 : Fin 12)
  change (d2_bracketLo (11 : Fin 12) : ℝ) ≤ d2_theta11 ∧
    d2_theta11 ≤ (d2_bracketHi (11 : Fin 12) : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta11 > 0`. -/
theorem d2_theta11_pos : 0 < d2_theta11 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1016/841) d2_theta11_ge

/-! ## §2 The table entries as rationals -/

/-- `rLo11 k = p/q` for the lower boundary bracket `(p, q) = table11RLo[k]`. -/
def rLo11 (k : ℕ) : ℚ :=
  ((table11RLo.getD k 0).1 : ℚ) / ((table11RLo.getD k 0).2 : ℚ)

/-- `rHi11 k = p/q` for the upper boundary bracket `(p, q) = table11RHi[k]`. -/
def rHi11 (k : ℕ) : ℚ :=
  ((table11RHi.getD k 0).1 : ℚ) / ((table11RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ11 (k : ℕ) : ℤ :=
  (tailLoFix (table11RHi.getD k 0).1 (table11RHi.getD k 0).2).lo
    - (tailHiFix (table11RLo.getD (k+1) 0).1 (table11RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ11 (k : ℕ) : ℤ :=
  (tailHiFix (table11RLo.getD k 0).1 (table11RLo.getD k 0).2).hi
    - (tailLoFix (table11RHi.getD (k+1) 0).1 (table11RHi.getD (k+1) 0).2).lo

/-! ## §3 The 64 cell bounds -/


/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_0 :
    max 0 ((((table11CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 0 0 = cellLoZ11 0 := rfl
  have hCH : table11CellHi.getD 0 0 = cellHiZ11 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 0) (rAHi := rHi11 0)
    (rBLo := rLo11 (0 + 1)) (rBHi := rHi11 (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 0) - tailHi (rLo11 (0 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 0 0).1 (table11RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (0 + 1))
          ≤ (((tailHiFix (table11RLo.getD (0 + 1) 0).1
              (table11RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 0) : ℚ) : ℝ) - ((tailHi (rLo11 (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 0) - tailLo (rHi11 (0 + 1))
        ≤ (((cellHiZ11 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 0)
          ≤ (((tailHiFix (table11RLo.getD 0 0).1
              (table11RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (0 + 1) 0).1
            (table11RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 0) : ℚ) : ℝ) - ((tailLo (rHi11 (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_1 :
    max 0 ((((table11CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 1 0 = cellLoZ11 1 := rfl
  have hCH : table11CellHi.getD 1 0 = cellHiZ11 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 1) (rAHi := rHi11 1)
    (rBLo := rLo11 (1 + 1)) (rBHi := rHi11 (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 1) - tailHi (rLo11 (1 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 1 0).1 (table11RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (1 + 1))
          ≤ (((tailHiFix (table11RLo.getD (1 + 1) 0).1
              (table11RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 1) : ℚ) : ℝ) - ((tailHi (rLo11 (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 1) - tailLo (rHi11 (1 + 1))
        ≤ (((cellHiZ11 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 1)
          ≤ (((tailHiFix (table11RLo.getD 1 0).1
              (table11RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (1 + 1) 0).1
            (table11RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 1) : ℚ) : ℝ) - ((tailLo (rHi11 (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_2 :
    max 0 ((((table11CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 2 0 = cellLoZ11 2 := rfl
  have hCH : table11CellHi.getD 2 0 = cellHiZ11 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 2) (rAHi := rHi11 2)
    (rBLo := rLo11 (2 + 1)) (rBHi := rHi11 (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 2) - tailHi (rLo11 (2 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 2 0).1 (table11RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (2 + 1))
          ≤ (((tailHiFix (table11RLo.getD (2 + 1) 0).1
              (table11RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 2) : ℚ) : ℝ) - ((tailHi (rLo11 (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 2) - tailLo (rHi11 (2 + 1))
        ≤ (((cellHiZ11 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 2)
          ≤ (((tailHiFix (table11RLo.getD 2 0).1
              (table11RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (2 + 1) 0).1
            (table11RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 2) : ℚ) : ℝ) - ((tailLo (rHi11 (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_3 :
    max 0 ((((table11CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 3 0 = cellLoZ11 3 := rfl
  have hCH : table11CellHi.getD 3 0 = cellHiZ11 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 3) (rAHi := rHi11 3)
    (rBLo := rLo11 (3 + 1)) (rBHi := rHi11 (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 3) - tailHi (rLo11 (3 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 3 0).1 (table11RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (3 + 1))
          ≤ (((tailHiFix (table11RLo.getD (3 + 1) 0).1
              (table11RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 3) : ℚ) : ℝ) - ((tailHi (rLo11 (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 3) - tailLo (rHi11 (3 + 1))
        ≤ (((cellHiZ11 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 3)
          ≤ (((tailHiFix (table11RLo.getD 3 0).1
              (table11RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (3 + 1) 0).1
            (table11RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 3) : ℚ) : ℝ) - ((tailLo (rHi11 (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_4 :
    max 0 ((((table11CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 4 0 = cellLoZ11 4 := rfl
  have hCH : table11CellHi.getD 4 0 = cellHiZ11 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 4) (rAHi := rHi11 4)
    (rBLo := rLo11 (4 + 1)) (rBHi := rHi11 (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 4) - tailHi (rLo11 (4 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 4 0).1 (table11RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (4 + 1))
          ≤ (((tailHiFix (table11RLo.getD (4 + 1) 0).1
              (table11RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 4) : ℚ) : ℝ) - ((tailHi (rLo11 (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 4) - tailLo (rHi11 (4 + 1))
        ≤ (((cellHiZ11 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 4)
          ≤ (((tailHiFix (table11RLo.getD 4 0).1
              (table11RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (4 + 1) 0).1
            (table11RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 4) : ℚ) : ℝ) - ((tailLo (rHi11 (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_5 :
    max 0 ((((table11CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 5 0 = cellLoZ11 5 := rfl
  have hCH : table11CellHi.getD 5 0 = cellHiZ11 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 5) (rAHi := rHi11 5)
    (rBLo := rLo11 (5 + 1)) (rBHi := rHi11 (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 5) - tailHi (rLo11 (5 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 5 0).1 (table11RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (5 + 1))
          ≤ (((tailHiFix (table11RLo.getD (5 + 1) 0).1
              (table11RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 5) : ℚ) : ℝ) - ((tailHi (rLo11 (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 5) - tailLo (rHi11 (5 + 1))
        ≤ (((cellHiZ11 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 5)
          ≤ (((tailHiFix (table11RLo.getD 5 0).1
              (table11RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (5 + 1) 0).1
            (table11RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 5) : ℚ) : ℝ) - ((tailLo (rHi11 (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_6 :
    max 0 ((((table11CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 6 0 = cellLoZ11 6 := rfl
  have hCH : table11CellHi.getD 6 0 = cellHiZ11 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 6) (rAHi := rHi11 6)
    (rBLo := rLo11 (6 + 1)) (rBHi := rHi11 (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 6) - tailHi (rLo11 (6 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 6 0).1 (table11RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (6 + 1))
          ≤ (((tailHiFix (table11RLo.getD (6 + 1) 0).1
              (table11RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 6) : ℚ) : ℝ) - ((tailHi (rLo11 (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 6) - tailLo (rHi11 (6 + 1))
        ≤ (((cellHiZ11 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 6)
          ≤ (((tailHiFix (table11RLo.getD 6 0).1
              (table11RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (6 + 1) 0).1
            (table11RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 6) : ℚ) : ℝ) - ((tailLo (rHi11 (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_7 :
    max 0 ((((table11CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 7 0 = cellLoZ11 7 := rfl
  have hCH : table11CellHi.getD 7 0 = cellHiZ11 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 7) (rAHi := rHi11 7)
    (rBLo := rLo11 (7 + 1)) (rBHi := rHi11 (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 7) - tailHi (rLo11 (7 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 7 0).1 (table11RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (7 + 1))
          ≤ (((tailHiFix (table11RLo.getD (7 + 1) 0).1
              (table11RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 7) : ℚ) : ℝ) - ((tailHi (rLo11 (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 7) - tailLo (rHi11 (7 + 1))
        ≤ (((cellHiZ11 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 7)
          ≤ (((tailHiFix (table11RLo.getD 7 0).1
              (table11RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (7 + 1) 0).1
            (table11RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 7) : ℚ) : ℝ) - ((tailLo (rHi11 (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_8 :
    max 0 ((((table11CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 8 0 = cellLoZ11 8 := rfl
  have hCH : table11CellHi.getD 8 0 = cellHiZ11 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 8) (rAHi := rHi11 8)
    (rBLo := rLo11 (8 + 1)) (rBHi := rHi11 (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 8) - tailHi (rLo11 (8 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 8 0).1 (table11RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (8 + 1))
          ≤ (((tailHiFix (table11RLo.getD (8 + 1) 0).1
              (table11RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 8) : ℚ) : ℝ) - ((tailHi (rLo11 (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 8) - tailLo (rHi11 (8 + 1))
        ≤ (((cellHiZ11 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 8)
          ≤ (((tailHiFix (table11RLo.getD 8 0).1
              (table11RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (8 + 1) 0).1
            (table11RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 8) : ℚ) : ℝ) - ((tailLo (rHi11 (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_9 :
    max 0 ((((table11CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 9 0 = cellLoZ11 9 := rfl
  have hCH : table11CellHi.getD 9 0 = cellHiZ11 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 9) (rAHi := rHi11 9)
    (rBLo := rLo11 (9 + 1)) (rBHi := rHi11 (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 9) - tailHi (rLo11 (9 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 9 0).1 (table11RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (9 + 1))
          ≤ (((tailHiFix (table11RLo.getD (9 + 1) 0).1
              (table11RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 9) : ℚ) : ℝ) - ((tailHi (rLo11 (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 9) - tailLo (rHi11 (9 + 1))
        ≤ (((cellHiZ11 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 9)
          ≤ (((tailHiFix (table11RLo.getD 9 0).1
              (table11RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (9 + 1) 0).1
            (table11RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 9) : ℚ) : ℝ) - ((tailLo (rHi11 (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_10 :
    max 0 ((((table11CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 10 0 = cellLoZ11 10 := rfl
  have hCH : table11CellHi.getD 10 0 = cellHiZ11 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 10) (rAHi := rHi11 10)
    (rBLo := rLo11 (10 + 1)) (rBHi := rHi11 (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 10) - tailHi (rLo11 (10 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 10 0).1 (table11RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (10 + 1))
          ≤ (((tailHiFix (table11RLo.getD (10 + 1) 0).1
              (table11RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 10) : ℚ) : ℝ) - ((tailHi (rLo11 (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 10) - tailLo (rHi11 (10 + 1))
        ≤ (((cellHiZ11 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 10)
          ≤ (((tailHiFix (table11RLo.getD 10 0).1
              (table11RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (10 + 1) 0).1
            (table11RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 10) : ℚ) : ℝ) - ((tailLo (rHi11 (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_11 :
    max 0 ((((table11CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 11 0 = cellLoZ11 11 := rfl
  have hCH : table11CellHi.getD 11 0 = cellHiZ11 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 11) (rAHi := rHi11 11)
    (rBLo := rLo11 (11 + 1)) (rBHi := rHi11 (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 11) - tailHi (rLo11 (11 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 11 0).1 (table11RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (11 + 1))
          ≤ (((tailHiFix (table11RLo.getD (11 + 1) 0).1
              (table11RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 11) : ℚ) : ℝ) - ((tailHi (rLo11 (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 11) - tailLo (rHi11 (11 + 1))
        ≤ (((cellHiZ11 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 11)
          ≤ (((tailHiFix (table11RLo.getD 11 0).1
              (table11RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (11 + 1) 0).1
            (table11RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 11) : ℚ) : ℝ) - ((tailLo (rHi11 (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_12 :
    max 0 ((((table11CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 12 0 = cellLoZ11 12 := rfl
  have hCH : table11CellHi.getD 12 0 = cellHiZ11 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 12) (rAHi := rHi11 12)
    (rBLo := rLo11 (12 + 1)) (rBHi := rHi11 (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 12) - tailHi (rLo11 (12 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 12 0).1 (table11RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (12 + 1))
          ≤ (((tailHiFix (table11RLo.getD (12 + 1) 0).1
              (table11RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 12) : ℚ) : ℝ) - ((tailHi (rLo11 (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 12) - tailLo (rHi11 (12 + 1))
        ≤ (((cellHiZ11 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 12)
          ≤ (((tailHiFix (table11RLo.getD 12 0).1
              (table11RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (12 + 1) 0).1
            (table11RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 12) : ℚ) : ℝ) - ((tailLo (rHi11 (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_13 :
    max 0 ((((table11CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 13 0 = cellLoZ11 13 := rfl
  have hCH : table11CellHi.getD 13 0 = cellHiZ11 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 13) (rAHi := rHi11 13)
    (rBLo := rLo11 (13 + 1)) (rBHi := rHi11 (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 13) - tailHi (rLo11 (13 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 13 0).1 (table11RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (13 + 1))
          ≤ (((tailHiFix (table11RLo.getD (13 + 1) 0).1
              (table11RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 13) : ℚ) : ℝ) - ((tailHi (rLo11 (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 13) - tailLo (rHi11 (13 + 1))
        ≤ (((cellHiZ11 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 13)
          ≤ (((tailHiFix (table11RLo.getD 13 0).1
              (table11RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (13 + 1) 0).1
            (table11RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 13) : ℚ) : ℝ) - ((tailLo (rHi11 (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_14 :
    max 0 ((((table11CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 14 0 = cellLoZ11 14 := rfl
  have hCH : table11CellHi.getD 14 0 = cellHiZ11 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 14) (rAHi := rHi11 14)
    (rBLo := rLo11 (14 + 1)) (rBHi := rHi11 (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 14) - tailHi (rLo11 (14 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 14 0).1 (table11RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (14 + 1))
          ≤ (((tailHiFix (table11RLo.getD (14 + 1) 0).1
              (table11RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 14) : ℚ) : ℝ) - ((tailHi (rLo11 (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 14) - tailLo (rHi11 (14 + 1))
        ≤ (((cellHiZ11 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 14)
          ≤ (((tailHiFix (table11RLo.getD 14 0).1
              (table11RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (14 + 1) 0).1
            (table11RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 14) : ℚ) : ℝ) - ((tailLo (rHi11 (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_15 :
    max 0 ((((table11CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 15 0 = cellLoZ11 15 := rfl
  have hCH : table11CellHi.getD 15 0 = cellHiZ11 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 15) (rAHi := rHi11 15)
    (rBLo := rLo11 (15 + 1)) (rBHi := rHi11 (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 15) - tailHi (rLo11 (15 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 15 0).1 (table11RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (15 + 1))
          ≤ (((tailHiFix (table11RLo.getD (15 + 1) 0).1
              (table11RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 15) : ℚ) : ℝ) - ((tailHi (rLo11 (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 15) - tailLo (rHi11 (15 + 1))
        ≤ (((cellHiZ11 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 15)
          ≤ (((tailHiFix (table11RLo.getD 15 0).1
              (table11RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (15 + 1) 0).1
            (table11RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 15) : ℚ) : ℝ) - ((tailLo (rHi11 (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_16 :
    max 0 ((((table11CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 16 0 = cellLoZ11 16 := rfl
  have hCH : table11CellHi.getD 16 0 = cellHiZ11 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 16) (rAHi := rHi11 16)
    (rBLo := rLo11 (16 + 1)) (rBHi := rHi11 (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 16) - tailHi (rLo11 (16 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 16 0).1 (table11RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (16 + 1))
          ≤ (((tailHiFix (table11RLo.getD (16 + 1) 0).1
              (table11RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 16) : ℚ) : ℝ) - ((tailHi (rLo11 (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 16) - tailLo (rHi11 (16 + 1))
        ≤ (((cellHiZ11 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 16)
          ≤ (((tailHiFix (table11RLo.getD 16 0).1
              (table11RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (16 + 1) 0).1
            (table11RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 16) : ℚ) : ℝ) - ((tailLo (rHi11 (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_17 :
    max 0 ((((table11CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 17 0 = cellLoZ11 17 := rfl
  have hCH : table11CellHi.getD 17 0 = cellHiZ11 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 17) (rAHi := rHi11 17)
    (rBLo := rLo11 (17 + 1)) (rBHi := rHi11 (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 17) - tailHi (rLo11 (17 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 17 0).1 (table11RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (17 + 1))
          ≤ (((tailHiFix (table11RLo.getD (17 + 1) 0).1
              (table11RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 17) : ℚ) : ℝ) - ((tailHi (rLo11 (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 17) - tailLo (rHi11 (17 + 1))
        ≤ (((cellHiZ11 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 17)
          ≤ (((tailHiFix (table11RLo.getD 17 0).1
              (table11RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (17 + 1) 0).1
            (table11RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 17) : ℚ) : ℝ) - ((tailLo (rHi11 (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_18 :
    max 0 ((((table11CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 18 0 = cellLoZ11 18 := rfl
  have hCH : table11CellHi.getD 18 0 = cellHiZ11 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 18) (rAHi := rHi11 18)
    (rBLo := rLo11 (18 + 1)) (rBHi := rHi11 (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 18) - tailHi (rLo11 (18 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 18 0).1 (table11RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (18 + 1))
          ≤ (((tailHiFix (table11RLo.getD (18 + 1) 0).1
              (table11RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 18) : ℚ) : ℝ) - ((tailHi (rLo11 (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 18) - tailLo (rHi11 (18 + 1))
        ≤ (((cellHiZ11 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 18)
          ≤ (((tailHiFix (table11RLo.getD 18 0).1
              (table11RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (18 + 1) 0).1
            (table11RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 18) : ℚ) : ℝ) - ((tailLo (rHi11 (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_19 :
    max 0 ((((table11CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 19 0 = cellLoZ11 19 := rfl
  have hCH : table11CellHi.getD 19 0 = cellHiZ11 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 19) (rAHi := rHi11 19)
    (rBLo := rLo11 (19 + 1)) (rBHi := rHi11 (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 19) - tailHi (rLo11 (19 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 19 0).1 (table11RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (19 + 1))
          ≤ (((tailHiFix (table11RLo.getD (19 + 1) 0).1
              (table11RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 19) : ℚ) : ℝ) - ((tailHi (rLo11 (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 19) - tailLo (rHi11 (19 + 1))
        ≤ (((cellHiZ11 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 19)
          ≤ (((tailHiFix (table11RLo.getD 19 0).1
              (table11RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (19 + 1) 0).1
            (table11RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 19) : ℚ) : ℝ) - ((tailLo (rHi11 (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_20 :
    max 0 ((((table11CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 20 0 = cellLoZ11 20 := rfl
  have hCH : table11CellHi.getD 20 0 = cellHiZ11 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 20) (rAHi := rHi11 20)
    (rBLo := rLo11 (20 + 1)) (rBHi := rHi11 (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 20) - tailHi (rLo11 (20 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 20 0).1 (table11RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (20 + 1))
          ≤ (((tailHiFix (table11RLo.getD (20 + 1) 0).1
              (table11RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 20) : ℚ) : ℝ) - ((tailHi (rLo11 (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 20) - tailLo (rHi11 (20 + 1))
        ≤ (((cellHiZ11 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 20)
          ≤ (((tailHiFix (table11RLo.getD 20 0).1
              (table11RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (20 + 1) 0).1
            (table11RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 20) : ℚ) : ℝ) - ((tailLo (rHi11 (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_21 :
    max 0 ((((table11CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 21 0 = cellLoZ11 21 := rfl
  have hCH : table11CellHi.getD 21 0 = cellHiZ11 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 21) (rAHi := rHi11 21)
    (rBLo := rLo11 (21 + 1)) (rBHi := rHi11 (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 21) - tailHi (rLo11 (21 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 21 0).1 (table11RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (21 + 1))
          ≤ (((tailHiFix (table11RLo.getD (21 + 1) 0).1
              (table11RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 21) : ℚ) : ℝ) - ((tailHi (rLo11 (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 21) - tailLo (rHi11 (21 + 1))
        ≤ (((cellHiZ11 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 21)
          ≤ (((tailHiFix (table11RLo.getD 21 0).1
              (table11RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (21 + 1) 0).1
            (table11RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 21) : ℚ) : ℝ) - ((tailLo (rHi11 (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_22 :
    max 0 ((((table11CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 22 0 = cellLoZ11 22 := rfl
  have hCH : table11CellHi.getD 22 0 = cellHiZ11 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 22) (rAHi := rHi11 22)
    (rBLo := rLo11 (22 + 1)) (rBHi := rHi11 (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 22) - tailHi (rLo11 (22 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 22 0).1 (table11RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (22 + 1))
          ≤ (((tailHiFix (table11RLo.getD (22 + 1) 0).1
              (table11RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 22) : ℚ) : ℝ) - ((tailHi (rLo11 (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 22) - tailLo (rHi11 (22 + 1))
        ≤ (((cellHiZ11 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 22)
          ≤ (((tailHiFix (table11RLo.getD 22 0).1
              (table11RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (22 + 1) 0).1
            (table11RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 22) : ℚ) : ℝ) - ((tailLo (rHi11 (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_23 :
    max 0 ((((table11CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 23 0 = cellLoZ11 23 := rfl
  have hCH : table11CellHi.getD 23 0 = cellHiZ11 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 23) (rAHi := rHi11 23)
    (rBLo := rLo11 (23 + 1)) (rBHi := rHi11 (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 23) - tailHi (rLo11 (23 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 23 0).1 (table11RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (23 + 1))
          ≤ (((tailHiFix (table11RLo.getD (23 + 1) 0).1
              (table11RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 23) : ℚ) : ℝ) - ((tailHi (rLo11 (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 23) - tailLo (rHi11 (23 + 1))
        ≤ (((cellHiZ11 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 23)
          ≤ (((tailHiFix (table11RLo.getD 23 0).1
              (table11RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (23 + 1) 0).1
            (table11RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 23) : ℚ) : ℝ) - ((tailLo (rHi11 (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_24 :
    max 0 ((((table11CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 24 0 = cellLoZ11 24 := rfl
  have hCH : table11CellHi.getD 24 0 = cellHiZ11 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 24) (rAHi := rHi11 24)
    (rBLo := rLo11 (24 + 1)) (rBHi := rHi11 (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 24) - tailHi (rLo11 (24 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 24 0).1 (table11RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (24 + 1))
          ≤ (((tailHiFix (table11RLo.getD (24 + 1) 0).1
              (table11RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 24) : ℚ) : ℝ) - ((tailHi (rLo11 (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 24) - tailLo (rHi11 (24 + 1))
        ≤ (((cellHiZ11 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 24)
          ≤ (((tailHiFix (table11RLo.getD 24 0).1
              (table11RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (24 + 1) 0).1
            (table11RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 24) : ℚ) : ℝ) - ((tailLo (rHi11 (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_25 :
    max 0 ((((table11CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 25 0 = cellLoZ11 25 := rfl
  have hCH : table11CellHi.getD 25 0 = cellHiZ11 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 25) (rAHi := rHi11 25)
    (rBLo := rLo11 (25 + 1)) (rBHi := rHi11 (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 25) - tailHi (rLo11 (25 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 25 0).1 (table11RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (25 + 1))
          ≤ (((tailHiFix (table11RLo.getD (25 + 1) 0).1
              (table11RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 25) : ℚ) : ℝ) - ((tailHi (rLo11 (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 25) - tailLo (rHi11 (25 + 1))
        ≤ (((cellHiZ11 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 25)
          ≤ (((tailHiFix (table11RLo.getD 25 0).1
              (table11RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (25 + 1) 0).1
            (table11RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 25) : ℚ) : ℝ) - ((tailLo (rHi11 (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_26 :
    max 0 ((((table11CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 26 0 = cellLoZ11 26 := rfl
  have hCH : table11CellHi.getD 26 0 = cellHiZ11 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 26) (rAHi := rHi11 26)
    (rBLo := rLo11 (26 + 1)) (rBHi := rHi11 (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 26) - tailHi (rLo11 (26 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 26 0).1 (table11RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (26 + 1))
          ≤ (((tailHiFix (table11RLo.getD (26 + 1) 0).1
              (table11RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 26) : ℚ) : ℝ) - ((tailHi (rLo11 (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 26) - tailLo (rHi11 (26 + 1))
        ≤ (((cellHiZ11 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 26)
          ≤ (((tailHiFix (table11RLo.getD 26 0).1
              (table11RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (26 + 1) 0).1
            (table11RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 26) : ℚ) : ℝ) - ((tailLo (rHi11 (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_27 :
    max 0 ((((table11CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 27 0 = cellLoZ11 27 := rfl
  have hCH : table11CellHi.getD 27 0 = cellHiZ11 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 27) (rAHi := rHi11 27)
    (rBLo := rLo11 (27 + 1)) (rBHi := rHi11 (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 27) - tailHi (rLo11 (27 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 27 0).1 (table11RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (27 + 1))
          ≤ (((tailHiFix (table11RLo.getD (27 + 1) 0).1
              (table11RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 27) : ℚ) : ℝ) - ((tailHi (rLo11 (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 27) - tailLo (rHi11 (27 + 1))
        ≤ (((cellHiZ11 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 27)
          ≤ (((tailHiFix (table11RLo.getD 27 0).1
              (table11RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (27 + 1) 0).1
            (table11RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 27) : ℚ) : ℝ) - ((tailLo (rHi11 (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_28 :
    max 0 ((((table11CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 28 0 = cellLoZ11 28 := rfl
  have hCH : table11CellHi.getD 28 0 = cellHiZ11 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 28) (rAHi := rHi11 28)
    (rBLo := rLo11 (28 + 1)) (rBHi := rHi11 (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 28) - tailHi (rLo11 (28 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 28 0).1 (table11RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (28 + 1))
          ≤ (((tailHiFix (table11RLo.getD (28 + 1) 0).1
              (table11RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 28) : ℚ) : ℝ) - ((tailHi (rLo11 (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 28) - tailLo (rHi11 (28 + 1))
        ≤ (((cellHiZ11 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 28)
          ≤ (((tailHiFix (table11RLo.getD 28 0).1
              (table11RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (28 + 1) 0).1
            (table11RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 28) : ℚ) : ℝ) - ((tailLo (rHi11 (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_29 :
    max 0 ((((table11CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 29 0 = cellLoZ11 29 := rfl
  have hCH : table11CellHi.getD 29 0 = cellHiZ11 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 29) (rAHi := rHi11 29)
    (rBLo := rLo11 (29 + 1)) (rBHi := rHi11 (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 29) - tailHi (rLo11 (29 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 29 0).1 (table11RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (29 + 1))
          ≤ (((tailHiFix (table11RLo.getD (29 + 1) 0).1
              (table11RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 29) : ℚ) : ℝ) - ((tailHi (rLo11 (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 29) - tailLo (rHi11 (29 + 1))
        ≤ (((cellHiZ11 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 29)
          ≤ (((tailHiFix (table11RLo.getD 29 0).1
              (table11RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (29 + 1) 0).1
            (table11RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 29) : ℚ) : ℝ) - ((tailLo (rHi11 (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_30 :
    max 0 ((((table11CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 30 0 = cellLoZ11 30 := rfl
  have hCH : table11CellHi.getD 30 0 = cellHiZ11 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 30) (rAHi := rHi11 30)
    (rBLo := rLo11 (30 + 1)) (rBHi := rHi11 (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 30) - tailHi (rLo11 (30 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 30 0).1 (table11RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (30 + 1))
          ≤ (((tailHiFix (table11RLo.getD (30 + 1) 0).1
              (table11RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 30) : ℚ) : ℝ) - ((tailHi (rLo11 (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 30) - tailLo (rHi11 (30 + 1))
        ≤ (((cellHiZ11 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 30)
          ≤ (((tailHiFix (table11RLo.getD 30 0).1
              (table11RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (30 + 1) 0).1
            (table11RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 30) : ℚ) : ℝ) - ((tailLo (rHi11 (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_31 :
    max 0 ((((table11CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 31 0 = cellLoZ11 31 := rfl
  have hCH : table11CellHi.getD 31 0 = cellHiZ11 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 31) (rAHi := rHi11 31)
    (rBLo := rLo11 (31 + 1)) (rBHi := rHi11 (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 31) - tailHi (rLo11 (31 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 31 0).1 (table11RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (31 + 1))
          ≤ (((tailHiFix (table11RLo.getD (31 + 1) 0).1
              (table11RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 31) : ℚ) : ℝ) - ((tailHi (rLo11 (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 31) - tailLo (rHi11 (31 + 1))
        ≤ (((cellHiZ11 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 31)
          ≤ (((tailHiFix (table11RLo.getD 31 0).1
              (table11RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (31 + 1) 0).1
            (table11RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 31) : ℚ) : ℝ) - ((tailLo (rHi11 (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_32 :
    max 0 ((((table11CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 32 0 = cellLoZ11 32 := rfl
  have hCH : table11CellHi.getD 32 0 = cellHiZ11 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 32) (rAHi := rHi11 32)
    (rBLo := rLo11 (32 + 1)) (rBHi := rHi11 (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 32) - tailHi (rLo11 (32 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 32 0).1 (table11RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (32 + 1))
          ≤ (((tailHiFix (table11RLo.getD (32 + 1) 0).1
              (table11RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 32) : ℚ) : ℝ) - ((tailHi (rLo11 (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 32) - tailLo (rHi11 (32 + 1))
        ≤ (((cellHiZ11 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 32)
          ≤ (((tailHiFix (table11RLo.getD 32 0).1
              (table11RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (32 + 1) 0).1
            (table11RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 32) : ℚ) : ℝ) - ((tailLo (rHi11 (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_33 :
    max 0 ((((table11CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 33 0 = cellLoZ11 33 := rfl
  have hCH : table11CellHi.getD 33 0 = cellHiZ11 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 33) (rAHi := rHi11 33)
    (rBLo := rLo11 (33 + 1)) (rBHi := rHi11 (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 33) - tailHi (rLo11 (33 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 33 0).1 (table11RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (33 + 1))
          ≤ (((tailHiFix (table11RLo.getD (33 + 1) 0).1
              (table11RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 33) : ℚ) : ℝ) - ((tailHi (rLo11 (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 33) - tailLo (rHi11 (33 + 1))
        ≤ (((cellHiZ11 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 33)
          ≤ (((tailHiFix (table11RLo.getD 33 0).1
              (table11RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (33 + 1) 0).1
            (table11RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 33) : ℚ) : ℝ) - ((tailLo (rHi11 (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_34 :
    max 0 ((((table11CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 34 0 = cellLoZ11 34 := rfl
  have hCH : table11CellHi.getD 34 0 = cellHiZ11 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 34) (rAHi := rHi11 34)
    (rBLo := rLo11 (34 + 1)) (rBHi := rHi11 (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 34) - tailHi (rLo11 (34 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 34 0).1 (table11RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (34 + 1))
          ≤ (((tailHiFix (table11RLo.getD (34 + 1) 0).1
              (table11RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 34) : ℚ) : ℝ) - ((tailHi (rLo11 (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 34) - tailLo (rHi11 (34 + 1))
        ≤ (((cellHiZ11 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 34)
          ≤ (((tailHiFix (table11RLo.getD 34 0).1
              (table11RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (34 + 1) 0).1
            (table11RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 34) : ℚ) : ℝ) - ((tailLo (rHi11 (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_35 :
    max 0 ((((table11CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 35 0 = cellLoZ11 35 := rfl
  have hCH : table11CellHi.getD 35 0 = cellHiZ11 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 35) (rAHi := rHi11 35)
    (rBLo := rLo11 (35 + 1)) (rBHi := rHi11 (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 35) - tailHi (rLo11 (35 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 35 0).1 (table11RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (35 + 1))
          ≤ (((tailHiFix (table11RLo.getD (35 + 1) 0).1
              (table11RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 35) : ℚ) : ℝ) - ((tailHi (rLo11 (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 35) - tailLo (rHi11 (35 + 1))
        ≤ (((cellHiZ11 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 35)
          ≤ (((tailHiFix (table11RLo.getD 35 0).1
              (table11RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (35 + 1) 0).1
            (table11RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 35) : ℚ) : ℝ) - ((tailLo (rHi11 (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_36 :
    max 0 ((((table11CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 36 0 = cellLoZ11 36 := rfl
  have hCH : table11CellHi.getD 36 0 = cellHiZ11 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 36) (rAHi := rHi11 36)
    (rBLo := rLo11 (36 + 1)) (rBHi := rHi11 (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 36) - tailHi (rLo11 (36 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 36 0).1 (table11RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (36 + 1))
          ≤ (((tailHiFix (table11RLo.getD (36 + 1) 0).1
              (table11RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 36) : ℚ) : ℝ) - ((tailHi (rLo11 (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 36) - tailLo (rHi11 (36 + 1))
        ≤ (((cellHiZ11 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 36)
          ≤ (((tailHiFix (table11RLo.getD 36 0).1
              (table11RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (36 + 1) 0).1
            (table11RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 36) : ℚ) : ℝ) - ((tailLo (rHi11 (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_37 :
    max 0 ((((table11CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 37 0 = cellLoZ11 37 := rfl
  have hCH : table11CellHi.getD 37 0 = cellHiZ11 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 37) (rAHi := rHi11 37)
    (rBLo := rLo11 (37 + 1)) (rBHi := rHi11 (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 37) - tailHi (rLo11 (37 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 37 0).1 (table11RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (37 + 1))
          ≤ (((tailHiFix (table11RLo.getD (37 + 1) 0).1
              (table11RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 37) : ℚ) : ℝ) - ((tailHi (rLo11 (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 37) - tailLo (rHi11 (37 + 1))
        ≤ (((cellHiZ11 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 37)
          ≤ (((tailHiFix (table11RLo.getD 37 0).1
              (table11RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (37 + 1) 0).1
            (table11RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 37) : ℚ) : ℝ) - ((tailLo (rHi11 (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_38 :
    max 0 ((((table11CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 38 0 = cellLoZ11 38 := rfl
  have hCH : table11CellHi.getD 38 0 = cellHiZ11 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 38) (rAHi := rHi11 38)
    (rBLo := rLo11 (38 + 1)) (rBHi := rHi11 (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 38) - tailHi (rLo11 (38 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 38 0).1 (table11RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (38 + 1))
          ≤ (((tailHiFix (table11RLo.getD (38 + 1) 0).1
              (table11RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 38) : ℚ) : ℝ) - ((tailHi (rLo11 (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 38) - tailLo (rHi11 (38 + 1))
        ≤ (((cellHiZ11 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 38)
          ≤ (((tailHiFix (table11RLo.getD 38 0).1
              (table11RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (38 + 1) 0).1
            (table11RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 38) : ℚ) : ℝ) - ((tailLo (rHi11 (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_39 :
    max 0 ((((table11CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 39 0 = cellLoZ11 39 := rfl
  have hCH : table11CellHi.getD 39 0 = cellHiZ11 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 39) (rAHi := rHi11 39)
    (rBLo := rLo11 (39 + 1)) (rBHi := rHi11 (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 39) - tailHi (rLo11 (39 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 39 0).1 (table11RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (39 + 1))
          ≤ (((tailHiFix (table11RLo.getD (39 + 1) 0).1
              (table11RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 39) : ℚ) : ℝ) - ((tailHi (rLo11 (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 39) - tailLo (rHi11 (39 + 1))
        ≤ (((cellHiZ11 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 39)
          ≤ (((tailHiFix (table11RLo.getD 39 0).1
              (table11RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (39 + 1) 0).1
            (table11RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 39) : ℚ) : ℝ) - ((tailLo (rHi11 (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_40 :
    max 0 ((((table11CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 40 0 = cellLoZ11 40 := rfl
  have hCH : table11CellHi.getD 40 0 = cellHiZ11 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 40) (rAHi := rHi11 40)
    (rBLo := rLo11 (40 + 1)) (rBHi := rHi11 (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 40) - tailHi (rLo11 (40 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 40 0).1 (table11RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (40 + 1))
          ≤ (((tailHiFix (table11RLo.getD (40 + 1) 0).1
              (table11RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 40) : ℚ) : ℝ) - ((tailHi (rLo11 (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 40) - tailLo (rHi11 (40 + 1))
        ≤ (((cellHiZ11 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 40)
          ≤ (((tailHiFix (table11RLo.getD 40 0).1
              (table11RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (40 + 1) 0).1
            (table11RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 40) : ℚ) : ℝ) - ((tailLo (rHi11 (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_41 :
    max 0 ((((table11CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 41 0 = cellLoZ11 41 := rfl
  have hCH : table11CellHi.getD 41 0 = cellHiZ11 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 41) (rAHi := rHi11 41)
    (rBLo := rLo11 (41 + 1)) (rBHi := rHi11 (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 41) - tailHi (rLo11 (41 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 41 0).1 (table11RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (41 + 1))
          ≤ (((tailHiFix (table11RLo.getD (41 + 1) 0).1
              (table11RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 41) : ℚ) : ℝ) - ((tailHi (rLo11 (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 41) - tailLo (rHi11 (41 + 1))
        ≤ (((cellHiZ11 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 41)
          ≤ (((tailHiFix (table11RLo.getD 41 0).1
              (table11RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (41 + 1) 0).1
            (table11RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 41) : ℚ) : ℝ) - ((tailLo (rHi11 (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_42 :
    max 0 ((((table11CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 42 0 = cellLoZ11 42 := rfl
  have hCH : table11CellHi.getD 42 0 = cellHiZ11 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 42) (rAHi := rHi11 42)
    (rBLo := rLo11 (42 + 1)) (rBHi := rHi11 (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 42) - tailHi (rLo11 (42 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 42 0).1 (table11RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (42 + 1))
          ≤ (((tailHiFix (table11RLo.getD (42 + 1) 0).1
              (table11RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 42) : ℚ) : ℝ) - ((tailHi (rLo11 (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 42) - tailLo (rHi11 (42 + 1))
        ≤ (((cellHiZ11 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 42)
          ≤ (((tailHiFix (table11RLo.getD 42 0).1
              (table11RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (42 + 1) 0).1
            (table11RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 42) : ℚ) : ℝ) - ((tailLo (rHi11 (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_43 :
    max 0 ((((table11CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 43 0 = cellLoZ11 43 := rfl
  have hCH : table11CellHi.getD 43 0 = cellHiZ11 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 43) (rAHi := rHi11 43)
    (rBLo := rLo11 (43 + 1)) (rBHi := rHi11 (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 43) - tailHi (rLo11 (43 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 43 0).1 (table11RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (43 + 1))
          ≤ (((tailHiFix (table11RLo.getD (43 + 1) 0).1
              (table11RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 43) : ℚ) : ℝ) - ((tailHi (rLo11 (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 43) - tailLo (rHi11 (43 + 1))
        ≤ (((cellHiZ11 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 43)
          ≤ (((tailHiFix (table11RLo.getD 43 0).1
              (table11RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (43 + 1) 0).1
            (table11RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 43) : ℚ) : ℝ) - ((tailLo (rHi11 (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_44 :
    max 0 ((((table11CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 44 0 = cellLoZ11 44 := rfl
  have hCH : table11CellHi.getD 44 0 = cellHiZ11 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 44) (rAHi := rHi11 44)
    (rBLo := rLo11 (44 + 1)) (rBHi := rHi11 (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 44) - tailHi (rLo11 (44 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 44 0).1 (table11RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (44 + 1))
          ≤ (((tailHiFix (table11RLo.getD (44 + 1) 0).1
              (table11RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 44) : ℚ) : ℝ) - ((tailHi (rLo11 (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 44) - tailLo (rHi11 (44 + 1))
        ≤ (((cellHiZ11 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 44)
          ≤ (((tailHiFix (table11RLo.getD 44 0).1
              (table11RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (44 + 1) 0).1
            (table11RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 44) : ℚ) : ℝ) - ((tailLo (rHi11 (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_45 :
    max 0 ((((table11CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 45 0 = cellLoZ11 45 := rfl
  have hCH : table11CellHi.getD 45 0 = cellHiZ11 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 45) (rAHi := rHi11 45)
    (rBLo := rLo11 (45 + 1)) (rBHi := rHi11 (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 45) - tailHi (rLo11 (45 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 45 0).1 (table11RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (45 + 1))
          ≤ (((tailHiFix (table11RLo.getD (45 + 1) 0).1
              (table11RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 45) : ℚ) : ℝ) - ((tailHi (rLo11 (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 45) - tailLo (rHi11 (45 + 1))
        ≤ (((cellHiZ11 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 45)
          ≤ (((tailHiFix (table11RLo.getD 45 0).1
              (table11RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (45 + 1) 0).1
            (table11RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 45) : ℚ) : ℝ) - ((tailLo (rHi11 (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_46 :
    max 0 ((((table11CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 46 0 = cellLoZ11 46 := rfl
  have hCH : table11CellHi.getD 46 0 = cellHiZ11 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 46) (rAHi := rHi11 46)
    (rBLo := rLo11 (46 + 1)) (rBHi := rHi11 (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 46) - tailHi (rLo11 (46 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 46 0).1 (table11RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (46 + 1))
          ≤ (((tailHiFix (table11RLo.getD (46 + 1) 0).1
              (table11RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 46) : ℚ) : ℝ) - ((tailHi (rLo11 (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 46) - tailLo (rHi11 (46 + 1))
        ≤ (((cellHiZ11 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 46)
          ≤ (((tailHiFix (table11RLo.getD 46 0).1
              (table11RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (46 + 1) 0).1
            (table11RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 46) : ℚ) : ℝ) - ((tailLo (rHi11 (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_47 :
    max 0 ((((table11CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 47 0 = cellLoZ11 47 := rfl
  have hCH : table11CellHi.getD 47 0 = cellHiZ11 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 47) (rAHi := rHi11 47)
    (rBLo := rLo11 (47 + 1)) (rBHi := rHi11 (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 47) - tailHi (rLo11 (47 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 47 0).1 (table11RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (47 + 1))
          ≤ (((tailHiFix (table11RLo.getD (47 + 1) 0).1
              (table11RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 47) : ℚ) : ℝ) - ((tailHi (rLo11 (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 47) - tailLo (rHi11 (47 + 1))
        ≤ (((cellHiZ11 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 47)
          ≤ (((tailHiFix (table11RLo.getD 47 0).1
              (table11RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (47 + 1) 0).1
            (table11RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 47) : ℚ) : ℝ) - ((tailLo (rHi11 (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_48 :
    max 0 ((((table11CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 48 0 = cellLoZ11 48 := rfl
  have hCH : table11CellHi.getD 48 0 = cellHiZ11 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 48) (rAHi := rHi11 48)
    (rBLo := rLo11 (48 + 1)) (rBHi := rHi11 (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 48) - tailHi (rLo11 (48 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 48 0).1 (table11RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (48 + 1))
          ≤ (((tailHiFix (table11RLo.getD (48 + 1) 0).1
              (table11RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 48) : ℚ) : ℝ) - ((tailHi (rLo11 (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 48) - tailLo (rHi11 (48 + 1))
        ≤ (((cellHiZ11 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 48)
          ≤ (((tailHiFix (table11RLo.getD 48 0).1
              (table11RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (48 + 1) 0).1
            (table11RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 48) : ℚ) : ℝ) - ((tailLo (rHi11 (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_49 :
    max 0 ((((table11CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 49 0 = cellLoZ11 49 := rfl
  have hCH : table11CellHi.getD 49 0 = cellHiZ11 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 49) (rAHi := rHi11 49)
    (rBLo := rLo11 (49 + 1)) (rBHi := rHi11 (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 49) - tailHi (rLo11 (49 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 49 0).1 (table11RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (49 + 1))
          ≤ (((tailHiFix (table11RLo.getD (49 + 1) 0).1
              (table11RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 49) : ℚ) : ℝ) - ((tailHi (rLo11 (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 49) - tailLo (rHi11 (49 + 1))
        ≤ (((cellHiZ11 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 49)
          ≤ (((tailHiFix (table11RLo.getD 49 0).1
              (table11RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (49 + 1) 0).1
            (table11RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 49) : ℚ) : ℝ) - ((tailLo (rHi11 (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_50 :
    max 0 ((((table11CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 50 0 = cellLoZ11 50 := rfl
  have hCH : table11CellHi.getD 50 0 = cellHiZ11 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 50) (rAHi := rHi11 50)
    (rBLo := rLo11 (50 + 1)) (rBHi := rHi11 (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 50) - tailHi (rLo11 (50 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 50 0).1 (table11RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (50 + 1))
          ≤ (((tailHiFix (table11RLo.getD (50 + 1) 0).1
              (table11RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 50) : ℚ) : ℝ) - ((tailHi (rLo11 (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 50) - tailLo (rHi11 (50 + 1))
        ≤ (((cellHiZ11 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 50)
          ≤ (((tailHiFix (table11RLo.getD 50 0).1
              (table11RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (50 + 1) 0).1
            (table11RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 50) : ℚ) : ℝ) - ((tailLo (rHi11 (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_51 :
    max 0 ((((table11CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 51 0 = cellLoZ11 51 := rfl
  have hCH : table11CellHi.getD 51 0 = cellHiZ11 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 51) (rAHi := rHi11 51)
    (rBLo := rLo11 (51 + 1)) (rBHi := rHi11 (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 51) - tailHi (rLo11 (51 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 51 0).1 (table11RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (51 + 1))
          ≤ (((tailHiFix (table11RLo.getD (51 + 1) 0).1
              (table11RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 51) : ℚ) : ℝ) - ((tailHi (rLo11 (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 51) - tailLo (rHi11 (51 + 1))
        ≤ (((cellHiZ11 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 51)
          ≤ (((tailHiFix (table11RLo.getD 51 0).1
              (table11RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (51 + 1) 0).1
            (table11RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 51) : ℚ) : ℝ) - ((tailLo (rHi11 (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_52 :
    max 0 ((((table11CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 52 0 = cellLoZ11 52 := rfl
  have hCH : table11CellHi.getD 52 0 = cellHiZ11 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 52) (rAHi := rHi11 52)
    (rBLo := rLo11 (52 + 1)) (rBHi := rHi11 (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 52) - tailHi (rLo11 (52 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 52 0).1 (table11RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (52 + 1))
          ≤ (((tailHiFix (table11RLo.getD (52 + 1) 0).1
              (table11RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 52) : ℚ) : ℝ) - ((tailHi (rLo11 (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 52) - tailLo (rHi11 (52 + 1))
        ≤ (((cellHiZ11 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 52)
          ≤ (((tailHiFix (table11RLo.getD 52 0).1
              (table11RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (52 + 1) 0).1
            (table11RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 52) : ℚ) : ℝ) - ((tailLo (rHi11 (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_53 :
    max 0 ((((table11CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 53 0 = cellLoZ11 53 := rfl
  have hCH : table11CellHi.getD 53 0 = cellHiZ11 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 53) (rAHi := rHi11 53)
    (rBLo := rLo11 (53 + 1)) (rBHi := rHi11 (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 53) - tailHi (rLo11 (53 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 53 0).1 (table11RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (53 + 1))
          ≤ (((tailHiFix (table11RLo.getD (53 + 1) 0).1
              (table11RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 53) : ℚ) : ℝ) - ((tailHi (rLo11 (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 53) - tailLo (rHi11 (53 + 1))
        ≤ (((cellHiZ11 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 53)
          ≤ (((tailHiFix (table11RLo.getD 53 0).1
              (table11RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (53 + 1) 0).1
            (table11RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 53) : ℚ) : ℝ) - ((tailLo (rHi11 (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_54 :
    max 0 ((((table11CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 54 0 = cellLoZ11 54 := rfl
  have hCH : table11CellHi.getD 54 0 = cellHiZ11 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 54) (rAHi := rHi11 54)
    (rBLo := rLo11 (54 + 1)) (rBHi := rHi11 (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 54) - tailHi (rLo11 (54 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 54 0).1 (table11RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (54 + 1))
          ≤ (((tailHiFix (table11RLo.getD (54 + 1) 0).1
              (table11RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 54) : ℚ) : ℝ) - ((tailHi (rLo11 (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 54) - tailLo (rHi11 (54 + 1))
        ≤ (((cellHiZ11 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 54)
          ≤ (((tailHiFix (table11RLo.getD 54 0).1
              (table11RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (54 + 1) 0).1
            (table11RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 54) : ℚ) : ℝ) - ((tailLo (rHi11 (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_55 :
    max 0 ((((table11CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 55 0 = cellLoZ11 55 := rfl
  have hCH : table11CellHi.getD 55 0 = cellHiZ11 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 55) (rAHi := rHi11 55)
    (rBLo := rLo11 (55 + 1)) (rBHi := rHi11 (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 55) - tailHi (rLo11 (55 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 55 0).1 (table11RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (55 + 1))
          ≤ (((tailHiFix (table11RLo.getD (55 + 1) 0).1
              (table11RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 55) : ℚ) : ℝ) - ((tailHi (rLo11 (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 55) - tailLo (rHi11 (55 + 1))
        ≤ (((cellHiZ11 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 55)
          ≤ (((tailHiFix (table11RLo.getD 55 0).1
              (table11RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (55 + 1) 0).1
            (table11RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 55) : ℚ) : ℝ) - ((tailLo (rHi11 (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_56 :
    max 0 ((((table11CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 56 0 = cellLoZ11 56 := rfl
  have hCH : table11CellHi.getD 56 0 = cellHiZ11 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 56) (rAHi := rHi11 56)
    (rBLo := rLo11 (56 + 1)) (rBHi := rHi11 (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 56) - tailHi (rLo11 (56 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 56 0).1 (table11RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (56 + 1))
          ≤ (((tailHiFix (table11RLo.getD (56 + 1) 0).1
              (table11RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 56) : ℚ) : ℝ) - ((tailHi (rLo11 (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 56) - tailLo (rHi11 (56 + 1))
        ≤ (((cellHiZ11 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 56)
          ≤ (((tailHiFix (table11RLo.getD 56 0).1
              (table11RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (56 + 1) 0).1
            (table11RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 56) : ℚ) : ℝ) - ((tailLo (rHi11 (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_57 :
    max 0 ((((table11CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 57 0 = cellLoZ11 57 := rfl
  have hCH : table11CellHi.getD 57 0 = cellHiZ11 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 57) (rAHi := rHi11 57)
    (rBLo := rLo11 (57 + 1)) (rBHi := rHi11 (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 57) - tailHi (rLo11 (57 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 57 0).1 (table11RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (57 + 1))
          ≤ (((tailHiFix (table11RLo.getD (57 + 1) 0).1
              (table11RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 57) : ℚ) : ℝ) - ((tailHi (rLo11 (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 57) - tailLo (rHi11 (57 + 1))
        ≤ (((cellHiZ11 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 57)
          ≤ (((tailHiFix (table11RLo.getD 57 0).1
              (table11RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (57 + 1) 0).1
            (table11RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 57) : ℚ) : ℝ) - ((tailLo (rHi11 (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_58 :
    max 0 ((((table11CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 58 0 = cellLoZ11 58 := rfl
  have hCH : table11CellHi.getD 58 0 = cellHiZ11 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 58) (rAHi := rHi11 58)
    (rBLo := rLo11 (58 + 1)) (rBHi := rHi11 (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 58) - tailHi (rLo11 (58 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 58 0).1 (table11RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (58 + 1))
          ≤ (((tailHiFix (table11RLo.getD (58 + 1) 0).1
              (table11RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 58) : ℚ) : ℝ) - ((tailHi (rLo11 (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 58) - tailLo (rHi11 (58 + 1))
        ≤ (((cellHiZ11 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 58)
          ≤ (((tailHiFix (table11RLo.getD 58 0).1
              (table11RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (58 + 1) 0).1
            (table11RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 58) : ℚ) : ℝ) - ((tailLo (rHi11 (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_59 :
    max 0 ((((table11CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 59 0 = cellLoZ11 59 := rfl
  have hCH : table11CellHi.getD 59 0 = cellHiZ11 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 59) (rAHi := rHi11 59)
    (rBLo := rLo11 (59 + 1)) (rBHi := rHi11 (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 59) - tailHi (rLo11 (59 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 59 0).1 (table11RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (59 + 1))
          ≤ (((tailHiFix (table11RLo.getD (59 + 1) 0).1
              (table11RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 59) : ℚ) : ℝ) - ((tailHi (rLo11 (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 59) - tailLo (rHi11 (59 + 1))
        ≤ (((cellHiZ11 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 59)
          ≤ (((tailHiFix (table11RLo.getD 59 0).1
              (table11RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (59 + 1) 0).1
            (table11RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 59) : ℚ) : ℝ) - ((tailLo (rHi11 (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_60 :
    max 0 ((((table11CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 60 0 = cellLoZ11 60 := rfl
  have hCH : table11CellHi.getD 60 0 = cellHiZ11 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 60) (rAHi := rHi11 60)
    (rBLo := rLo11 (60 + 1)) (rBHi := rHi11 (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 60) - tailHi (rLo11 (60 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 60 0).1 (table11RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (60 + 1))
          ≤ (((tailHiFix (table11RLo.getD (60 + 1) 0).1
              (table11RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 60) : ℚ) : ℝ) - ((tailHi (rLo11 (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 60) - tailLo (rHi11 (60 + 1))
        ≤ (((cellHiZ11 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 60)
          ≤ (((tailHiFix (table11RLo.getD 60 0).1
              (table11RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (60 + 1) 0).1
            (table11RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 60) : ℚ) : ℝ) - ((tailLo (rHi11 (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_61 :
    max 0 ((((table11CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 61 0 = cellLoZ11 61 := rfl
  have hCH : table11CellHi.getD 61 0 = cellHiZ11 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 61) (rAHi := rHi11 61)
    (rBLo := rLo11 (61 + 1)) (rBHi := rHi11 (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 61) - tailHi (rLo11 (61 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 61 0).1 (table11RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (61 + 1))
          ≤ (((tailHiFix (table11RLo.getD (61 + 1) 0).1
              (table11RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 61) : ℚ) : ℝ) - ((tailHi (rLo11 (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 61) - tailLo (rHi11 (61 + 1))
        ≤ (((cellHiZ11 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 61)
          ≤ (((tailHiFix (table11RLo.getD 61 0).1
              (table11RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (61 + 1) 0).1
            (table11RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 61) : ℚ) : ℝ) - ((tailLo (rHi11 (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_62 :
    max 0 ((((table11CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 62 0 = cellLoZ11 62 := rfl
  have hCH : table11CellHi.getD 62 0 = cellHiZ11 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 62) (rAHi := rHi11 62)
    (rBLo := rLo11 (62 + 1)) (rBHi := rHi11 (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 62) - tailHi (rLo11 (62 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 62 0).1 (table11RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (62 + 1))
          ≤ (((tailHiFix (table11RLo.getD (62 + 1) 0).1
              (table11RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 62) : ℚ) : ℝ) - ((tailHi (rLo11 (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 62) - tailLo (rHi11 (62 + 1))
        ≤ (((cellHiZ11 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 62)
          ≤ (((tailHiFix (table11RLo.getD 62 0).1
              (table11RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (62 + 1) 0).1
            (table11RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 62) : ℚ) : ℝ) - ((tailLo (rHi11 (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 11, cell `k`**: the mass of `{z | θ11 z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table11CellLo[k]` / `table11CellHi[k]`. -/
theorem d2_cdf_cell11_63 :
    max 0 ((((table11CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta11 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table11CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table11CellLo.getD 63 0 = cellLoZ11 63 := rfl
  have hCH : table11CellHi.getD 63 0 = cellHiZ11 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
        (by norm_num) (by norm_num) d2_theta11_pos]
  have hALo : ((rLo11 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  have hBLo : ((rLo11 (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (209/173 : ℝ)) (by norm_num) d2_theta11_pos
      d2_theta11_le ?_ ?_
    · norm_num [rLo11, table11RLo, List.getD]
    · unfold rLo11
      norm_num [table11RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)
      ≤ ((rHi11 (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta11) (w := (1016/841 : ℝ)) (by norm_num) (by norm_num)
      d2_theta11_ge ?_ ?_
    · norm_num [rHi11, table11RHi, List.getD]
    · unfold rHi11
      norm_num [table11RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta11)
    (by norm_num) (by norm_num) d2_theta11_pos
    (rALo := rLo11 63) (rAHi := rHi11 63)
    (rBLo := rLo11 (63 + 1)) (rBHi := rHi11 (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo11, table11RLo, List.getD])
    (by norm_num [rLo11, table11RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ11 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi11 63) - tailHi (rLo11 (63 + 1)) := by
      have h1 : (((tailLoFix (table11RHi.getD 63 0).1 (table11RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi11 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo11 (63 + 1))
          ≤ (((tailHiFix (table11RLo.getD (63 + 1) 0).1
              (table11RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ11 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi11 63) : ℚ) : ℝ) - ((tailHi (rLo11 (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta11)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta11_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo11 63) - tailLo (rHi11 (63 + 1))
        ≤ (((cellHiZ11 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo11 63)
          ≤ (((tailHiFix (table11RLo.getD 63 0).1
              (table11RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table11RHi.getD (63 + 1) 0).1
            (table11RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi11 (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ11]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo11 63) : ℚ) : ℝ) - ((tailLo (rHi11 (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ11 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-! ## §4 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds. -/
theorem table11_cellHi_sum_eq :
    table11CellHi.sum = 10002279387681842605225672045536357616254 := by decide

/-- Exact sum of the raw lower cell bounds. -/
theorem table11_cellLo_sum_eq :
    table11CellLo.sum = 9997720603817633013689143126931777722126 := by decide

/-- Exact sum of the clamped lower cell bounds. -/
theorem table11_cellLo_clamped_sum_eq :
    (table11CellLo.map (fun x => max 0 x)).sum = 9997993356047514039233832569088870153884 := by decide

end SteinGate
